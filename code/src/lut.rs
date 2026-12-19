//! Task 10: LUT4 implementations — AND4/XOR4 tables, full adder from two
//! LUT4s, 4-bit ripple adder, comparator, carry-lookahead merge tree.

/// Truth table of AND of 4 inputs, index = a*8+b*4+c*2+d.
pub fn lut4_and() -> [bool; 16] {
    let mut t = [false; 16];
    t[15] = true;
    t
}

/// Truth table of XOR (parity) of 4 inputs, index = a*8+b*4+c*2+d.
pub fn lut4_xor() -> [bool; 16] {
    let mut t = [false; 16];
    for i in 0..16 {
        t[i] = (i as u32).count_ones() % 2 == 1;
    }
    t
}

pub fn lut_eval(table: &[bool; 16], a: bool, b: bool, c: bool, d: bool) -> bool {
    let idx = (a as usize) * 8 + (b as usize) * 4 + (c as usize) * 2 + (d as usize);
    table[idx]
}

/// One LUT4 full adder: inputs (a, b, cin, 0); returns (sum, carry).
/// Both tables ignore the grounded fourth input.
pub fn full_adder_lut(a: bool, b: bool, cin: bool) -> (bool, bool) {
    let mut sum_t = [false; 16];
    let mut carry_t = [false; 16];
    for idx in 0..16usize {
        let (x, y, ci) = (idx >> 3 & 1 == 1, idx >> 2 & 1 == 1, idx >> 1 & 1 == 1);
        sum_t[idx] = x ^ y ^ ci;
        carry_t[idx] = (x && y) || (x && ci) || (y && ci);
    }
    (
        lut_eval(&sum_t, a, b, cin, false),
        lut_eval(&carry_t, a, b, cin, false),
    )
}

/// 4-bit ripple adder built from LUT4 full adders; returns
/// (sum bits lsb-first, final carry, number of LUTs, depth in LUT levels).
pub fn adder4(a: u8, b: u8, c0: bool) -> ([bool; 4], bool, usize, usize) {
    let mut cin = c0;
    let mut cin_depth = 0usize;
    let mut sum = [false; 4];
    let mut max_depth = 0usize;
    for i in 0..4 {
        let (ai, bi) = (((a >> i) & 1 == 1), ((b >> i) & 1 == 1));
        let (s, cout) = full_adder_lut(ai, bi, cin);
        sum[i] = s;
        // Both output LUTs see cin (depth cin_depth) -> output depth +1.
        max_depth = max_depth.max(cin_depth + 1);
        cin = cout;
        cin_depth += 1;
    }
    (sum, cin, 8, max_depth)
}

/// `(G,P)` merge of carry-lookahead segments: high segment after low one.
pub fn carry_merge(gh: bool, ph: bool, gl: bool, pl: bool) -> (bool, bool) {
    (gh || (ph && gl), ph && pl)
}

/// Comparator of two 4-bit words (outputs: equal, less-than), built from
/// LUT4s over 2-bit chunks: 2 LUTs per chunk + 2 combining LUTs = 6 LUTs,
/// depth 2.  Returns `(eq, lt)`.
pub fn comparator4(a: u8, b: u8) -> (bool, bool) {
    // inputs to a chunk LUT are (a_hi, a_lo, b_hi, b_lo) of the 2-bit chunk
    let chunk = |x: u8, y: u8, shift: usize| -> (bool, bool) {
        let (xh, xl) = ((x >> (shift + 1)) & 1 == 1, (x >> shift) & 1 == 1);
        let (yh, yl) = ((y >> (shift + 1)) & 1 == 1, (y >> shift) & 1 == 1);
        let eq_t = |p: bool, q: bool, r: bool, s: bool| p == r && q == s;
        let lt = (!xh && yh) || (xh == yh && !xl && yl);
        (eq_t(xh, xl, yh, yl), lt)
    };
    let (eq_h, lt_h) = chunk(a, b, 2);
    let (eq_l, lt_l) = chunk(a, b, 0);
    let eq = eq_h && eq_l; // one LUT4 (inputs eq_h, eq_l, 0, 0)
    let lt = lt_h || (eq_h && lt_l); // one LUT4 (inputs lt_h, eq_h, lt_l, 0)
    (eq, lt)
}

/// Carry tree for a 4-bit adder: returns carries c1..c4 (c_i = carry into
/// bit i, c_4 = carry out) computed by pairwise segment merges.
pub fn carry_tree(a: u8, b: u8, c0: bool) -> [bool; 4] {
    let bit = |i: u32| -> (bool, bool) {
        let (ai, bi) = ((a >> i) & 1 == 1, ((b >> i) & 1) == 1);
        (ai && bi, ai || bi)
    };
    let (g0, p0) = bit(0);
    let (g1, p1) = bit(1);
    let (g2, p2) = bit(2);
    let (g3, p3) = bit(3);
    let (gl, pl) = carry_merge(g1, p1, g0, p0); // bits 1:0
    let (gh, ph) = carry_merge(g3, p3, g2, p2); // bits 3:2
    let _root = carry_merge(gh, ph, gl, pl);
    let c1 = g0 || (p0 && c0);
    let c2 = gl || (pl && c0);
    let c3 = g2 || (p2 && c2);
    let c4 = gh || (ph && c2);
    [c1, c2, c3, c4]
}

/// Plain ripple carries (reference) for comparison in tests.
pub fn ripple_carries(a: u8, b: u8, c0: bool) -> [bool; 4] {
    let mut cin = c0;
    let mut out = [false; 4];
    for i in 0..4 {
        let (ai, bi) = ((a >> i) & 1 == 1, (b >> i) & 1 == 1);
        cin = (ai && bi) || (ai && cin) || (bi && cin);
        out[i] = cin;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lut_tables() {
        let and_t = lut4_and();
        assert_eq!(and_t.iter().filter(|&&b| b).count(), 1);
        assert!(and_t[15]);
        let xor_t = lut4_xor();
        // input 1101 = index 13 -> true (odd parity), 1111 -> false
        assert!(xor_t[13]);
        assert!(!xor_t[15]);
        assert_eq!(xor_t.iter().filter(|&&b| b).count(), 8);
    }

    #[test]
    fn adder_and_comparator() {
        let (sum, cout, nluts, depth) = adder4(0b1011, 0b0110, false);
        let val = sum.iter().enumerate().fold(0u8, |acc, (i, &b)| acc | ((b as u8) << i));
        assert_eq!((val, cout), (0b0001, true)); // 11 + 6 = 17
        assert_eq!((nluts, depth), (8, 4));
        for a in 0..16u8 {
            for b in 0..16u8 {
                assert_eq!(comparator4(a, b), (a == b, a < b));
            }
        }
    }

    #[test]
    fn carry_merge_associative_and_tree_correct() {
        for gh in [false, true] {
            for ph in [false, true] {
                for gm in [false, true] {
                    for pm in [false, true] {
                        for gl in [false, true] {
                            for pl in [false, true] {
                                let left = {
                                    let (g, p) = carry_merge(gh, ph, gm, pm);
                                    carry_merge(g, p, gl, pl)
                                };
                                let right = {
                                    let (g, p) = carry_merge(gm, pm, gl, pl);
                                    carry_merge(gh, ph, g, p)
                                };
                                assert_eq!(left, right);
                            }
                        }
                    }
                }
            }
        }
        for a in 0..16u8 {
            for b in 0..16u8 {
                for c0 in [false, true] {
                    assert_eq!(carry_tree(a, b, c0), ripple_carries(a, b, c0));
                }
            }
        }
    }
}
