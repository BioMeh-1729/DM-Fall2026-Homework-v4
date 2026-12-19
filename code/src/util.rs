//! Truth-table helpers, ANF (Möbius transform) and Post-class predicates.

/// Möbius transform over GF(2): given truth values indexed by assignment
/// masks (bit `i` = variable `x_i`), return ANF coefficients indexed by
/// monomial masks (bit `i` set means `x_i` occurs in the monomial).
pub fn anf_coeffs(values: &[bool]) -> Vec<bool> {
    let nvars = (values.len().trailing_zeros()) as usize;
    debug_assert_eq!(1usize << nvars, values.len());
    let mut a = values.to_vec();
    for i in 0..nvars {
        for mask in 0..a.len() {
            if mask & (1 << i) != 0 {
                let other = mask ^ (1 << i);
                a[mask] ^= a[other];
            }
        }
    }
    a
}

/// Monomial masks with coefficient 1 in the ANF of `values`.
pub fn anf_monomials(values: &[bool]) -> Vec<usize> {
    anf_coeffs(values)
        .iter()
        .enumerate()
        .filter_map(|(mask, &c)| c.then_some(mask))
        .collect()
}

/// Degree (number of variables) of the largest monomial in the ANF.
pub fn anf_degree(values: &[bool]) -> usize {
    anf_monomials(values)
        .iter()
        .map(|m| m.count_ones() as usize)
        .max()
        .unwrap_or(0)
}

/// Evaluate an ANF given as monomial bitmasks at assignment `x`
/// (bit `i` of `x` is variable `x_i`).
pub fn eval_anf(monomials: &[usize], x: usize) -> bool {
    monomials.iter().fold(false, |acc, &m| {
        acc ^ (m & !x == 0)
    })
}

/// Bits of `x` (arity `n`, most significant first) as a vector.
pub fn bits_msb(x: usize, n: usize) -> Vec<bool> {
    (0..n).map(|i| (x >> (n - 1 - i)) & 1 == 1).collect()
}

/// Truth table (assignment order 0..2^n-1, variable 0 = most significant
/// bit) of a function given as a closure over the input bits.
pub fn truth_table(n: usize, f: impl Fn(&[bool]) -> bool) -> Vec<bool> {
    (0..(1usize << n)).map(|x| f(&bits_msb(x, n))).collect()
}

/// Hamming distance between two equal-length bit strings.
pub fn hamming_distance(a: &str, b: &str) -> usize {
    assert_eq!(a.len(), b.len());
    a.bytes().zip(b.bytes()).filter(|(x, y)| x != y).count()
}

/// Parse a bit string ignoring whitespace.
pub fn parse_bits(s: &str) -> String {
    s.chars().filter(|c| *c == '0' || *c == '1').collect()
}

// ---------- Post classes ----------

/// `f(0,...,0) == 0`.
pub fn in_t0(tt: &[bool]) -> bool {
    !tt[0]
}

/// `f(1,...,1) == 1`.
pub fn in_t1(tt: &[bool]) -> bool {
    *tt.last().unwrap()
}

/// Monotone: `a <= b` coordinatewise implies `f(a) <= f(b)`.
pub fn in_m(tt: &[bool]) -> bool {
    let n = tt.len().trailing_zeros() as usize;
    for a in 0..tt.len() {
        for b in 0..tt.len() {
            if a & !b == 0 && tt[a] && !tt[b] {
                return false;
            }
        }
    }
    let _ = n;
    true
}

/// Linear: ANF degree at most 1.
pub fn in_l(tt: &[bool]) -> bool {
    anf_degree(tt) <= 1
}

/// Self-dual: `f(¬x) = ¬f(x)` for every assignment.
pub fn in_s(tt: &[bool]) -> bool {
    let n = tt.len();
    for x in 0..n {
        let nx = (!x) & (n - 1);
        if tt[nx] == tt[x] {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn anf_majority() {
        // Index bits: bit2=x, bit1=y, bit0=z (assignment 0..7 = xyz binary).
        let tt = truth_table(3, |v| v.iter().filter(|&&b| b).count() >= 2);
        let mons = anf_monomials(&tt);
        // xy (110), xz (101), yz (011)
        assert_eq!(mons, vec![0b011, 0b101, 0b110]);
        for x in 0..8 {
            assert_eq!(eval_anf(&mons, x), tt[x]);
        }
    }

    #[test]
    fn post_classes_basic() {
        let and2 = truth_table(2, |v| v[0] && v[1]);
        assert!(in_t0(&and2) && in_t1(&and2) && in_m(&and2));
        assert!(!in_l(&and2));
        assert!(!in_s(&and2));
        let maj = truth_table(3, |v| v.iter().filter(|&&b| b).count() >= 2);
        assert!(in_s(&maj));
    }
}
