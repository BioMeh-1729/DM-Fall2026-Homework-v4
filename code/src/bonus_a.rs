//! Bonus A: PRESENT S-box — bijectivity, ANF of coordinate functions,
//! DDT, nonlinearity, LUT4 implementation, affine comparison S'(x)=x⊕1.

use crate::util;

pub const SBOX: [u32; 16] = [
    0xC, 0x5, 0x6, 0xB, 0x9, 0x0, 0xA, 0xD,
    0x3, 0xE, 0xF, 0x8, 0x4, 0x7, 0x1, 0x2,
];

/// Inverse substitution table.
pub fn inverse_table() -> [u32; 16] {
    let mut inv = [0u32; 16];
    for (x, &y) in SBOX.iter().enumerate() {
        inv[y as usize] = x as u32;
    }
    inv
}

/// Truth-table values of coordinate function `S_i` (bit `i` of the output).
pub fn coordinate_values(table: &[u32; 16], i: usize) -> Vec<bool> {
    (0..16).map(|x| (table[x] >> i) & 1 == 1).collect()
}

/// ANF monomial masks of `S_i` (bit `j` of a mask = variable `x_j`).
pub fn coordinate_anf(table: &[u32; 16], i: usize) -> Vec<usize> {
    util::anf_monomials(&coordinate_values(table, i))
}

/// Difference distribution table: `ddt[a][b]` = #{x : S(x)⊕S(x⊕a)=b}.
pub fn ddt(table: &[u32; 16]) -> [[usize; 16]; 16] {
    let mut d = [[0usize; 16]; 16];
    for a in 0..16usize {
        for x in 0..16usize {
            let b = (table[x] ^ table[x ^ a]) as usize;
            d[a][b] += 1;
        }
    }
    d
}

/// Maximum DDT entry over `a != 0` (differential uniformity).
pub fn differential_uniformity(table: &[u32; 16]) -> usize {
    ddt(table)[1..]
        .iter()
        .flat_map(|row| row.iter())
        .cloned()
        .max()
        .unwrap_or(0)
}

/// All affine functions of 4 variables as `(mask, const)` pairs.
pub fn affine_functions() -> Vec<(usize, bool)> {
    (0..16).flat_map(|m| [(m, false), (m, true)]).collect()
}

fn affine_eval(mask: usize, c: bool, x: usize) -> bool {
    let mut v = c;
    for i in 0..4 {
        if mask >> i & 1 == 1 {
            v ^= (x >> i) & 1 == 1;
        }
    }
    v
}

/// Nonlinearity of coordinate `i`: minimum Hamming distance to any
/// affine function of 4 variables.
pub fn nonlinearity(table: &[u32; 16], i: usize) -> usize {
    let vals = coordinate_values(table, i);
    affine_functions()
        .iter()
        .map(|&(m, c)| (0..16).filter(|&x| affine_eval(m, c, x) != vals[x]).count())
        .min()
        .unwrap()
}

/// All affine functions attaining the minimum distance for coordinate `i`.
pub fn nearest_affine(table: &[u32; 16], i: usize) -> Vec<(usize, bool)> {
    let vals = coordinate_values(table, i);
    let best = nonlinearity(table, i);
    affine_functions()
        .into_iter()
        .filter(|&(m, c)| (0..16).filter(|&x| affine_eval(m, c, x) != vals[x]).count() == best)
        .collect()
}

/// Affine S-box `S'(x) = x ⊕ 1`.
pub fn affine_sbox() -> [u32; 16] {
    let mut t = [0u32; 16];
    for x in 0..16 {
        t[x] = (x as u32) ^ 1;
    }
    t
}

/// Render an ANF monomial mask (bit j = x_j) as e.g. `x0x1x3`.
pub fn monomial_name(mask: usize) -> String {
    if mask == 0 {
        return "1".to_string();
    }
    (0..4)
        .filter(|&i| mask >> i & 1 == 1)
        .map(|i| format!("x{}", i))
        .collect::<Vec<_>>()
        .join("")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn present_sbox_properties() {
        let mut sorted = SBOX.to_vec();
        sorted.sort_unstable();
        assert_eq!(sorted, (0..16).collect::<Vec<_>>(), "bijection");
        let inv = inverse_table();
        for x in 0..16usize {
            assert_eq!(inv[SBOX[x] as usize] as usize, x);
        }
        // ANF of S0 = x0 ⊕ x2 ⊕ x1x2 ⊕ x3 (masks 1,4,6,8), degree 2
        assert_eq!(coordinate_anf(&SBOX, 0), vec![1, 4, 6, 8]);
        let degrees: Vec<usize> = (0..4)
            .map(|i| util::anf_degree(&coordinate_values(&SBOX, i)))
            .collect();
        assert_eq!(*degrees.iter().max().unwrap(), 3);
        let counts: Vec<usize> = (0..4).map(|i| coordinate_anf(&SBOX, i).len()).collect();
        assert_eq!(counts, vec![4, 7, 8, 8]);
        assert_eq!(differential_uniformity(&SBOX), 4);
        // one max differential: a=1, b=9 attained at x = 0,1,4,5
        let d = ddt(&SBOX);
        assert_eq!(d[1][9], 4);
        let xs: Vec<usize> = (0..16).filter(|&x| SBOX[x] ^ SBOX[x ^ 1] == 9).collect();
        assert_eq!(xs, vec![0, 1, 4, 5]);
        for i in 0..4 {
            assert_eq!(nonlinearity(&SBOX, i), 4);
        }
        assert!(!nearest_affine(&SBOX, 0).is_empty());
    }

    #[test]
    fn affine_replacement_is_linear() {
        let sp = affine_sbox();
        assert_eq!(differential_uniformity(&sp), 16);
        for i in 0..4 {
            assert_eq!(nonlinearity(&sp, i), 0);
            assert!(util::anf_degree(&coordinate_values(&sp, i)) <= 1);
        }
    }
}
