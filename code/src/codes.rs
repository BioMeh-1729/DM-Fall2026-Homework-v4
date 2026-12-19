//! Tasks 8 and 9: Hamming (7,4), SECDED (72,64), Reed–Muller RM(1,3).

use std::collections::BTreeMap;

// ---------- Hamming (7,4) ----------

/// Parity-check matrix columns: column for position `p` (1..=7) is the
/// binary representation of `p` with rows ordered (check1, check2, check4)
/// i.e. row 0 = least significant bit of `p`.
pub fn hamming74_parity_matrix() -> [[u32; 7]; 3] {
    let mut h = [[0u32; 7]; 3];
    for p in 1..=7usize {
        for row in 0..3 {
            h[row][p - 1] = ((p >> row) & 1) as u32;
        }
    }
    h
}

/// Encode data bits `d` (placed at positions 3,5,6,7 in this order) with
/// even parity checks.  Returns the 7-bit word as a string, position 1 first.
pub fn hamming74_encode(data: &[u8; 4]) -> String {
    let positions = [3usize, 5, 6, 7];
    let mut bits = [0u8; 8]; // 1-based
    for (i, &p) in positions.iter().enumerate() {
        bits[p] = data[i];
    }
    for cp in [1usize, 2, 4] {
        let mut par = 0u8;
        for p in 1..=7 {
            if p & cp != 0 && p != cp {
                par ^= bits[p];
            }
        }
        bits[cp] = par;
    }
    (1..=7).map(|p| (b'0' + bits[p]) as char).collect()
}

/// Syndrome of a received 7-bit word (position 1 first): bit `row` of the
/// syndrome is the parity (XOR) of the positions covered by check `2^row`.
pub fn hamming74_syndrome(word: &str) -> u32 {
    let bits: Vec<u32> = word.bytes().map(|b| (b - b'0') as u32).collect();
    assert_eq!(bits.len(), 7);
    let mut syn = 0u32;
    for row in 0..3 {
        let cp = 1u32 << row;
        let mut par = 0u32;
        for p in 1..=7u32 {
            if p & cp != 0 {
                par ^= bits[(p - 1) as usize];
            }
        }
        if par == 1 {
            syn |= cp;
        }
    }
    syn
}

/// All 16 Hamming (7,4) codewords (data bits `0000..1111`).
pub fn hamming74_all() -> Vec<String> {
    (0..16u32)
        .map(|i| {
            let d = [((i >> 3) & 1) as u8, ((i >> 2) & 1) as u8, ((i >> 1) & 1) as u8, (i & 1) as u8];
            hamming74_encode(&d)
        })
        .collect()
}

// ---------- SECDED (72,64) ----------

/// Positions 1..=71, with checks at powers of two and one overall parity
/// bit at position 72; even parity everywhere.
pub const SECDED_DATA: u64 = 0x4E49_4345_2054_5259;

pub fn secded_encode(data: u64) -> String {
    // bits[p], p = 1..=72 (index 0 unused)
    let mut bits = [0u8; 73];
    let mut idx = 0;
    for p in 1..=71usize {
        if p & (p - 1) != 0 {
            bits[p] = ((data >> idx) & 1) as u8;
            idx += 1;
        }
    }
    assert_eq!(idx, 64);
    for cp in [1usize, 2, 4, 8, 16, 32, 64] {
        let mut par = 0u8;
        for p in 1..=71 {
            if p & cp != 0 && p != cp {
                par ^= bits[p];
            }
        }
        bits[cp] = par;
    }
    let overall = (1..=71).fold(0u8, |a, p| a ^ bits[p]);
    bits[72] = overall;
    (1..=72).map(|p| (b'0' + bits[p]) as char).collect()
}

/// `(syndrome, overall_parity_is_odd)` of a received 72-bit word
/// (string position 1 = code position 1).
pub fn secded_syndrome(word: &str) -> (u32, bool) {
    let b: Vec<u32> = word.bytes().map(|c| (c - b'0') as u32).collect();
    assert_eq!(b.len(), 72);
    let mut syn = 0u32;
    for cp in [1u32, 2, 4, 8, 16, 32, 64] {
        let mut par = 0u32;
        for p in 1..=71u32 {
            if p & cp != 0 {
                par ^= b[(p - 1) as usize];
            }
        }
        if par == 1 {
            syn += cp;
        }
    }
    let odd = b.iter().fold(0u32, |a, &x| a ^ x) == 1;
    (syn, odd)
}

/// Extract the 64 data bits (in increasing position order, first data bit
/// is the least significant bit of the result).
pub fn secded_extract(word: &str) -> u64 {
    let b: Vec<u8> = word.bytes().map(|c| c - b'0').collect();
    let mut val = 0u64;
    let mut idx = 0;
    for p in 1..=71usize {
        if p & (p - 1) != 0 {
            val |= (b[p - 1] as u64) << idx;
            idx += 1;
        }
    }
    val
}

/// Flip position `pos` (1-based) in a 72-bit string.
pub fn flip(word: &str, pos: usize) -> String {
    word.char_indices()
        .map(|(i, c)| {
            if i + 1 == pos {
                if c == '0' { '1' } else { '0' }
            } else {
                c
            }
        })
        .collect()
}

/// SECDED classification of a received word.
#[derive(Debug, PartialEq, Eq)]
pub enum SecdedVerdict {
    NoError,
    SingleError(usize),
    OverallBitError,
    DoubleError,
}

pub fn secded_classify(word: &str) -> SecdedVerdict {
    let (syn, odd) = secded_syndrome(word);
    match (syn, odd) {
        (0, false) => SecdedVerdict::NoError,
        (0, true) => SecdedVerdict::OverallBitError,
        (_, true) => SecdedVerdict::SingleError(syn as usize),
        (_, false) => SecdedVerdict::DoubleError,
    }
}

// ---------- Reed-Muller RM(1,3) ----------

/// Codeword for message bits `a0 a1 a2 a3`: evaluations of
/// `a0 ⊕ a1*x1 ⊕ a2*x2 ⊕ a3*x3` on inputs `000, 001, ..., 111`
/// (written x1x2x3, x1 most significant).
pub fn rm_encode(msg: &[u8; 4]) -> String {
    let (a0, a1, a2, a3) = (msg[0], msg[1], msg[2], msg[3]);
    let mut s = String::new();
    for v in 0..8u32 {
        let (x1, x2, x3) = (((v >> 2) & 1) as u8, ((v >> 1) & 1) as u8, (v & 1) as u8);
        s.push((b'0' + (a0 ^ (a1 & x1) ^ (a2 & x2) ^ (a3 & x3))) as char);
    }
    s
}

/// All RM(1,3) codewords keyed by their 4-bit message.
pub fn rm_all() -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for i in 0..16u32 {
        let msg = [
            ((i >> 3) & 1) as u8,
            ((i >> 2) & 1) as u8,
            ((i >> 1) & 1) as u8,
            (i & 1) as u8,
        ];
        map.insert(msg.iter().map(|b| (b'0' + b) as char).collect(), rm_encode(&msg));
    }
    map
}

/// Minimum Hamming distance of a linear code given by its codewords.
pub fn min_distance(codewords: &[String]) -> usize {
    let mut best = usize::MAX;
    for i in 0..codewords.len() {
        for j in (i + 1)..codewords.len() {
            let d = crate::util::hamming_distance(&codewords[i], &codewords[j]);
            if d < best {
                best = d;
            }
        }
    }
    best
}

/// Weight distribution: weight -> number of codewords.
pub fn weight_distribution(codewords: &[String]) -> BTreeMap<usize, usize> {
    let mut dist = BTreeMap::new();
    for cw in codewords {
        let w = cw.bytes().filter(|&b| b == b'1').count();
        *dist.entry(w).or_insert(0) += 1;
    }
    dist
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::{hamming_distance, parse_bits};

    #[test]
    fn hamming74_example() {
        assert_eq!(hamming74_syndrome("0110111"), 5);
        let fixed = {
            let mut w: Vec<char> = "0110111".chars().collect();
            w[4] = if w[4] == '0' { '1' } else { '0' };
            w.iter().collect::<String>()
        };
        assert_eq!(fixed, "0110011");
        assert_eq!(hamming74_syndrome(&fixed), 0);
        let all = hamming74_all();
        assert_eq!(min_distance(&all), 3);
        assert_eq!(weight_distribution(&all)[&3], 7);
        assert_eq!(weight_distribution(&all)[&4], 7);
    }

    #[test]
    fn secded_received_words() {
        let cw = secded_encode(SECDED_DATA);
        assert_eq!(&cw[0..8], "11100011");
        let r1 = parse_bits(
            "11100011 10100100 01000001 01010000 00010010 10001011 00001010 01001000 11100101",
        );
        let r2 = parse_bits(
            "11100011 10100100 01000001 01010100 00010010 10001011 00001010 01001000 11100101",
        );
        assert_eq!(hamming_distance(&cw, &r1), 1);
        assert_eq!(hamming_distance(&cw, &r2), 2);
        assert_eq!(secded_classify(&r1), SecdedVerdict::SingleError(20));
        assert_eq!(secded_classify(&r2), SecdedVerdict::DoubleError);
        let fixed = flip(&r1, 20);
        assert_eq!(fixed, cw);
        // Without the overall-parity check, r2 is "corrected" at position 10.
        let miscorrected = flip(&r2, 10);
        assert_eq!(hamming_distance(&cw, &miscorrected), 3);
        assert_ne!(secded_extract(&miscorrected), SECDED_DATA);
    }

    #[test]
    fn rm_examples() {
        assert_eq!(rm_encode(&[1, 0, 1, 1]), "10011001");
        let all: Vec<String> = rm_all().values().cloned().collect();
        assert_eq!(all.len(), 16);
        assert_eq!(min_distance(&all), 4);
        let wd = weight_distribution(&all);
        assert_eq!(wd[&0], 1);
        assert_eq!(wd[&4], 14);
        assert_eq!(wd[&8], 1);
        // received 10110001: four codewords at distance 2
        let rm = rm_all();
        let near: Vec<_> = rm
            .iter()
            .filter(|(_, cw)| hamming_distance(cw, "10110001") == 2)
            .collect();
        assert_eq!(near.len(), 4);
    }
}
