//! Task 5: Minesweeper 4×4 encoding into CNF.
//!
//! Cell `(r,c)` (0-based, `r` = row top-to-bottom, `c` = column
//! left-to-right) is variable `x = r*4+c+1`; true means "mine".
//! Every opened ("clue") cell gets the unit clause `¬x`, and for a clue
//! with number `k` among neighbours `N` we add, for every subset
//! `S ⊆ N` with `|S| = k+1`, the clause `⋁_{i∈S} ¬x_i` (not `k+1` mines),
//! and for every subset `T ⊆ N` with `|T| = |N|-k+1`, the clause
//! `⋁_{i∈T} x_i` (not fewer than `k` mines).  Together these say
//! "exactly `k` of the neighbours are mines".

use std::collections::{BTreeMap, BTreeSet};

use crate::sat;

pub type Cell = (usize, usize);

pub fn var(r: usize, c: usize) -> i32 {
    (r * 4 + c + 1) as i32
}

pub fn neighbours(r: usize, c: usize) -> Vec<Cell> {
    let mut out = Vec::new();
    for dr in -1i32..=1 {
        for dc in -1i32..=1 {
            if dr == 0 && dc == 0 {
                continue;
            }
            let rr = r as i32 + dr;
            let cc = c as i32 + dc;
            if (0..4).contains(&rr) && (0..4).contains(&cc) {
                out.push((rr as usize, cc as usize));
            }
        }
    }
    out
}

fn combinations<T: Clone>(items: &[T], r: usize) -> Vec<Vec<T>> {
    if r == 0 {
        return vec![vec![]];
    }
    if items.len() < r {
        return vec![];
    }
    let mut out = Vec::new();
    let (first, rest) = items.split_at(1);
    for mut comb in combinations(rest, r - 1) {
        let mut v = first.to_vec();
        v.append(&mut comb);
        out.push(v);
    }
    out.extend(combinations(rest, r));
    out
}

/// Clauses for one clue cell `(r,c,k)` (without the "not a mine" unit).
pub fn clue_clauses(r: usize, c: usize, k: usize) -> Vec<Vec<i32>> {
    let ns: Vec<i32> = neighbours(r, c).iter().map(|&(rr, cc)| var(rr, cc)).collect();
    let mut cls = Vec::new();
    for s in combinations(&ns, k + 1) {
        cls.push(s.iter().map(|v| -v).collect());
    }
    for t in combinations(&ns, ns.len() - k + 1) {
        cls.push(t);
    }
    cls
}

/// The 9 clues of the board in the statement
/// (row 2: `? 3 1 1`, row 3: `? 1 0 0`, row 4: `? 1 0 0`).
pub fn original_clues() -> BTreeMap<Cell, usize> {
    let mut m = BTreeMap::new();
    m.insert((1, 1), 3);
    m.insert((1, 2), 1);
    m.insert((1, 3), 1);
    m.insert((2, 1), 1);
    m.insert((2, 2), 0);
    m.insert((2, 3), 0);
    m.insert((3, 1), 1);
    m.insert((3, 2), 0);
    m.insert((3, 3), 0);
    m
}

/// Board with the clue in row 3, column b (cell (2,1)) changed 1 → 0.
pub fn modified_clues() -> BTreeMap<Cell, usize> {
    let mut m = original_clues();
    m.insert((2, 1), 0);
    m
}

/// Full CNF: "opened cells are not mines" units for every clue cell in
/// `open_cells`, plus the number clauses for the clues in `clues`.
pub fn encode(open_cells: &[Cell], clues: &BTreeMap<Cell, usize>) -> Vec<Vec<i32>> {
    let mut cls: Vec<Vec<i32>> = open_cells.iter().map(|&(r, c)| vec![-var(r, c)]).collect();
    for (&(r, c), &k) in clues {
        cls.extend(clue_clauses(r, c, k));
    }
    sat::normalise(&mut cls);
    cls
}

fn all_open() -> Vec<Cell> {
    original_clues().keys().cloned().collect()
}

/// Mines of a model, as cells.
pub fn mines_of(assignment: &[bool]) -> Vec<Cell> {
    let mut out = Vec::new();
    for r in 0..4 {
        for c in 0..4 {
            if assignment[var(r, c) as usize] {
                out.push((r, c));
            }
        }
    }
    out
}

/// Count satisfying assignments by brute force over all 2^16 placements
/// (used to confirm uniqueness of the solution of the original board).
pub fn count_bruteforce(clauses: &[Vec<i32>]) -> usize {
    let mut count = 0;
    for mask in 0..(1u32 << 16) {
        let mut assign = vec![false; 17];
        for v in 1..=16 {
            assign[v] = (mask >> (v - 1)) & 1 == 1;
        }
        if sat::satisfies(clauses, &assign) {
            count += 1;
        }
    }
    count
}

/// All inclusion-minimal unsatisfiable subsets of the (modified) clue
/// numbers.  Background constraints that are always present: the 9 opened
/// cells contain no mines.  A subset is tested with only its own number
/// clauses plus those background units.
pub fn minimal_unsat_clue_subsets() -> Vec<BTreeSet<Cell>> {
    let clues_all = modified_clues();
    let keys: Vec<Cell> = clues_all.keys().cloned().collect();
    let open = all_open();
    let mut unsat: Vec<BTreeSet<Cell>> = Vec::new();
    for mask in 0..(1usize << keys.len()) {
        let subset: BTreeSet<Cell> = keys
            .iter()
            .enumerate()
            .filter(|(i, _)| mask >> i & 1 == 1)
            .map(|(_, &k)| k)
            .collect();
        let sub_clues: BTreeMap<Cell, usize> =
            subset.iter().map(|&k| (k, clues_all[&k])).collect();
        let cls = encode(&open, &sub_clues);
        if sat::solve(&cls, 16).is_none() {
            unsat.push(subset);
        }
    }
    unsat
        .iter()
        .filter(|s| !unsat.iter().any(|t| t.len() < s.len() && t.is_subset(s)))
        .cloned()
        .collect()
}

/// Human-readable cell name: column letter a..d followed by row number 1..4.
pub fn cell_name(cell: Cell) -> String {
    let (r, c) = cell;
    format!("{}{}", (b'a' + c as u8) as char, r + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn solution_is_unique() {
        let clues = original_clues();
        let open: Vec<Cell> = clues.keys().cloned().collect();
        let cls = encode(&open, &clues);
        let model = sat::solve(&cls, 16).expect("SAT");
        assert_eq!(mines_of(&model), vec![(0, 0), (0, 2), (2, 0)]);
        assert_eq!(count_bruteforce(&cls), 1);
    }

    #[test]
    fn modified_board_unsat_with_two_cores() {
        let clues = modified_clues();
        let open = all_open();
        let cls = encode(&open, &clues);
        assert!(sat::solve(&cls, 16).is_none());
        let cores = minimal_unsat_clue_subsets();
        let got: BTreeSet<BTreeSet<Cell>> = cores.into_iter().collect();
        let expected: BTreeSet<BTreeSet<Cell>> = [
            BTreeSet::from([(2, 1), (3, 1)]),
            BTreeSet::from([(1, 1), (1, 2), (2, 1)]),
        ]
        .into_iter()
        .collect();
        assert_eq!(got, expected);
    }
}
