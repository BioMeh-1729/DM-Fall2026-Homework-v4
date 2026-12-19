//! Quine–McCluskey prime implicants for 4-variable functions, exact
//! minimum covers by brute force over the (few) prime implicants, and
//! enumeration of all greedy-cover paths (all tie-breakings).

use std::collections::{BTreeMap, BTreeSet};

/// A 4-variable cube written as e.g. `"-0--"` (variables a,b,c,d).
pub type Term = String;

fn bits4(x: u32) -> String {
    (0..4).map(|i| if (x >> (3 - i)) & 1 == 1 { '1' } else { '0' }).collect()
}

pub fn term_covers(term: &str, x: u32) -> bool {
    let s = bits4(x);
    term.bytes().zip(s.bytes()).all(|(t, b)| t == b'-' || t == b)
}

pub fn term_literals(term: &str) -> usize {
    term.chars().filter(|&c| c != '-').count()
}

/// All prime implicants of the function with the given on-set and
/// don't-care set, with the on-set points each prime covers.
pub fn prime_implicants(
    on: &BTreeSet<u32>,
    dc: &BTreeSet<u32>,
) -> BTreeMap<Term, BTreeSet<u32>> {
    let mut current: BTreeSet<Term> = on.union(dc).map(|&x| bits4(x)).collect();
    let mut primes: BTreeSet<Term> = BTreeSet::new();
    loop {
        if current.is_empty() {
            break;
        }
        let list: Vec<Term> = current.iter().cloned().collect();
        let mut used: BTreeSet<Term> = BTreeSet::new();
        let mut next: BTreeSet<Term> = BTreeSet::new();
        for i in 0..list.len() {
            for j in (i + 1)..list.len() {
                let (a, b) = (&list[i], &list[j]);
                let diff: Vec<usize> = (0..4).filter(|&k| a.as_bytes()[k] != b.as_bytes()[k]).collect();
                if diff.len() == 1 {
                    let k = diff[0];
                    if a.as_bytes()[k] != b'-' && b.as_bytes()[k] != b'-' {
                        let mut nb = a.clone().into_bytes();
                        nb[k] = b'-';
                        next.insert(String::from_utf8(nb).unwrap());
                        used.insert(a.clone());
                        used.insert(b.clone());
                    }
                }
            }
        }
        for t in &current {
            if !used.contains(t) {
                primes.insert(t.clone());
            }
        }
        current = next;
    }
    let mut out = BTreeMap::new();
    for p in &primes {
        let cov: BTreeSet<u32> = on.iter().cloned().filter(|&x| term_covers(p, x)).collect();
        if !cov.is_empty() {
            out.insert(p.clone(), cov);
        }
    }
    out
}

/// Terms of an exact minimum cover: fewest terms, then fewest literals.
/// Returns `(n_terms, n_literals, all_optimal_covers)`.
pub fn minimum_cover(
    on: &BTreeSet<u32>,
    primes: &BTreeMap<Term, BTreeSet<u32>>,
) -> (usize, usize, Vec<Vec<Term>>) {
    let plist: Vec<Term> = primes.keys().cloned().collect();
    for r in 0..=plist.len() {
        let mut best: Option<(usize, Vec<Vec<Term>>)> = None;
        for comb in combinations(&plist, r) {
            let mut cov = BTreeSet::new();
            for t in &comb {
                cov.extend(primes[t].iter().cloned());
            }
            if cov.is_superset(on) {
                let lits: usize = comb.iter().map(|t| term_literals(t)).sum();
                match &mut best {
                    None => best = Some((lits, vec![comb])),
                    Some((bl, sols)) if lits < *bl => {
                        *bl = lits;
                        *sols = vec![comb];
                    }
                    Some((bl, sols)) if lits == *bl => sols.push(comb),
                    _ => {}
                }
            }
        }
        if let Some((lits, sols)) = best {
            return (r, lits, sols);
        }
    }
    (usize::MAX, usize::MAX, vec![])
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
    for mut c in combinations(rest, r - 1) {
        let mut v = first.to_vec();
        v.append(&mut c);
        out.push(v);
    }
    out.extend(combinations(rest, r));
    out
}

/// All greedy-cover paths: at every step pick a prime covering the most
/// still-uncovered on-points; all tie-breakings are enumerated.
pub fn greedy_paths(
    on: &BTreeSet<u32>,
    primes: &BTreeMap<Term, BTreeSet<u32>>,
) -> Vec<Vec<Term>> {
    fn rec(
        uncovered: &BTreeSet<u32>,
        primes: &BTreeMap<Term, BTreeSet<u32>>,
        chosen: &mut Vec<Term>,
        out: &mut Vec<Vec<Term>>,
    ) {
        if uncovered.is_empty() {
            out.push(chosen.clone());
            return;
        }
        let mx = primes
            .values()
            .map(|c| c.intersection(uncovered).count())
            .max()
            .unwrap_or(0);
        for (t, cov) in primes {
            if cov.intersection(uncovered).count() == mx && mx > 0 {
                let next: BTreeSet<u32> = uncovered.difference(cov).cloned().collect();
                chosen.push(t.clone());
                rec(&next, primes, chosen, out);
                chosen.pop();
            }
        }
    }
    let mut out = Vec::new();
    rec(on, primes, &mut Vec::new(), &mut out);
    out
}

/// Greedy paths whose first chosen term is forced to `first`.
pub fn greedy_paths_with_first(
    on: &BTreeSet<u32>,
    primes: &BTreeMap<Term, BTreeSet<u32>>,
    first: &str,
) -> Vec<Vec<Term>> {
    let rest: BTreeSet<u32> = on.difference(&primes[first]).cloned().collect();
    greedy_paths(&rest, primes)
        .into_iter()
        .map(|mut p| {
            let mut v = vec![first.to_string()];
            v.append(&mut p);
            v
        })
        .collect()
}

/// Render a term like `"-0--"` as a DNF term over variables a,b,c,d.
pub fn term_to_formula(term: &str) -> String {
    let names = ['a', 'b', 'c', 'd'];
    let parts: Vec<String> = term
        .chars()
        .enumerate()
        .filter_map(|(i, c)| match c {
            '1' => Some(names[i].to_string()),
            '0' => Some(format!("¬{}", names[i])),
            _ => None,
        })
        .collect();
    if parts.is_empty() {
        "1".to_string()
    } else {
        parts.join("∧")
    }
}

pub fn cover_to_formula(cover: &[Term]) -> String {
    cover.iter().map(|t| term_to_formula(t)).collect::<Vec<_>>().join(" ∨ ")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn task2_primes() {
        let on: BTreeSet<u32> = [0, 1, 2, 5, 6, 7, 8, 9, 10, 14].into_iter().collect();
        let dc: BTreeSet<u32> = [3, 11, 15].into_iter().collect();
        let primes = prime_implicants(&on, &dc);
        let names: Vec<_> = primes.keys().cloned().collect();
        assert_eq!(names, vec!["--1-", "-0--", "0--1"]);
        let (terms, lits, sols) = minimum_cover(&on, &primes);
        assert_eq!((terms, lits), (3, 4));
        assert_eq!(sols.len(), 1);
    }

    #[test]
    fn task24_greedy_fails() {
        let on: BTreeSet<u32> = [0, 1, 2, 3, 4, 7, 9, 10].into_iter().collect();
        let primes = prime_implicants(&on, &BTreeSet::new());
        let (terms, _, _) = minimum_cover(&on, &primes);
        assert_eq!(terms, 4);
        for path in greedy_paths(&on, &primes) {
            assert_eq!(path.len(), 5);
        }
    }

    #[test]
    fn invented_greedy_tie_example() {
        // h true exactly on these points (task 2.3 example in the text).
        let on: BTreeSet<u32> = [1, 5, 7, 9, 10, 11, 13, 14, 15].into_iter().collect();
        let primes = prime_implicants(&on, &BTreeSet::new());
        assert_eq!(primes.len(), 4);
        let (terms, lits, _) = minimum_cover(&on, &primes);
        assert_eq!((terms, lits), (3, 6));
        // bad first choice 1--1: every greedy completion has 4 terms
        for p in greedy_paths_with_first(&on, &primes, "1--1") {
            assert_eq!(p.len(), 4);
        }
        // good first choice --01: every greedy completion has 3 terms
        for p in greedy_paths_with_first(&on, &primes, "--01") {
            assert_eq!(p.len(), 3);
        }
    }
}
