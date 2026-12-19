//! Bonus B: package-book resolver.
//!
//! Drawings and versions: smelter {1.0}; belt {1.0, 2.0}; inserter
//! {1.0, 2.0}; power {1.0, 2.0}; station {1.0}.  One Boolean variable per
//! (drawing, version).  Background constraints: at most one version per
//! drawing (pairwise ¬x∨¬y).  Each book bullet expands to the dependency
//! clauses below; a dependency "A v requires B at least w" is the clause
//! `(¬x_{A,v} ∨ x_{B,w} ∨ x_{B,w'} ∨ …)` over all versions of B that are
//! `>= w`.  The incompatibility bullet is the clause `(¬x ∨ ¬y)`.

use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Drawing {
    Smelter,
    Belt,
    Inserter,
    Power,
    Station,
}

pub const DRAWINGS: [Drawing; 5] = [
    Drawing::Smelter,
    Drawing::Belt,
    Drawing::Inserter,
    Drawing::Power,
    Drawing::Station,
];

pub fn versions(d: Drawing) -> &'static [u32] {
    match d {
        Drawing::Smelter | Drawing::Station => &[10],
        _ => &[10, 20],
    }
}

/// Variable index (1-based) of `(drawing, version)` (version 10 = x.0 etc.)
pub fn var(d: Drawing, version: u32) -> usize {
    let mut idx = 0;
    for dd in DRAWINGS {
        for &v in versions(dd) {
            idx += 1;
            if dd == d && v == version {
                return idx;
            }
        }
    }
    unreachable!()
}

pub fn var_count() -> usize {
    DRAWINGS.iter().map(|&d| versions(d).len()).sum()
}

pub fn drawing_name(d: Drawing) -> &'static str {
    match d {
        Drawing::Smelter => "smelter",
        Drawing::Belt => "belt",
        Drawing::Inserter => "inserter",
        Drawing::Power => "power",
        Drawing::Station => "station",
    }
}

pub fn parse_drawing(s: &str) -> Option<Drawing> {
    DRAWINGS.iter().cloned().find(|&d| drawing_name(d) == s)
}

fn dep_clause(a: Drawing, va: u32, b: Drawing, at_least: u32) -> Vec<i32> {
    let mut cl = vec![-(var(a, va) as i32)];
    for &v in versions(b) {
        if v >= at_least {
            cl.push(var(b, v) as i32);
        }
    }
    cl
}

/// The five book bullets, each as a set of clauses, in book order:
/// 0 smelter, 1 belt1.0, 2 belt2.0, 3 incompatibility, 4 station.
pub fn bullets() -> Vec<Vec<Vec<i32>>> {
    vec![
        vec![
            dep_clause(Drawing::Smelter, 10, Drawing::Belt, 10),
            dep_clause(Drawing::Smelter, 10, Drawing::Inserter, 10),
        ],
        vec![
            dep_clause(Drawing::Belt, 10, Drawing::Inserter, 10),
            dep_clause(Drawing::Belt, 10, Drawing::Power, 20),
        ],
        vec![
            dep_clause(Drawing::Belt, 20, Drawing::Inserter, 20),
            dep_clause(Drawing::Belt, 20, Drawing::Power, 10),
        ],
        vec![vec![
            -(var(Drawing::Inserter, 20) as i32),
            -(var(Drawing::Power, 20) as i32),
        ]],
        vec![
            dep_clause(Drawing::Station, 10, Drawing::Belt, 20),
            dep_clause(Drawing::Station, 10, Drawing::Power, 20),
        ],
    ]
}

pub fn bullet_names() -> [&'static str; 5] {
    [
        "smelter 1.0 (belt>=1.0, inserter>=1.0)",
        "belt 1.0 (inserter>=1.0, power>=2.0)",
        "belt 2.0 (inserter>=2.0, power>=1.0)",
        "inserter 2.0 incompatible with power 2.0",
        "station 1.0 (belt>=2.0, power>=2.0)",
    ]
}

/// Atomised dependency clauses (one dependency each) for atom-level cores:
/// returns `(name, clause)` pairs in a fixed order.
pub fn atoms() -> Vec<(String, Vec<i32>)> {
    vec![
        ("smelter1 -> belt>=1".into(), dep_clause(Drawing::Smelter, 10, Drawing::Belt, 10)),
        ("smelter1 -> inserter>=1".into(), dep_clause(Drawing::Smelter, 10, Drawing::Inserter, 10)),
        ("belt1 -> inserter>=1".into(), dep_clause(Drawing::Belt, 10, Drawing::Inserter, 10)),
        ("belt1 -> power>=2".into(), dep_clause(Drawing::Belt, 10, Drawing::Power, 20)),
        ("belt2 -> inserter>=2".into(), dep_clause(Drawing::Belt, 20, Drawing::Inserter, 20)),
        ("belt2 -> power>=1".into(), dep_clause(Drawing::Belt, 20, Drawing::Power, 10)),
        (
            "inserter2 x power2".into(),
            vec![-(var(Drawing::Inserter, 20) as i32), -(var(Drawing::Power, 20) as i32)],
        ),
        ("station1 -> belt>=2".into(), dep_clause(Drawing::Station, 10, Drawing::Belt, 20)),
        ("station1 -> power>=2".into(), dep_clause(Drawing::Station, 10, Drawing::Power, 20)),
    ]
}

fn at_most_one_clauses() -> Vec<Vec<i32>> {
    let mut cls = Vec::new();
    for d in DRAWINGS {
        let vs: Vec<i32> = versions(d).iter().map(|&v| var(d, v) as i32).collect();
        for i in 0..vs.len() {
            for j in (i + 1)..vs.len() {
                cls.push(vec![-vs[i], -vs[j]]);
            }
        }
    }
    cls
}

/// Full CNF for the given active bullets, goal units `(drawing, version)`,
/// and forbidden variables (encoded as unit ¬x).
pub fn build_cnf(
    active_bullets: &[usize],
    goals: &[(Drawing, u32)],
    forbidden: &[usize],
) -> Vec<Vec<i32>> {
    let mut cls = at_most_one_clauses();
    let bs = bullets();
    for &i in active_bullets {
        cls.extend(bs[i].iter().cloned());
    }
    for &(d, v) in goals {
        cls.push(vec![var(d, v) as i32]);
    }
    for &v in forbidden {
        cls.push(vec![-(v as i32)]);
    }
    cls
}

/// All satisfying assignments (as bitsets over `1..=var_count()`, bit v-1).
pub fn all_models(clauses: &[Vec<i32>]) -> Vec<u32> {
    let n = var_count();
    let mut out = Vec::new();
    for mask in 0..(1u32 << n) {
        let ok = clauses.iter().all(|cl| {
            cl.iter().any(|&lit| {
                let v = lit.unsigned_abs() as usize;
                ((mask >> (v - 1)) & 1 == 1) == (lit > 0)
            })
        });
        if ok {
            out.push(mask);
        }
    }
    out
}

/// Number of drawings present in a model (at most one version each).
pub fn drawings_present(mask: u32) -> usize {
    DRAWINGS
        .iter()
        .filter(|&&d| versions(d).iter().any(|&v| mask >> (var(d, v) - 1) & 1 == 1))
        .count()
}

/// Models with the minimum number of drawings, given goals (all bullets on).
pub fn minimal_assemblies(
    goals: &[(Drawing, u32)],
    forbidden: &[usize],
) -> (usize, Vec<u32>) {
    let all: Vec<usize> = (0..5).collect();
    let cls = build_cnf(&all, goals, forbidden);
    let models = all_models(&cls);
    if models.is_empty() {
        return (usize::MAX, vec![]);
    }
    let best = models.iter().map(|&m| drawings_present(m)).min().unwrap();
    (
        best,
        models.into_iter().filter(|&m| drawings_present(m) == best).collect(),
    )
}

/// Render a model as e.g. `smelter 1.0, belt 2.0, inserter 2.0, power 1.0`.
pub fn render_model(mask: u32) -> String {
    let mut parts = Vec::new();
    for d in DRAWINGS {
        for &v in versions(d) {
            if mask >> (var(d, v) - 1) & 1 == 1 {
                parts.push(format!("{} {}.{}", drawing_name(d), v / 10, v % 10));
            }
        }
    }
    parts.join(", ")
}

/// Inclusion-minimal unsatisfiable subsets of the 5 book bullets under
/// fixed goals (background: at-most-one clauses).
pub fn minimal_unsat_bullet_subsets(goals: &[(Drawing, u32)]) -> Vec<BTreeSet<usize>> {
    let mut unsat: Vec<BTreeSet<usize>> = Vec::new();
    for mask in 0..32u32 {
        let subset: BTreeSet<usize> = (0..5).filter(|i| mask >> i & 1 == 1).collect();
        let active: Vec<usize> = subset.iter().cloned().collect();
        let cls = build_cnf(&active, goals, &[]);
        if all_models(&cls).is_empty() {
            unsat.push(subset);
        }
    }
    unsat
        .into_iter()
        .filter(|s| {
            // minimal iff no other unsat subset is a strict subset; recompute cheaply
            !{
                let mut smaller = false;
                for mask in 0..32u32 {
                    let t: BTreeSet<usize> = (0..5).filter(|i| mask >> i & 1 == 1).collect();
                    if t.len() < s.len() && t.is_subset(s) {
                        let active: Vec<usize> = t.iter().cloned().collect();
                        if all_models(&build_cnf(&active, goals, &[])).is_empty() {
                            smaller = true;
                            break;
                        }
                    }
                }
                smaller
            }
        })
        .collect()
}

/// Inclusion-minimal unsatisfiable subsets of the 9 atomised dependencies.
pub fn minimal_unsat_atom_subsets(goals: &[(Drawing, u32)]) -> Vec<BTreeSet<usize>> {
    let ats = atoms();
    let background = at_most_one_clauses();
    let goal_units: Vec<Vec<i32>> = goals.iter().map(|&(d, v)| vec![var(d, v) as i32]).collect();
    let is_unsat = |subset: &BTreeSet<usize>| {
        let mut cls = background.clone();
        cls.extend(goal_units.iter().cloned());
        for &i in subset {
            cls.push(ats[i].1.clone());
        }
        all_models(&cls).is_empty()
    };
    let mut unsat = Vec::new();
    for mask in 0..(1u32 << ats.len()) {
        let subset: BTreeSet<usize> =
            (0..ats.len()).filter(|i| mask >> i & 1 == 1).collect();
        if is_unsat(&subset) {
            unsat.push(subset);
        }
    }
    let minimal: Vec<BTreeSet<usize>> = unsat
        .iter()
        .filter(|s| !unsat.iter().any(|t| t.len() < s.len() && t.is_subset(*s)))
        .cloned()
        .collect();
    minimal
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn smelter_two_minimal_assemblies() {
        let (n, models) = minimal_assemblies(&[(Drawing::Smelter, 10)], &[]);
        assert_eq!(n, 4);
        assert_eq!(models.len(), 2);
        let rendered: BTreeSet<String> = models.iter().map(|&m| render_model(m)).collect();
        assert!(rendered.contains("smelter 1.0, belt 1.0, inserter 1.0, power 2.0"));
        assert!(rendered.contains("smelter 1.0, belt 2.0, inserter 2.0, power 1.0"));
    }

    #[test]
    fn smelter_plus_station_unsat_unique_core() {
        let goals = [(Drawing::Smelter, 10), (Drawing::Station, 10)];
        let (n, models) = minimal_assemblies(&goals, &[]);
        assert!(models.is_empty() && n == usize::MAX);
        let cores = minimal_unsat_bullet_subsets(&goals);
        assert_eq!(cores, vec![BTreeSet::from([2, 3, 4])]);
        // atom level: {belt2->inserter2 (4), conflict (6), station->belt2 (7), station->power2 (8)}
        let atom_cores = minimal_unsat_atom_subsets(&goals);
        assert_eq!(atom_cores, vec![BTreeSet::from([4, 6, 7, 8])]);
    }

    #[test]
    fn forbidding_inserter1_leaves_one_route() {
        let (n, models) =
            minimal_assemblies(&[(Drawing::Smelter, 10)], &[var(Drawing::Inserter, 10)]);
        assert_eq!(n, 4);
        assert_eq!(models.len(), 1);
        assert_eq!(
            render_model(models[0]),
            "smelter 1.0, belt 2.0, inserter 2.0, power 1.0"
        );
    }
}
