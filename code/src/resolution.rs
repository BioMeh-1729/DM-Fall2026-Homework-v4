//! Task 6: resolution refutations and a checker for resolution proofs.
//!
//! Proof file format (one step per line, `#` starts a comment):
//!
//! ```text
//! C <id> <lit>... 0      input (premise) clause, id is a positive integer
//! R <id> <p1> <p2> <lit>... 0   resolvent of clauses p1,p2, claimed literals
//! ```
//!
//! A step is accepted iff the two parents exist (earlier ids), they contain
//! exactly one complementary pair of literals `l, ¬l`, and the claimed
//! clause equals `(p1 ∪ p2) \ {l, ¬l}` as a set.  The whole file is a valid
//! refutation iff every step is accepted and the last clause is empty.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub enum StepKind {
    Premise,
    Resolvent(usize, usize),
}

#[derive(Debug, Clone)]
pub struct Step {
    pub id: usize,
    pub kind: StepKind,
    pub clause: BTreeSet<i32>,
}

#[derive(Debug, Clone)]
pub struct Verdict {
    pub id: usize,
    pub ok: bool,
    pub message: String,
}

/// Parse the proof text described above.
pub fn parse_proof(text: &str) -> Result<Vec<Step>, String> {
    let mut steps = Vec::new();
    for (ln, raw) in text.lines().enumerate() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        let toks: Vec<&str> = line.split_whitespace().collect();
        let err = |msg: &str| format!("line {}: {}", ln + 1, msg);
        if toks.len() < 3 {
            return Err(err("too few fields"));
        }
        let id: usize = toks[1].parse().map_err(|_| err("bad id"))?;
        let kind = match toks[0] {
            "C" => StepKind::Premise,
            "R" => {
                if toks.len() < 4 {
                    return Err(err("resolvent needs two parents"));
                }
                let p1: usize = toks[2].parse().map_err(|_| err("bad parent"))?;
                let p2: usize = toks[3].parse().map_err(|_| err("bad parent"))?;
                StepKind::Resolvent(p1, p2)
            }
            other => return Err(err(&format!("unknown tag {}", other))),
        };
        let lit_start = if matches!(kind, StepKind::Premise) { 2 } else { 4 };
        let mut clause = BTreeSet::new();
        for tok in &toks[lit_start..] {
            let v: i32 = tok.parse().map_err(|_| err("bad literal"))?;
            if v == 0 {
                break;
            }
            clause.insert(v);
        }
        steps.push(Step { id, kind, clause });
    }
    Ok(steps)
}

/// Check every step; returns one verdict per step, in file order.
pub fn check_proof(steps: &[Step]) -> Vec<Verdict> {
    let mut by_id: BTreeMap<usize, &Step> = BTreeMap::new();
    let mut verdicts = Vec::new();
    for step in steps {
        let (ok, message) = match &step.kind {
            StepKind::Premise => {
                if by_id.contains_key(&step.id) {
                    (false, "duplicate id".to_string())
                } else {
                    (true, "premise accepted".to_string())
                }
            }
            StepKind::Resolvent(p1, p2) => {
                match (by_id.get(p1), by_id.get(p2)) {
                    (Some(a), Some(b)) => {
                        let pivots: Vec<i32> =
                            a.clause.iter().cloned().filter(|l| b.clause.contains(&-l)).collect();
                        if pivots.len() != 1 {
                            (
                                false,
                                format!(
                                    "parents have {} complementary pairs, need exactly 1",
                                    pivots.len()
                                ),
                            )
                        } else {
                            let l = pivots[0];
                            let mut expected: BTreeSet<i32> =
                                a.clause.union(&b.clause).cloned().collect();
                            expected.remove(&l);
                            expected.remove(&-l);
                            if expected == step.clause {
                                (true, format!("valid resolvent on literal {}", l))
                            } else {
                                (false, format!("expected resolvent {:?}, got {:?}", expected, step.clause))
                            }
                        }
                    }
                    _ => (false, "unknown parent id".to_string()),
                }
            }
        };
        verdicts.push(Verdict { id: step.id, ok, message });
        by_id.insert(step.id, step);
    }
    verdicts
}

/// True iff all steps check out and the last clause is empty.
pub fn is_valid_refutation(steps: &[Step]) -> bool {
    if steps.is_empty() {
        return false;
    }
    let verdicts = check_proof(steps);
    verdicts.iter().all(|v| v.ok) && steps.last().unwrap().clause.is_empty()
}

/// Render a clause for display, e.g. `(A ∨ ¬B)`.
pub fn render_clause(clause: &BTreeSet<i32>, names: &[&str]) -> String {
    if clause.is_empty() {
        return "□".to_string();
    }
    let parts: Vec<String> = clause
        .iter()
        .map(|&l| {
            let name = names.get(l.unsigned_abs() as usize - 1).cloned().unwrap_or("?");
            if l > 0 { name.to_string() } else { format!("¬{}", name) }
        })
        .collect();
    format!("({})", parts.join(" ∨ "))
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOOD: &str = "\
C 1 1 2 0
C 2 -1 3 0
C 3 -2 3 0
C 4 -3 0
R 5 4 2 -1 0
R 6 4 3 -2 0
R 7 1 5 2 0
R 8 7 6 0
";

    #[test]
    fn task6_proof_checks() {
        let steps = parse_proof(GOOD).unwrap();
        assert!(is_valid_refutation(&steps));
    }

    #[test]
    fn bad_step_rejected() {
        // Step 7 falsely claims (A) instead of (B).
        let bad = GOOD.replace("R 7 1 5 2 0", "R 7 1 5 1 0");
        let steps = parse_proof(&bad).unwrap();
        let verdicts = check_proof(&steps);
        assert!(verdicts.iter().take(6).all(|v| v.ok));
        assert!(!verdicts[6].ok);
        assert!(!is_valid_refutation(&steps));
    }
}
