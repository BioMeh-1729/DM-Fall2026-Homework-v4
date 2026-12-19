//! A small self-contained DPLL SAT solver (unit propagation + branching)
//! and DIMACS CNF reading/writing.  It is used for the Minesweeper CNF
//! (task 5), the Tseitin miters (task 7) and minimal unsat-core search.

/// Normalise clauses in place: sort literals, drop duplicate literals,
/// drop tautological clauses, drop duplicate clauses (order preserving).
pub fn normalise(clauses: &mut Vec<Vec<i32>>) {
    let mut out: Vec<Vec<i32>> = Vec::new();
    for cl in clauses.iter_mut() {
        cl.sort_unstable();
        cl.dedup();
        if cl.windows(2).any(|w| w[0] == -w[1]) {
            continue; // tautology
        }
        if !out.contains(cl) {
            out.push(cl.clone());
        }
    }
    *clauses = out;
}

/// Solve a CNF.  Variables are `1..=nvars`.  Returns a model as
/// `assignment[v] == true/false` (index 0 unused), or `None` if UNSAT.
pub fn solve(clauses_in: &[Vec<i32>], nvars: usize) -> Option<Vec<bool>> {
    let mut clauses = clauses_in.to_vec();
    normalise(&mut clauses);
    let mut assign = vec![false; nvars + 1];
    let mut decided = vec![false; nvars + 1];
    dpll(&clauses, &mut assign, &mut decided).then_some(assign)
}

fn lit_value(lit: i32, assign: &[bool], decided: &[bool]) -> Option<bool> {
    let v = lit.unsigned_abs() as usize;
    if decided[v] {
        Some(if lit > 0 { assign[v] } else { !assign[v] })
    } else {
        None
    }
}

fn dpll(clauses: &[Vec<i32>], assign: &mut Vec<bool>, decided: &mut Vec<bool>) -> bool {
    // Unit propagation loop.  On entry returns false-having-modified state
    // is avoided by cloning at branching points (formulas here are tiny).
    loop {
        let mut all_sat = true;
        let mut unit: Option<i32> = None;
        for cl in clauses {
            let mut sat = false;
            let mut unassigned: Vec<i32> = Vec::new();
            for &lit in cl {
                match lit_value(lit, assign, decided) {
                    Some(true) => {
                        sat = true;
                        break;
                    }
                    Some(false) => {}
                    None => unassigned.push(lit),
                }
            }
            if sat {
                continue;
            }
            all_sat = false;
            if unassigned.is_empty() {
                return false; // conflict: empty clause under assignment
            }
            if unassigned.len() == 1 {
                unit = Some(unassigned[0]);
                break;
            }
        }
        if all_sat {
            return true;
        }
        match unit {
            Some(lit) => {
                let v = lit.unsigned_abs() as usize;
                assign[v] = lit > 0;
                decided[v] = true;
            }
            None => break,
        }
    }
    // Branch on the first unassigned variable of an unsatisfied clause.
    let mut branch_var: Option<usize> = None;
    'outer: for cl in clauses {
        let mut sat = false;
        for &lit in cl {
            if lit_value(lit, assign, decided) == Some(true) {
                sat = true;
                break;
            }
        }
        if sat {
            continue;
        }
        for &lit in cl {
            let v = lit.unsigned_abs() as usize;
            if !decided[v] {
                branch_var = Some(v);
                break 'outer;
            }
        }
    }
    let v = match branch_var {
        Some(v) => v,
        None => return true,
    };
    for value in [true, false] {
        let mut a2 = assign.clone();
        let mut d2 = decided.clone();
        a2[v] = value;
        d2[v] = true;
        if dpll(clauses, &mut a2, &mut d2) {
            *assign = a2;
            *decided = d2;
            return true;
        }
    }
    false
}

/// Verify that `assignment` satisfies every clause.
pub fn satisfies(clauses: &[Vec<i32>], assignment: &[bool]) -> bool {
    clauses.iter().all(|cl| {
        cl.iter().any(|&lit| {
            let v = lit.unsigned_abs() as usize;
            assignment.get(v).cloned().unwrap_or(false) == (lit > 0)
        })
    })
}

/// Render a CNF in DIMACS format.
pub fn to_dimacs(clauses: &[Vec<i32>], nvars: usize) -> String {
    let mut s = format!("p cnf {} {}\n", nvars, clauses.len());
    for cl in clauses {
        for lit in cl {
            s.push_str(&format!("{} ", lit));
        }
        s.push_str("0\n");
    }
    s
}

/// Parse DIMACS text (`c` comments and the `p cnf` header are handled;
/// clauses may span lines).  Returns `(nvars, clauses)`.
pub fn parse_dimacs(text: &str) -> (usize, Vec<Vec<i32>>) {
    let mut nvars = 0usize;
    let mut nums: Vec<i32> = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if line.starts_with('p') {
            let parts: Vec<&str> = line.split_whitespace().collect();
            if parts.len() >= 3 {
                nvars = parts[2].parse().unwrap_or(0);
            }
            continue;
        }
        for tok in line.split_whitespace() {
            if let Ok(v) = tok.parse::<i32>() {
                if v == 0 {
                    // finish clause (collected below via sentinel handling)
                    nums.push(0);
                } else {
                    nums.push(v);
                }
            }
        }
    }
    let mut clauses = Vec::new();
    let mut cur = Vec::new();
    for v in nums {
        if v == 0 {
            clauses.push(std::mem::take(&mut cur));
        } else {
            cur.push(v);
            nvars = nvars.max(v.unsigned_abs() as usize);
        }
    }
    (nvars, clauses)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tiny_sat_unsat() {
        let sat = vec![vec![1, 2], vec![-1, -2], vec![-2]];
        let m = solve(&sat, 2).expect("SAT");
        assert!(satisfies(&sat, &m));
        assert!(!m[2] && m[1]);
        let unsat = vec![vec![1], vec![-1]];
        assert!(solve(&unsat, 1).is_none());
        let pigeon = vec![vec![1, 2], vec![-1, -2], vec![1, -2], vec![-1, 2]];
        assert!(solve(&pigeon, 2).is_none());
    }

    #[test]
    fn dimacs_roundtrip() {
        let cls = vec![vec![1, -2], vec![3]];
        let text = to_dimacs(&cls, 3);
        let (n, back) = parse_dimacs(&text);
        assert_eq!(n, 3);
        assert_eq!(back, cls);
    }
}
