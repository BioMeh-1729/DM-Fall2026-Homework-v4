//! Task 7: bit-blasted miter for `(x << 1) >> 1` vs `x` (and vs the fixed
//! `x & ((1 << (n-1)) - 1)`), Tseitin-encoded into CNF.
//!
//! Shifts by a constant are pure wiring: for width `n`
//! `(x << 1) >> 1` has bit `i = x_i` for `i < n-1` and bit `n-1 = 0`.
//! The miter therefore consists of one XOR gate per bit comparing the
//! shifted value with the right-hand side, followed by a binary OR tree;
//! the output variable `m` of the OR tree is asserted (unit clause).
//!
//! Variables: inputs `x_0..x_{n-1}` are `1..=n`; XOR outputs `d_0..d_{n-1}`
//! are `n+1 ..= 2n`; OR outputs are `2n+1 ..= 3n-1`, the last one is the
//! miter output.  Gate clauses are generated generically first and then
//! the *actual* inputs are substituted: a literal that is the constant
//! `0` (false) is dropped, a clause containing the constant `1` (true) is
//! tautological and discarded, duplicate literals are merged.  This is
//! exactly the counting convention of task 7.5.

/// Internal literal/work representation for Tseitin generation:
/// positive `v` = variable `v`, negative = negated variable,
/// `i32::MIN` sentinel is not used; constants are handled by a separate
/// substitution pass over gate instances built from `Arg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(dead_code)] // `True` is kept for completeness of the substitution logic
enum Arg {
    Var(u32),
    True,
    False,
}

fn arg_lit(a: Arg, neg: bool) -> Option<i32> {
    // Returns Some(literal), or None for the constant 1 (tautology marker
    // handled by caller via return of i32::MAX), False literal is dropped.
    match (a, neg) {
        (Arg::True, false) | (Arg::False, true) => Some(i32::MAX), // constant true
        (Arg::True, true) | (Arg::False, false) => None,          // constant false: drop
        (Arg::Var(v), false) => Some(v as i32),
        (Arg::Var(v), true) => Some(-(v as i32)),
    }
}

/// Append the (substituted) clauses for `out ↔ a XOR b`.
fn xor_clauses(out: u32, a: Arg, b: Arg, cls: &mut Vec<Vec<i32>>) {
    // (a ∨ b ∨ ¬out), (a ∨ ¬b ∨ out), (¬a ∨ b ∨ out), (¬a ∨ ¬b ∨ ¬out)
    let templates: [(bool, bool, bool); 4] = [
        (false, false, true),  // a, b, ¬out     (neg flags: a, b, out)
        (false, true, false),  // a, ¬b, out
        (true, false, false),  // ¬a, b, out
        (true, true, true),    // ¬a, ¬b, ¬out
    ];
    for (na, nb, no) in templates {
        let mut cl: Vec<i32> = Vec::new();
        let mut taut = false;
        for (arg, neg) in [(a, na), (b, nb)] {
            match arg_lit(arg, neg) {
                Some(i32::MAX) => taut = true,
                Some(l) => cl.push(l),
                None => {}
            }
        }
        match arg_lit(Arg::Var(out), no) {
            Some(i32::MAX) => taut = true,
            Some(l) => cl.push(l),
            None => {}
        }
        if taut {
            continue;
        }
        cl.sort_unstable();
        cl.dedup();
        if cl.windows(2).any(|w| w[0] == -w[1]) {
            continue;
        }
        cls.push(cl);
    }
}

/// Append the (substituted) clauses for `out ↔ a OR b`:
/// `(¬a ∨ out), (¬b ∨ out), (a ∨ b ∨ ¬out)`.
fn or_clauses(out: u32, a: Arg, b: Arg, cls: &mut Vec<Vec<i32>>) {
    let templates: [((Arg, bool), (Arg, bool), (Arg, bool)); 3] = [
        ((a, true), (Arg::Var(out), false), (Arg::False, false)),
        ((b, true), (Arg::Var(out), false), (Arg::False, false)),
        ((a, false), (b, false), (Arg::Var(out), true)),
    ];
    for (t1, t2, t3) in templates {
        let mut cl: Vec<i32> = Vec::new();
        let mut taut = false;
        let mut present = true;
        for (arg, neg) in [t1, t2, t3] {
            match arg_lit(arg, neg) {
                Some(i32::MAX) => taut = true,
                Some(l) => cl.push(l),
                None => {}
            }
        }
        if arg_lit(t3.0, t3.1).is_none() && matches!(t3.0, Arg::False) {
            present = false; // third slot unused in length-2 templates
        }
        let _ = present;
        if taut {
            continue;
        }
        cl.sort_unstable();
        cl.dedup();
        if cl.windows(2).any(|w| w[0] == -w[1]) {
            continue;
        }
        cls.push(cl);
    }
}

/// Build the miter for width `n`: left side `(x<<1)>>1`, right side is
/// `x` when `fixed == false`, and `x & ((1<<(n-1))-1)` when `fixed`.
/// Returns `(nvars, clauses, miter_output_var, input_vars)`.
pub fn build_miter(n: usize, fixed: bool) -> (usize, Vec<Vec<i32>>, u32, Vec<u32>) {
    let inputs: Vec<u32> = (1..=n as u32).collect();
    let d_start = n as u32 + 1;
    let mut cls: Vec<Vec<i32>> = Vec::new();
    // XOR gates per bit.
    for i in 0..n {
        let d = d_start + i as u32;
        // LHS bit: x_i for i<n-1, constant 0 for i=n-1.
        let lhs = if i + 1 < n { Arg::Var(inputs[i]) } else { Arg::False };
        // RHS bit: x_i (plain) or x & mask: x_i for i<n-1, 0 for i=n-1.
        let rhs = if !fixed || i + 1 < n {
            Arg::Var(inputs[i])
        } else {
            Arg::False
        };
        xor_clauses(d, lhs, rhs, &mut cls);
    }
    // OR tree over d_0..d_{n-1} (left fold); for n==1 the single d_0 is
    // the miter output (no OR gate needed), handled by miter var below.
    let mut or_next = 2 * n as u32 + 1;
    let mut acc: Option<u32> = None;
    let miter_out: u32;
    if n == 1 {
        miter_out = d_start;
    } else {
        let mut cur = Arg::Var(d_start);
        for i in 1..n {
            let out = or_next;
            or_next += 1;
            or_clauses(out, cur, Arg::Var(d_start + i as u32), &mut cls);
            cur = Arg::Var(out);
            acc = Some(out);
        }
        miter_out = acc.unwrap();
    }
    // Assert miter output = 1.
    cls.push(vec![miter_out as i32]);
    let nvars = (or_next - 1) as usize;
    (nvars, cls, miter_out, inputs)
}

/// Extract `x` from a model of the miter CNF (`inputs[i]` = bit `x_i`).
pub fn extract_x(model: &[bool], inputs: &[u32]) -> u32 {
    let mut x = 0u32;
    for (i, &v) in inputs.iter().enumerate() {
        if model[v as usize] {
            x |= 1 << i;
        }
    }
    x
}

/// The plain (non-CNF) `(x<<1)>>1` value at width `n`.
pub fn shifted(x: u32, n: u32) -> u32 {
    let mask = if n >= 32 { u32::MAX } else { (1u32 << n) - 1 };
    ((x << 1) & mask) >> 1
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sat;

    #[test]
    fn miter_n4_counts_and_counterexample() {
        let (nvars, cls, _out, inputs) = build_miter(4, false);
        assert_eq!(nvars, 11);
        assert_eq!(cls.len(), 18);
        let model = sat::solve(&cls, nvars).expect("SAT: counterexample exists");
        let x = extract_x(&model, &inputs);
        assert_ne!(shifted(x, 4), x & 0xF);
        assert_eq!(x & 0x8, 0x8, "any counterexample has the top bit set");
    }

    #[test]
    fn fixed_miter_unsat() {
        for n in 1..=6usize {
            let (nvars, cls, _, _) = build_miter(n, true);
            assert!(sat::solve(&cls, nvars).is_none(), "n={} must be UNSAT", n);
        }
    }

    #[test]
    fn counts_formula() {
        for n in 1..=8usize {
            let (nvars, cls, _, _) = build_miter(n, false);
            // vars = 3n-1 (n>=2), clauses after substitution = 5n-2
            if n >= 2 {
                assert_eq!(nvars, 3 * n - 1);
                assert_eq!(cls.len(), 5 * n - 2);
            }
        }
    }
}
