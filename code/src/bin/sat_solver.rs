//! Minimal DIMACS SAT solver (DPLL, see `boolean-algebra-homework` library).
//!
//! Usage: `sat_solver <file.dimacs>`
//! Prints `SAT` plus the values of variables 1..=n, or `UNSAT`.

use boolean_algebra_homework::sat;
use std::process::exit;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: {} <file.dimacs>", args[0]);
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {}", args[1], e);
        exit(2);
    });
    let (nvars, clauses) = sat::parse_dimacs(&text);
    match sat::solve(&clauses, nvars) {
        Some(model) => {
            println!("SAT ({} variables, {} clauses)", nvars, clauses.len());
            let vals: Vec<String> = (1..=nvars)
                .map(|v| format!("{}:{}", v, if model[v] { 1 } else { 0 }))
                .collect();
            println!("{}", vals.join(" "));
            assert!(sat::satisfies(&clauses, &model));
        }
        None => println!("UNSAT ({} variables, {} clauses)", nvars, clauses.len()),
    }
}
