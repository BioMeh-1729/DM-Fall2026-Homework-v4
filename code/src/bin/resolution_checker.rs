//! Resolution-proof checker (task 6.4).
//!
//! Usage: `resolution_checker <proof.txt>`
//!
//! Format (see `resolution` module): `C id lits... 0` for premises and
//! `R id parent1 parent2 lits... 0` for resolvents.  Prints a verdict for
//! every step and a final verdict; exit code 0 iff the file is a valid
//! refutation (all steps OK and the last clause empty), 1 otherwise.

use boolean_algebra_homework::resolution;
use std::process::exit;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: {} <proof.txt>", args[0]);
        exit(2);
    }
    let text = std::fs::read_to_string(&args[1]).unwrap_or_else(|e| {
        eprintln!("cannot read {}: {}", args[1], e);
        exit(2);
    });
    let steps = match resolution::parse_proof(&text) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("parse error: {}", e);
            exit(2);
        }
    };
    // Clause rendering: A,B,C for the task-6.1 variables; generic x1..xn
    // names when the proof uses more variables (e.g. the pigeonhole proof
    // of task 6.3), instead of "?" placeholders.
    let max_var = steps
        .iter()
        .flat_map(|s| s.clause.iter().map(|l| l.unsigned_abs() as usize))
        .max()
        .unwrap_or(0);
    let owned_names: Vec<String> = if max_var <= 3 {
        ["A", "B", "C"].iter().map(|s| s.to_string()).collect()
    } else {
        (1..=max_var).map(|i| format!("x{i}")).collect()
    };
    let names: Vec<&str> = owned_names.iter().map(|s| s.as_str()).collect();
    let verdicts = resolution::check_proof(&steps);
    for (step, verdict) in steps.iter().zip(verdicts.iter()) {
        println!(
            "step {} {} {} : {}",
            step.id,
            match step.kind {
                resolution::StepKind::Premise => "premise".to_string(),
                resolution::StepKind::Resolvent(p1, p2) => format!("resolvent of {} and {}", p1, p2),
            },
            resolution::render_clause(&step.clause, &names),
            if verdict.ok { format!("OK ({})", verdict.message) } else { format!("ERROR ({})", verdict.message) }
        );
    }
    if resolution::is_valid_refutation(&steps) {
        println!("VERDICT: valid refutation, last clause is empty");
    } else {
        println!("VERDICT: NOT a valid refutation");
        exit(1);
    }
}
