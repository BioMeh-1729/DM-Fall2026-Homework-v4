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
    let names = ["A", "B", "C"];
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
