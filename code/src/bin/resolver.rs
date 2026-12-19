//! Book resolver (bonus B.5).
//!
//! Usage: `resolver <drawing>... [--forbid <drawing>:<version>]...`
//! e.g. `resolver smelter` or `resolver smelter station --forbid inserter:1.0`
//!
//! The requested drawings must be installed at version 1.0.  The resolver
//! prints either all minimal (by number of drawings) assemblies together
//! with their size, or `UNSAT` with all inclusion-minimal conflicts
//! (sets of book bullets that are already incompatible with the goals).

use boolean_algebra_homework::bonus_b::{self, Drawing};
use std::process::exit;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut goals: Vec<Drawing> = Vec::new();
    let mut forbidden: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--forbid" {
            i += 1;
            if i >= args.len() {
                eprintln!("--forbid needs <drawing>:<version>");
                exit(2);
            }
            let spec = &args[i];
            let (name, ver) = spec.split_once(':').unwrap_or_else(|| {
                eprintln!("bad --forbid spec: {}", spec);
                exit(2);
            });
            let d = bonus_b::parse_drawing(name).unwrap_or_else(|| {
                eprintln!("unknown drawing: {}", name);
                exit(2);
            });
            let v: u32 = ver.replace('.', "").parse().unwrap_or_else(|_| {
                eprintln!("bad version: {}", ver);
                exit(2);
            });
            forbidden.push(bonus_b::var(d, v));
        } else {
            match bonus_b::parse_drawing(&args[i]) {
                Some(d) => goals.push(d),
                None => {
                    eprintln!("unknown drawing: {}", args[i]);
                    exit(2);
                }
            }
        }
        i += 1;
    }
    if goals.is_empty() {
        eprintln!("usage: resolver <drawing>... [--forbid <drawing>:<version>]...");
        exit(2);
    }
    let goal_pairs: Vec<(Drawing, u32)> = goals.iter().map(|&d| (d, 10)).collect();
    let (n, models) = bonus_b::minimal_assemblies(&goal_pairs, &forbidden);
    if models.is_empty() {
        println!("UNSAT: no assembly satisfies the goals");
        let cores = bonus_b::minimal_unsat_bullet_subsets(&goal_pairs);
        let names = bonus_b::bullet_names();
        for core in &cores {
            let parts: Vec<&str> = core.iter().map(|&i| names[i]).collect();
            println!("minimal conflict: {{{}}}", parts.join("; "));
        }
        exit(1);
    }
    println!("minimal assemblies use {} drawings:", n);
    for m in &models {
        println!("  {}", bonus_b::render_model(*m));
    }
}
