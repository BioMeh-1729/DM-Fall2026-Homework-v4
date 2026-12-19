//! Verification driver for all tasks of DM-Fall2026-BooleanAlgebra-Homework-v4.
//!
//! Running the binary recomputes every number quoted in the written
//! solution and asserts them; a failed assertion aborts with a panic.
//! Usage: `homework [output-dir]` (default `output`).  DIMACS files for
//! tasks 5 and 7 and resolution proofs for task 6 are written there.

use boolean_algebra_homework::bonus_a;
use boolean_algebra_homework::bonus_b::{self, Drawing};
use boolean_algebra_homework::bonus_c;
use boolean_algebra_homework::codes;
use boolean_algebra_homework::lut;
use boolean_algebra_homework::mines;
use boolean_algebra_homework::qm;
use boolean_algebra_homework::resolution;
use boolean_algebra_homework::robdd::Robdd;
use boolean_algebra_homework::sat;
use boolean_algebra_homework::tseitin;
use boolean_algebra_homework::util;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

fn group8(s: &str) -> String {
    s.as_bytes()
        .chunks(8)
        .map(|c| std::str::from_utf8(c).unwrap())
        .collect::<Vec<_>>()
        .join(" ")
}

// ---------------------------------------------------------------- task 1
fn monomial3(mask: usize) -> String {
    // mask bit2 = x, bit1 = y, bit0 = z
    let mut parts = Vec::new();
    for (bit, name) in [(2, "x"), (1, "y"), (0, "z")] {
        if mask >> bit & 1 == 1 {
            parts.push(name);
        }
    }
    if parts.is_empty() { "1".into() } else { parts.join("") }
}

fn task1() {
    println!("== Task 1: majority ===");
    let maj = util::truth_table(3, |v| v.iter().filter(|&&b| b).count() >= 2);
    for i in 0..8 {
        println!("  {} -> {}", format!("{:03b}", i), maj[i] as u8);
    }
    let minterms: Vec<usize> = (0..8).filter(|&i| maj[i]).collect();
    let maxterms: Vec<usize> = (0..8).filter(|&i| !maj[i]).collect();
    println!("  SDNF minterms {:?} ({} terms)", minterms, minterms.len());
    println!("  SKNF maxterms {:?} ({} terms)", maxterms, maxterms.len());
    assert_eq!(minterms.len() + maxterms.len(), 8);
    let mons = util::anf_monomials(&maj);
    let poly: Vec<String> = mons.iter().map(|&m| monomial3(m)).collect();
    println!("  Zhegalin: {} ({} monomials)", poly.join(" ⊕ "), mons.len());
    for x in 0..8 {
        assert_eq!(util::eval_anf(&mons, x), maj[x]);
    }

    let parity = util::truth_table(3, |v| v.iter().filter(|&&b| b).count() % 2 == 1);
    let nor = util::truth_table(3, |v| !v[0] && !v[1] && !v[2]);
    let or3 = util::truth_table(3, |v| v[0] || v[1] || v[2]);
    let counts = |tt: &[bool]| {
        (
            tt.iter().filter(|&&b| b).count(),
            tt.iter().filter(|&&b| !b).count(),
            util::anf_monomials(tt).len(),
        )
    };
    println!("  majority (SDNF, SKNF, Zhegalin) = {:?}", counts(&maj));
    println!("  parity   (SDNF, SKNF, Zhegalin) = {:?}", counts(&parity));
    println!("  NOR3     (SDNF, SKNF, Zhegalin) = {:?}", counts(&nor));
    println!("  OR3      (SDNF, SKNF, Zhegalin) = {:?}", counts(&or3));
    assert_eq!(counts(&maj), (4, 4, 3));
    assert_eq!(counts(&parity), (4, 4, 3));
    assert_eq!(counts(&nor), (1, 7, 8));
    assert_eq!(counts(&or3), (7, 1, 7));

    // Task 1.5 example: f = ¬x ∧ ¬y ∧ z, Zhegalin has 4 monomials > 1 minterm.
    let f = util::truth_table(3, |v| !v[0] && !v[1] && v[2]);
    let fm = util::anf_monomials(&f);
    let fpoly: Vec<String> = fm.iter().map(|&m| monomial3(m)).collect();
    println!(
        "  task1.5 f=¬x∧¬y∧z: SDNF terms={}, Zhegalin {} monomials: {}",
        f.iter().filter(|&&b| b).count(),
        fm.len(),
        fpoly.join(" ⊕ ")
    );
    assert_eq!(f.iter().filter(|&&b| b).count(), 1);
    assert_eq!(fm.len(), 4);
    for x in 0..8 {
        assert_eq!(util::eval_anf(&fm, x), f[x]);
    }
    println!("  task 1 OK\n");
}

// ---------------------------------------------------------------- task 2
fn task2() {
    println!("=== Task 2: Karnaugh / Quine-McCluskey ===");
    let on: BTreeSet<u32> = [0, 1, 2, 5, 6, 7, 8, 9, 10, 14].into_iter().collect();
    let dc: BTreeSet<u32> = [3, 11, 15].into_iter().collect();
    let primes = qm::prime_implicants(&on, &dc);
    for (t, cov) in &primes {
        println!("  prime {} = {} covers {:?}", t, qm::term_to_formula(t), cov);
    }
    let (terms, lits, sols) = qm::minimum_cover(&on, &primes);
    println!("  minimum DNF: {} terms, {} literals: {}", terms, lits, qm::cover_to_formula(&sols[0]));
    assert_eq!((terms, lits), (3, 4));
    assert_eq!(sols.len(), 1);

    // invented example for 2.3: h true on {1,5,7,9,10,11,13,14,15}
    println!("  -- task 2.3 invented function h, on = {{1,5,7,9,10,11,13,14,15}}:");
    let on_h: BTreeSet<u32> = [1, 5, 7, 9, 10, 11, 13, 14, 15].into_iter().collect();
    let primes_h = qm::prime_implicants(&on_h, &BTreeSet::new());
    for (t, cov) in &primes_h {
        println!("    prime {} covers {:?}", t, cov);
    }
    let (ht, hl, hs) = qm::minimum_cover(&on_h, &primes_h);
    println!("    optimum: {} terms, {} literals: {}", ht, hl, qm::cover_to_formula(&hs[0]));
    assert_eq!((ht, hl), (3, 6));
    let good = qm::greedy_paths_with_first(&on_h, &primes_h, "--01");
    let bad = qm::greedy_paths_with_first(&on_h, &primes_h, "1--1");
    println!("    first step all primes cover 4; good --01 -> path lengths {:?}; bad 1--1 -> lengths {:?}", good.iter().map(|p| p.len()).collect::<Vec<_>>(), bad.iter().map(|p| p.len()).collect::<Vec<_>>());
    assert!(good.iter().all(|p| p.len() == 3));
    assert!(bad.iter().all(|p| p.len() == 4));

    // task 2.4: g
    println!("  -- task 2.4 g, on = {{0,1,2,3,4,7,9,10}}:");
    let on_g: BTreeSet<u32> = [0, 1, 2, 3, 4, 7, 9, 10].into_iter().collect();
    let primes_g = qm::prime_implicants(&on_g, &BTreeSet::new());
    for (t, cov) in &primes_g {
        println!("    prime {} = {} covers {:?}", t, qm::term_to_formula(t), cov);
    }
    let (gt, gl, gs) = qm::minimum_cover(&on_g, &primes_g);
    println!("    minimum DNF: {} terms, {} literals: {}", gt, gl, qm::cover_to_formula(&gs[0]));
    assert_eq!((gt, gl), (4, 12));
    let gpaths = qm::greedy_paths(&on_g, &primes_g);
    println!("    greedy: {} paths, all of length {}", gpaths.len(), gpaths[0].len());
    assert!(gpaths.iter().all(|p| p.len() == 5));
    println!("  task 2 OK\n");
}

// ---------------------------------------------------------------- task 3
fn nand(a: bool, b: bool) -> bool {
    !(a && b)
}

fn task3() {
    println!("=== Task 3: Post classes ===");
    let and2 = util::truth_table(2, |v| v[0] && v[1]);
    let or2 = util::truth_table(2, |v| v[0] || v[1]);
    let xor2 = util::truth_table(2, |v| v[0] ^ v[1]);
    let not1 = util::truth_table(1, |v| !v[0]);
    let nand2 = util::truth_table(2, |v| nand(v[0], v[1]));
    let maj3 = util::truth_table(3, |v| v.iter().filter(|&&b| b).count() >= 2);

    // (class, in-example predicate holds, out-example predicate fails)
    let checks: [(&str, bool, bool); 5] = [
        ("T0", util::in_t0(&and2), !util::in_t0(&not1)),
        ("T1", util::in_t1(&or2), !util::in_t1(&nand2)),
        ("M", util::in_m(&and2), !util::in_m(&xor2)),
        ("L", util::in_l(&xor2), !util::in_l(&and2)),
        ("S", util::in_s(&maj3), !util::in_s(&and2)),
    ];
    for (name, inn, out) in checks {
        println!("  {}: in-example ok={}, out-example ok={}", name, inn, out);
        assert!(inn && out);
    }

    // NAND constructions (each call below is one physical gate)
    let not_gates = |x: bool| nand(x, x); // 1 gate
    let and_gates = 2; // NAND then NOT
    let or_gates = 3; // two NOTs then NAND
    println!("  NAND: NOT=1 gate, AND={} gates, OR={} gates", and_gates, or_gates);
    assert!((0..2).all(|i| not_gates(i == 1) == (i == 0)));

    // systems of 3.3 / 3.4
    assert!(util::in_m(&and2) && util::in_m(&or2) && !util::in_m(&not1));
    assert!(util::in_t0(&xor2) && util::in_t0(&and2) && !util::in_t0(&not1));
    let const1 = vec![true, true];
    assert!(
        !util::in_t0(&const1)
            && !util::in_t1(&xor2)
            && !util::in_m(&xor2)
            && !util::in_l(&and2)
            && !util::in_s(&and2)
    );
    println!("  {{∧,∨}} ⊆ M, ¬x ∉ M; {{⊕,∧}} ⊆ T0, ¬x ∉ T0");
    println!("  {{∧,⊕,1}}: witnesses 1∉T0, ⊕∉T1, ⊕∉M, ∧∉L, ∧∉S -> complete by Post");

    // 3.5 majority from NAND (6 gates) and from ∧∨¬ (5 gates)
    let maj_nand = |x: bool, y: bool, z: bool| {
        let a = nand(x, y); // gate 1: ¬(x∧y)
        let b = nand(x, z); // gate 2: ¬(x∧z)
        let c = nand(y, z); // gate 3: ¬(y∧z)
        let p = nand(a, b); // gate 4: (x∧y) ∨ (x∧z)
        let np = nand(p, p); // gate 5: ¬p
        nand(np, c) // gate 6: ¬(¬p ∧ c) = majority
    };
    for x in 0..8 {
        let (a, b, c) = (x >> 2 & 1 == 1, x >> 1 & 1 == 1, x & 1 == 1);
        let expect = (a as u8 + b as u8 + c as u8) >= 2;
        assert_eq!(maj_nand(a, b, c), expect);
        let andor = (a && b) || (a && c) || (b && c); // 3 AND + 2 OR = 5 gates
        assert_eq!(andor, expect);
    }
    println!("  majority: 6 NAND gates vs 5 gates (∧,∨,¬ — actually 3∧+2∨, no NOT)");
    println!("  task 3 OK\n");
}

// ---------------------------------------------------------------- task 4
fn print_diagram(mgr: &Robdd, root: usize, title: &str) {
    println!("  {}: {} internal nodes, {} satisfying assignments", title, mgr.size(root), mgr.count_sat(root));
    for (lvl, nodes) in mgr.levels(root) {
        let var = mgr.names[mgr.order[lvl]].clone();
        let desc: Vec<String> = nodes
            .iter()
            .map(|&(id, lo, hi)| format!("v{}[0->{},1->{}]", id, mgr.label(lo), mgr.label(hi)))
            .collect();
        println!("    level {} ({}): {}", lvl, var, desc.join(" "));
    }
}

fn task4() {
    println!("=== Task 4: ROBDD ===");
    let maj = |v: &[bool]| v.iter().filter(|&&b| b).count() >= 2;
    let mut m = Robdd::new(3, vec![0, 1, 2]);
    let r = m.build(&maj);
    print_diagram(&m, r, "majority, order x1,x2,x3");
    assert_eq!(m.size(r), 4);
    assert_eq!(m.count_sat(r), 4);

    let g = |v: &[bool]| (v[0] && v[1]) || (!v[0] && v[2]);
    let mut m1 = Robdd::new(3, vec![0, 1, 2]);
    let r1 = m1.build(&g);
    print_diagram(&m1, r1, "g, order x1,x2,x3");
    let mut m2 = Robdd::new(3, vec![1, 2, 0]);
    let r2 = m2.build(&g);
    print_diagram(&m2, r2, "g, order x2,x3,x1");
    assert_eq!(m1.size(r1), 3);
    assert_eq!(m2.size(r2), 5);

    println!("  -- f_n = OR_i (x_i ∧ y_i):");
    for n in 1..=6usize {
        let f = |v: &[bool]| (0..n).any(|i| v[2 * i] && v[2 * i + 1]);
        let mut oi = Vec::new();
        for i in 0..n {
            oi.push(2 * i);
            oi.push(2 * i + 1);
        }
        let mut os: Vec<usize> = (0..n).map(|i| 2 * i).collect();
        os.extend((0..n).map(|i| 2 * i + 1));
        let var_names: Vec<String> = (0..n)
            .flat_map(|i| [format!("x{}", i + 1), format!("y{}", i + 1)])
            .collect();
        let mut mi = Robdd::with_names(2 * n, oi, var_names.clone());
        let root_i = mi.build(&f);
        let si = mi.size(root_i);
        let mut ms = Robdd::with_names(2 * n, os, var_names);
        let root_s = ms.build(&f);
        let ss = ms.size(root_s);
        if n == 3 {
            print_diagram(&mi, root_i, "f_3 interleaved x1,y1,x2,y2,x3,y3");
            print_diagram(&ms, root_s, "f_3 segregated x1,x2,x3,y1,y2,y3");
        }
        println!("    n={}: interleaved={}, segregated={}", n, si, ss);
        assert_eq!(si, 2 * n);
        assert_eq!(ss, 2usize.pow((n + 1) as u32) - 2);
    }

    // 4.4 equivalence in one shared manager: identical roots <=> equal functions
    let mut mm = Robdd::new(3, vec![0, 1, 2]);
    let dnf = |v: &[bool]| (v[0] && v[1]) || (v[0] && v[2]) || (v[1] && v[2]);
    let cnf = |v: &[bool]| (v[0] || v[1]) && (v[0] || v[2]) && (v[1] || v[2]);
    let rmaj = mm.build(&maj);
    let rdnf = mm.build(&dnf);
    let rcnf = mm.build(&cnf);
    println!("  equivalence: majority root {}, DNF root {}, CNF root {}", rmaj, rdnf, rcnf);
    assert_eq!(rmaj, rdnf);
    assert_eq!(rdnf, rcnf);

    let xor3 = |v: &[bool]| v[0] ^ v[1] ^ v[2];
    let mut mx = Robdd::new(3, vec![0, 1, 2]);
    let rx = mx.build(&xor3);
    print_diagram(&mx, rx, "x1⊕x2⊕x3, order x1,x2,x3");
    assert_eq!(mx.size(rx), 5);
    println!("  task 4 OK\n");
}

// ---------------------------------------------------------------- task 5
fn task5(outdir: &std::path::Path) {
    println!("=== Task 5: Minesweeper ===");
    let clues = mines::original_clues();
    let open: Vec<(usize, usize)> = clues.keys().cloned().collect();
    let cls = mines::encode(&open, &clues);
    println!("  CNF: 16 variables, {} clauses (duplicates removed)", cls.len());
    let model = sat::solve(&cls, 16).expect("SAT");
    let mine_cells = mines::mines_of(&model);
    let mine_names: Vec<String> = mine_cells.iter().map(|&c| mines::cell_name(c)).collect();
    println!("  mines: {}", mine_names.join(", "));
    for r in 0..4 {
        let mut row = String::new();
        for c in 0..4 {
            if mine_cells.contains(&(r, c)) {
                row.push_str("* ");
            } else if let Some(&k) = clues.get(&(r, c)) {
                row.push_str(&format!("{} ", k));
            } else {
                row.push_str("? ");
            }
        }
        println!("    {}", row);
    }
    assert_eq!(mine_names, vec!["a1", "c1", "a3"]);
    assert_eq!(mines::count_bruteforce(&cls), 1, "solution must be unique");
    std::fs::write(outdir.join("mines.dimacs"), sat::to_dimacs(&cls, 16)).unwrap();

    let clues2 = mines::modified_clues();
    let cls2 = mines::encode(&open, &clues2);
    assert!(sat::solve(&cls2, 16).is_none());
    std::fs::write(outdir.join("mines_modified.dimacs"), sat::to_dimacs(&cls2, 16)).unwrap();
    println!("  modified board (b3: 1->0): {} clauses, UNSAT", cls2.len());
    let cores = mines::minimal_unsat_clue_subsets();
    for core in &cores {
        let names: Vec<String> = core.iter().map(|&c| mines::cell_name(c)).collect();
        println!("  minimal unsat core: {{{}}}", names.join(", "));
    }
    let got: BTreeSet<BTreeSet<(usize, usize)>> = cores.iter().cloned().collect();
    let expected: BTreeSet<BTreeSet<(usize, usize)>> = [
        BTreeSet::from([(2, 1), (3, 1)]),
        BTreeSet::from([(1, 1), (1, 2), (2, 1)]),
    ]
    .into_iter()
    .collect();
    assert_eq!(got, expected);
    println!("  task 5 OK\n");
}

// ---------------------------------------------------------------- task 6
const TASK6_PROOF: &str = "\
C 1 1 2 0
C 2 -1 3 0
C 3 -2 3 0
C 4 -3 0
R 5 4 2 -1 0
R 6 4 3 -2 0
R 7 1 5 2 0
R 8 7 6 0
";

const PIGEON_PROOF: &str = "\
C 1 1 2 0
C 2 3 4 0
C 3 5 6 0
C 4 -1 -3 0
C 5 -1 -5 0
C 6 -3 -5 0
C 7 -2 -4 0
C 8 -2 -6 0
C 9 -4 -6 0
R 10 1 8 1 -6 0
R 11 3 6 -3 6 0
R 12 10 11 1 -3 0
R 13 4 12 -3 0
R 14 2 7 3 -2 0
R 15 1 14 1 3 0
R 16 2 9 3 -6 0
R 17 3 5 -1 6 0
R 18 16 17 3 -1 0
R 19 15 18 3 0
R 20 13 19 0
";

fn unit_prop_trace() -> Vec<String> {
    // Clauses (A=1,B=2,C=3) in the order (¬A∨C), (¬B∨C), (A∨B), (¬C):
    // scanning in this order yields units ¬C, then ¬A, then ¬B, then the
    // empty clause (A∨B) (unit-propagation order is not unique).
    let clauses: Vec<Vec<i32>> = vec![vec![-1, 3], vec![-2, 3], vec![1, 2], vec![-3]];
    let names = ["A", "B", "C"];
    let mut assign: BTreeMap<i32, bool> = BTreeMap::new();
    let mut trace = Vec::new();
    loop {
        let mut progressed = false;
        for cl in &clauses {
            let mut sat = false;
            let mut unassigned: Vec<i32> = Vec::new();
            for &lit in cl {
                let v = lit.abs();
                match assign.get(&v) {
                    Some(&val) => {
                        if val == (lit > 0) {
                            sat = true;
                            break;
                        }
                    }
                    None => unassigned.push(lit),
                }
            }
            if sat {
                continue;
            }
            if unassigned.is_empty() {
                trace.push("CONFLICT: empty clause (A∨B) under A=false,B=false".to_string());
                return trace;
            }
            if unassigned.len() == 1 {
                let lit = unassigned[0];
                let v = lit.abs();
                assign.insert(v, lit > 0);
                trace.push(format!(
                    "unit {} -> {}={}",
                    if lit > 0 { names[(v - 1) as usize].to_string() } else { format!("¬{}", names[(v - 1) as usize]) },
                    names[(v - 1) as usize],
                    lit > 0
                ));
                progressed = true;
                break;
            }
        }
        if !progressed {
            trace.push("no unit clause and no conflict (stuck)".to_string());
            return trace;
        }
    }
}

fn task6(outdir: &std::path::Path) {
    println!("=== Task 6: resolution ===");
    std::fs::write(outdir.join("resolution_task6.txt"), TASK6_PROOF).unwrap();
    let steps = resolution::parse_proof(TASK6_PROOF).unwrap();
    assert!(resolution::is_valid_refutation(&steps));
    for (s, v) in steps.iter().zip(resolution::check_proof(&steps)) {
        println!("  step {} ok={} {}", s.id, v.ok, v.message);
    }

    // 6.2: all-2-literal unsat CNF
    let proof2 = "\
C 1 1 2 0
C 2 -1 2 0
C 3 1 -2 0
C 4 -1 -2 0
R 5 1 2 2 0
R 6 3 4 -2 0
R 7 5 6 0
";
    let steps2 = resolution::parse_proof(proof2).unwrap();
    assert!(resolution::is_valid_refutation(&steps2));
    println!("  6.2 CNF (A∨B)(¬A∨B)(A∨¬B)(¬A∨¬B): refutation in 3 resolutions; no unit clause at start -> UP stuck");

    // 6.3 pigeonhole
    std::fs::write(outdir.join("resolution_pigeonhole.txt"), PIGEON_PROOF).unwrap();
    let steps3 = resolution::parse_proof(PIGEON_PROOF).unwrap();
    assert!(resolution::is_valid_refutation(&steps3));
    println!("  6.3 pigeonhole 3 into 2: 9 clauses, refutation in {} steps (see file)", steps3.len());

    // 6.5 unit propagation trace
    let trace = unit_prop_trace();
    for t in &trace {
        println!("  UP: {}", t);
    }
    assert!(trace.iter().any(|t| t.contains("CONFLICT")));
    println!("  task 6 OK (checker binary: resolution_checker, bad example: code/examples/resolution_bad.txt)\n");
}

// ---------------------------------------------------------------- task 7
fn task7(outdir: &std::path::Path) {
    println!("=== Task 7: bit-vector miter / Tseitin ===");
    let (nvars, cls, miter_out, inputs) = tseitin::build_miter(4, false);
    println!("  n=4 miter: {} variables, {} clauses (incl. unit miter=1)", nvars, cls.len());
    assert_eq!((nvars, cls.len()), (11, 18));
    std::fs::write(outdir.join("miter_task7.dimacs"), sat::to_dimacs(&cls, nvars)).unwrap();
    let model = sat::solve(&cls, nvars).expect("SAT");
    let x = tseitin::extract_x(&model, &inputs);
    println!("  model: x = {} (x3x2x1x0 = {:04b}), shifted = {:04b}", x, x, tseitin::shifted(x, 4));
    assert_eq!(x >> 3 & 1, 1);
    assert_ne!(tseitin::shifted(x, 4), x & 0xF);
    // gate outputs in the model agree with the gates
    for i in 0..4 {
        let dvar = (4 + i + 1) as usize;
        let lhs = if i < 3 { (x >> i) & 1 == 1 } else { false };
        let expect = lhs ^ ((x >> i) & 1 == 1);
        assert_eq!(model[dvar], expect, "xor gate {}", i);
    }
    assert!(model[miter_out as usize]);
    let (nv2, cls2, _, _) = tseitin::build_miter(4, true);
    std::fs::write(outdir.join("miter_task7_fixed.dimacs"), sat::to_dimacs(&cls2, nv2)).unwrap();
    assert!(sat::solve(&cls2, nv2).is_none());
    println!("  fixed miter (x & 0111): UNSAT");
    let (nv16, cls16, _, _) = tseitin::build_miter(16, false);
    println!("  n=16: {} vars, {} clauses vs {} truth-table rows", nv16, cls16.len(), 1usize << 16);
    assert_eq!((nv16, cls16.len()), (47, 78));
    println!("  task 7 OK\n");
}

// ---------------------------------------------------------------- task 8
fn task8() {
    println!("=== Task 8: Hamming SECDED ===");
    let h = codes::hamming74_parity_matrix();
    for row in &h {
        println!("  H row {:?}", row);
    }
    let syn = codes::hamming74_syndrome("0110111");
    println!("  word 0110111: syndrome {} (binary {:03b}) -> flip position {}", syn, syn, syn);
    assert_eq!(syn, 5);
    let all = codes::hamming74_all();
    println!("  (7,4) weight distribution {:?}", codes::weight_distribution(&all));
    assert!(all.iter().any(|w| w == "1110000"), "weight-3 codeword");
    assert!(all.iter().any(|w| w == "1010101"), "weight-4 codeword");
    assert_eq!(codes::min_distance(&all), 3);

    let cw = codes::secded_encode(codes::SECDED_DATA);
    println!("  transmitted 72-bit codeword:\n    {}", group8(&cw));
    assert_eq!(codes::secded_syndrome(&cw), (0, false));
    let r1 = util::parse_bits("11100011 10100100 01000001 01010000 00010010 10001011 00001010 01001000 11100101");
    let r2 = util::parse_bits("11100011 10100100 01000001 01010100 00010010 10001011 00001010 01001000 11100101");
    for (name, r) in [("first", &r1), ("second", &r2)] {
        let (s, odd) = codes::secded_syndrome(r);
        println!(
            "  {} received: syndrome {}, overall parity odd={}, verdict {:?}, distance to transmitted {}",
            name, s, odd, codes::secded_classify(r), util::hamming_distance(&cw, r)
        );
    }
    assert_eq!(codes::secded_classify(&r1), codes::SecdedVerdict::SingleError(20));
    assert_eq!(codes::secded_classify(&r2), codes::SecdedVerdict::DoubleError);
    let fixed = codes::flip(&r1, 20);
    assert_eq!(fixed, cw);
    let val = codes::secded_extract(&fixed);
    let phrase: String = val.to_be_bytes().iter().map(|&b| b as char).collect();
    println!("  restored first word -> 0x{:016X} = '{:?}'", val, phrase);
    assert_eq!(phrase, "NICE TRY");
    // 8.5: miscorrection without overall parity
    let mis = codes::flip(&r2, 10);
    println!(
        "  second word, syndrome-only decoder flips position 10: distance to transmitted = {}, extracted = 0x{:016X}",
        util::hamming_distance(&cw, &mis), codes::secded_extract(&mis)
    );
    assert_eq!(util::hamming_distance(&cw, &mis), 3);
    println!("  task 8 OK\n");
}

// ---------------------------------------------------------------- task 9
fn task9() {
    println!("=== Task 9: Reed-Muller RM(1,3) ===");
    let cw = codes::rm_encode(&[1, 0, 1, 1]);
    println!("  message 1011 -> codeword {}", cw);
    assert_eq!(cw, "10011001");
    let all_map = codes::rm_all();
    let dist = |recv: &str| -> Vec<(usize, String, String)> {
        let mut v: Vec<(usize, String, String)> = all_map
            .iter()
            .map(|(m, c)| (util::hamming_distance(c, recv), m.clone(), c.clone()))
            .collect();
        v.sort();
        v
    };
    let d1 = dist("10111001");
    println!("  10111001 nearest: {:?} (next distance {})", d1[0], d1[1].0);
    assert_eq!(d1[0].0, 1);
    assert_eq!(d1[0].1, "1011");
    assert!(d1[1].0 > 1);
    let d2 = dist("10110001");
    let nearest2: Vec<_> = d2.iter().filter(|x| x.0 == d2[0].0).collect();
    println!("  10110001: minimal distance {}, {} nearest codewords:", d2[0].0, nearest2.len());
    for (d, m, c) in &nearest2 {
        println!("    dist {} message {} codeword {}", d, m, c);
    }
    assert_eq!(d2[0].0, 2);
    assert_eq!(nearest2.len(), 4);
    let rm_all: Vec<String> = all_map.values().cloned().collect();
    let ham_all = codes::hamming74_all();
    println!("  RM(1,3) weights {:?}, min distance {}", codes::weight_distribution(&rm_all), codes::min_distance(&rm_all));
    println!("  Hamming(7,4) weights {:?}, min distance {}", codes::weight_distribution(&ham_all), codes::min_distance(&ham_all));
    println!("  task 9 OK\n");
}

// ---------------------------------------------------------------- task 10
fn task10() {
    println!("=== Task 10: LUTs ===");
    let and_t = lut::lut4_and();
    let xor_t = lut::lut4_xor();
    let a_str: String = and_t.iter().map(|&b| if b { '1' } else { '0' }).collect();
    let x_str: String = xor_t.iter().map(|&b| if b { '1' } else { '0' }).collect();
    println!("  LUT4 AND4 = {}", a_str);
    println!("  LUT4 XOR4 = {}", x_str);
    assert!(xor_t[13] && !and_t[13]);
    for a in [false, true] {
        for b in [false, true] {
            for c in [false, true] {
                let (s, co) = lut::full_adder_lut(a, b, c);
                let total = a as u8 + b as u8 + c as u8;
                assert_eq!(s, total % 2 == 1);
                assert_eq!(co, total >= 2);
            }
        }
    }
    let (sum, cout, nluts, depth) = lut::adder4(0b1011, 0b0110, false);
    let val: u8 = sum.iter().enumerate().fold(0, |acc, (i, &b)| acc | ((b as u8) << i));
    println!("  1011 + 0110 + 0 = carry {} sum {:04b} ({} LUT4, depth {})", cout as u8, val, nluts, depth);
    assert_eq!((val, cout, nluts, depth), (0b0001, true, 8, 4));
    for a in 0..16u8 {
        for b in 0..16u8 {
            assert_eq!(lut::comparator4(a, b), (a == b, a < b));
        }
    }
    println!("  comparator: 6 LUT4, depth 2 (verified on all 256 pairs)");
    // associativity of the merge operator on all 64 input tuples
    for gh in [false, true] {
        for ph in [false, true] {
            for gm in [false, true] {
                for pm in [false, true] {
                    for gl in [false, true] {
                        for pl in [false, true] {
                            let l = {
                                let (g, p) = lut::carry_merge(gh, ph, gm, pm);
                                lut::carry_merge(g, p, gl, pl)
                            };
                            let r = {
                                let (g, p) = lut::carry_merge(gm, pm, gl, pl);
                                lut::carry_merge(gh, ph, g, p)
                            };
                            assert_eq!(l, r);
                        }
                    }
                }
            }
        }
    }
    let carries = lut::carry_tree(0b1011, 0b0110, false);
    println!("  carry tree carries c1..c4 = {:?}", carries);
    assert_eq!(carries, lut::ripple_carries(0b1011, 0b0110, false));
    println!("  task 10 OK\n");
}

// ---------------------------------------------------------------- bonuses
fn bonus_a() {
    println!("=== Bonus A: PRESENT S-box ===");
    let inv = bonus_a::inverse_table();
    println!("  inverse table (output 0..F -> input): {:?}", inv.iter().map(|v| format!("{:X}", v)).collect::<Vec<_>>());
    for i in 0..4 {
        let mons = bonus_a::coordinate_anf(&bonus_a::SBOX, i);
        let text: Vec<String> = mons.iter().map(|&m| bonus_a::monomial_name(m)).collect();
        println!(
            "  S{}: degree {}, {} monomials: {}",
            i,
            util::anf_degree(&bonus_a::coordinate_values(&bonus_a::SBOX, i)),
            mons.len(),
            text.join(" ⊕ ")
        );
    }
    let d = bonus_a::ddt(&bonus_a::SBOX);
    let mx = bonus_a::differential_uniformity(&bonus_a::SBOX);
    let n_max: usize = d[1..].iter().flat_map(|r| r.iter()).filter(|&&v| v == mx).count();
    println!("  DDT max (a!=0) = {}, attained at {} entries; e.g. a=1,b=9: x in {:?}", mx, n_max, (0..16).filter(|&x| bonus_a::SBOX[x] ^ bonus_a::SBOX[x ^ 1] == 9).collect::<Vec<_>>());
    for i in 0..4 {
        println!("  S{} nonlinearity = {}", i, bonus_a::nonlinearity(&bonus_a::SBOX, i));
    }
    let near = bonus_a::nearest_affine(&bonus_a::SBOX, 0);
    let render = |&(m, c): &(usize, bool)| {
        let mut parts: Vec<String> = (0..4).filter(|&j| m >> j & 1 == 1).map(|j| format!("x{}", j)).collect();
        if c {
            parts.push("1".into());
        }
        if parts.is_empty() { "0".into() } else { parts.join("⊕") }
    };
    println!("  S0 nearest affine functions (distance {}): {}", bonus_a::nonlinearity(&bonus_a::SBOX, 0), near.iter().map(render).collect::<Vec<_>>().join(", "));
    // LUT realisation: coordinate i in LUT i
    for x in 0..16usize {
        for i in 0..4 {
            assert_eq!((bonus_a::SBOX[x] >> i) & 1 == 1, util::eval_anf(&bonus_a::coordinate_anf(&bonus_a::SBOX, i), x));
        }
    }
    let sp = bonus_a::affine_sbox();
    println!(
        "  S'(x)=x⊕1: DDT max {}, nonlinearities {:?}",
        bonus_a::differential_uniformity(&sp),
        (0..4).map(|i| bonus_a::nonlinearity(&sp, i)).collect::<Vec<_>>()
    );
    println!("  bonus A OK\n");
}

fn bonus_b_run() {
    println!("=== Bonus B: book resolver ===");
    let goals = [(Drawing::Smelter, 10)];
    let bs = bonus_b::bullets();
    let cls = bonus_b::build_cnf(&(0..5).collect::<Vec<_>>(), &goals, &[]);
    let n3 = cls.iter().filter(|c| c.len() >= 3).count();
    println!("  smelter CNF: {} vars, {} clauses, {} clauses of size >=3 (not 2-CNF)", bonus_b::var_count(), cls.len(), n3);
    let _ = bs;
    let (n, models) = bonus_b::minimal_assemblies(&goals, &[]);
    println!("  minimal assemblies for smelter 1.0: {} drawings, {} assemblies", n, models.len());
    for m in &models {
        println!("    {}", bonus_b::render_model(*m));
    }
    assert_eq!(models.len(), 2);
    let goals2 = [(Drawing::Smelter, 10), (Drawing::Station, 10)];
    let (_, models2) = bonus_b::minimal_assemblies(&goals2, &[]);
    assert!(models2.is_empty());
    let cores = bonus_b::minimal_unsat_bullet_subsets(&goals2);
    let names = bonus_b::bullet_names();
    for core in &cores {
        println!("  minimal conflict (bullets): {{{}}}", core.iter().map(|&i| names[i]).collect::<Vec<_>>().join("; "));
    }
    assert_eq!(cores, vec![BTreeSet::from([2, 3, 4])]);
    let (n3d, models3) = bonus_b::minimal_assemblies(&goals, &[bonus_b::var(Drawing::Inserter, 10)]);
    println!("  with inserter 1.0 forbidden: {} drawings, {}", n3d, models3.iter().map(|&m| bonus_b::render_model(m)).collect::<Vec<_>>().join(" | "));
    assert_eq!(models3.len(), 1);
    println!("  bonus B OK\n");
}

fn bonus_c_run() {
    println!("=== Bonus C: RISC-V decoder ===");
    for cmd in bonus_c::commands() {
        let s = cmd.signals;
        println!(
            "  {:4} {} opcode={:07b} funct3={:?} funct7={:?} -> RW{} MR{} MW{} AS{} Br{}",
            cmd.name,
            cmd.format,
            cmd.opcode,
            cmd.funct3.map(|v| format!("{:03b}", v)),
            cmd.funct7.map(|v| format!("{:07b}", v)),
            s.0 as u8, s.1 as u8, s.2 as u8, s.3 as u8, s.4 as u8
        );
        assert_eq!(bonus_c::decode_opcode(cmd.opcode), cmd.signals);
        assert_eq!(bonus_c::decode_gates(cmd.opcode), cmd.signals);
    }
    println!("  distinct signal tuples: {} (ADD/SUB/AND/OR coincide)", bonus_c::distinct_signal_sets().len());
    assert_eq!(bonus_c::distinct_signal_sets().len(), 5);
    let f = bonus_c::decode_word(0x0083_2283);
    println!(
        "  0x00832283: opcode {:07b} rd={} funct3 {:03b} rs1={} imm={} -> LW x{}, {}(x{}) signals {:?}",
        f.opcode, f.rd, f.funct3, f.rs1, f.imm_i, f.rd, f.imm_i, f.rs1, bonus_c::decode_opcode(f.opcode)
    );
    assert_eq!((f.rd, f.rs1, f.imm_i), (5, 6, 8));
    let _ = BTreeMap::<i32, i32>::new();
    println!("  bonus C OK\n");
}

fn main() {
    let outdir: PathBuf = std::env::args()
        .nth(1)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("output"));
    std::fs::create_dir_all(&outdir).unwrap();

    task1();
    task2();
    task3();
    task4();
    task5(&outdir);
    task6(&outdir);
    task7(&outdir);
    task8();
    task9();
    task10();
    bonus_a();
    bonus_b_run();
    bonus_c_run();
    println!("ALL CHECKS PASSED");
}
