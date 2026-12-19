//! Library for the Boolean-algebra homework (tasks 1-10 and bonuses A-C).
//!
//! Conventions used throughout the code:
//! * a truth table is `Vec<bool>` indexed by the integer whose bits are the
//!   inputs; variable `i` (0-based from the left in most 3-variable tasks)
//!   is documented at the call site;
//! * in ANF / Möbius transforms, bit `i` of an assignment index is the
//!   variable `x_i` whose index `i` is given by the bit position;
//! * CNF clauses are `Vec<i32>`, a positive literal `v` means `x_v`, a
//!   negative literal `-v` means `¬x_v`, variables are 1-based.

pub mod bonus_a;
pub mod bonus_b;
pub mod bonus_c;
pub mod codes;
pub mod lut;
pub mod mines;
pub mod qm;
pub mod resolution;
pub mod robdd;
pub mod sat;
pub mod tseitin;
pub mod util;
