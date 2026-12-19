//! Bonus C: RISC-V decoder for the eight commands of the statement.
//!
//! Control-signal order everywhere: `(RegWrite, MemRead, MemWrite,
//! ALUSrc, Branch)`.

use std::collections::BTreeSet;

#[derive(Debug, Clone)]
pub struct Command {
    pub name: &'static str,
    pub format: &'static str,
    pub opcode: u32,
    pub funct3: Option<u32>,
    pub funct7: Option<u32>,
    /// (RegWrite, MemRead, MemWrite, ALUSrc, Branch)
    pub signals: (bool, bool, bool, bool, bool),
}

pub fn commands() -> Vec<Command> {
    vec![
        Command { name: "ADD", format: "R", opcode: 0b0110011, funct3: Some(0b000), funct7: Some(0b0000000),
                  signals: (true, false, false, false, false) },
        Command { name: "SUB", format: "R", opcode: 0b0110011, funct3: Some(0b000), funct7: Some(0b0100000),
                  signals: (true, false, false, false, false) },
        Command { name: "AND", format: "R", opcode: 0b0110011, funct3: Some(0b111), funct7: Some(0b0000000),
                  signals: (true, false, false, false, false) },
        Command { name: "OR", format: "R", opcode: 0b0110011, funct3: Some(0b110), funct7: Some(0b0000000),
                  signals: (true, false, false, false, false) },
        Command { name: "ADDI", format: "I", opcode: 0b0010011, funct3: Some(0b000), funct7: None,
                  signals: (true, false, false, true, false) },
        Command { name: "LW", format: "I", opcode: 0b0000011, funct3: Some(0b010), funct7: None,
                  signals: (true, true, false, true, false) },
        Command { name: "SW", format: "S", opcode: 0b0100011, funct3: Some(0b010), funct7: None,
                  signals: (false, false, true, true, false) },
        Command { name: "BEQ", format: "B", opcode: 0b1100011, funct3: Some(0b000), funct7: None,
                  signals: (false, false, false, false, true) },
    ]
}

/// The decoder uses only opcode bits 6,5,4 (call them a,b,c): in the
/// table all commands have bits 3,2,1,0 = 0011.  Each control signal is a
/// function of (a,b,c) only, hence one LUT4 per signal (5 LUT4, depth 1).
/// Formulas (a = op6, b = op5, c = op4):
/// RegWrite = ¬b ∨ c;  MemRead = ¬a∧¬b∧¬c;  MemWrite = ¬a∧b∧¬c;
/// ALUSrc = ¬a ∧ (¬b ∨ ¬c);   Branch = a∧b∧¬c.
pub fn decode_opcode(opcode: u32) -> (bool, bool, bool, bool, bool) {
    let a = (opcode >> 6) & 1 == 1;
    let b = (opcode >> 5) & 1 == 1;
    let c = (opcode >> 4) & 1 == 1;
    let reg_write = !b || c;
    let mem_read = !a && !b && !c;
    let mem_write = !a && b && !c;
    let alu_src = !a && (!b || !c);
    let branch = a && b && !c;
    (reg_write, mem_read, mem_write, alu_src, branch)
}

/// Gate-level equivalent with 2-input gates and shared subexpressions:
/// NOT a,b,c (3) + RegWrite OR (1) + ALUSrc OR+AND (2) + three AND3 terms
/// (2 ANDs each = 6) = 12 gates, depth 3.
pub fn decode_gates(opcode: u32) -> (bool, bool, bool, bool, bool) {
    let a = (opcode >> 6) & 1 == 1;
    let b = (opcode >> 5) & 1 == 1;
    let c = (opcode >> 4) & 1 == 1;
    let na = !a;
    let nb = !b;
    let nc = !c;
    let reg_write = nb || c;
    let alu_src = na && (nb || nc);
    let mem_read = (na && nb) && nc;
    let mem_write = (na && b) && nc;
    let branch = (a && b) && nc;
    (reg_write, mem_read, mem_write, alu_src, branch)
}

/// Number of distinct control-signal tuples among the eight commands.
pub fn distinct_signal_sets() -> BTreeSet<(bool, bool, bool, bool, bool)> {
    commands().iter().map(|c| c.signals).collect()
}

/// Decoded fields of a 32-bit instruction word.
#[derive(Debug, PartialEq, Eq)]
pub struct Fields {
    pub opcode: u32,
    pub rd: u32,
    pub funct3: u32,
    pub rs1: u32,
    pub rs2: u32,
    pub funct7: u32,
    pub imm_i: u32,
}

pub fn decode_word(w: u32) -> Fields {
    Fields {
        opcode: w & 0x7f,
        rd: (w >> 7) & 31,
        funct3: (w >> 12) & 7,
        rs1: (w >> 15) & 31,
        rs2: (w >> 20) & 31,
        funct7: (w >> 25) & 0x7f,
        imm_i: (w >> 20) & 0xfff,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decoder_matches_table() {
        for cmd in commands() {
            assert_eq!(decode_opcode(cmd.opcode), cmd.signals, "{}", cmd.name);
            assert_eq!(decode_gates(cmd.opcode), cmd.signals, "{}", cmd.name);
        }
        assert_eq!(distinct_signal_sets().len(), 5);
    }

    #[test]
    fn word_decode() {
        let f = decode_word(0x0083_2283);
        assert_eq!(f.opcode, 0b0000011);
        assert_eq!(f.rd, 5);
        assert_eq!(f.funct3, 0b010);
        assert_eq!(f.rs1, 6);
        assert_eq!(f.imm_i, 8);
        assert_eq!(decode_opcode(f.opcode), (true, true, false, true, false));
    }
}
