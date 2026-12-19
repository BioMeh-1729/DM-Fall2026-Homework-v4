//! Reduced ordered BDDs (ROBDD) with a fixed variable order.
//!
//! Node 0 is the constant-0 terminal, node 1 the constant-1 terminal.
//! Internal nodes are stored in insertion order; the unique table keyed by
//! `(level, low, high)` implements reduction (no node with `low == high`,
//! no two equal nodes), so diagrams built from two equivalent functions
//! under the same order get identical root ids in one shared manager.

use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone)]
pub struct Robdd {
    /// `order[level]` = original variable index tested at that level.
    pub order: Vec<usize>,
    /// Display name per original variable index.
    pub names: Vec<String>,
    pub nvars: usize,
    /// nodes[id] = (level, low, high); terminals 0/1 have level usize::MAX.
    pub nodes: Vec<(usize, usize, usize)>,
    uniq: HashMap<(usize, usize, usize), usize>,
}

impl Robdd {
    pub fn new(nvars: usize, order: Vec<usize>) -> Self {
        let names = (0..nvars).map(|i| format!("x{}", i + 1)).collect();
        Self::with_names(nvars, order, names)
    }

    pub fn with_names(nvars: usize, order: Vec<usize>, names: Vec<String>) -> Self {
        assert_eq!(order.len(), nvars);
        assert_eq!(names.len(), nvars);
        Robdd {
            order,
            names,
            nvars,
            nodes: vec![(usize::MAX, 0, 0), (usize::MAX, 1, 1)],
            uniq: HashMap::new(),
        }
    }

    fn mk(&mut self, level: usize, low: usize, high: usize) -> usize {
        if low == high {
            return low;
        }
        let key = (level, low, high);
        if let Some(&id) = self.uniq.get(&key) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(key);
        self.uniq.insert(key, id);
        id
    }

    /// Build the ROBDD of `f`, where `f` receives the assignment indexed by
    /// original variable numbers (0..nvars).
    pub fn build(&mut self, f: &dyn Fn(&[bool]) -> bool) -> usize {
        fn rec(
            mgr: &mut Robdd,
            f: &dyn Fn(&[bool]) -> bool,
            level: usize,
            assign: &mut [bool],
        ) -> usize {
            if level == mgr.nvars {
                return f(assign) as usize;
            }
            let var = mgr.order[level];
            assign[var] = false;
            let low = rec(mgr, f, level + 1, assign);
            assign[var] = true;
            let high = rec(mgr, f, level + 1, assign);
            mgr.mk(level, low, high)
        }
        let mut assign = vec![false; self.nvars];
        let n = self.nvars;
        let order_len = self.order.len();
        let _ = (n, order_len);
        rec(self, f, 0, &mut assign)
    }

    /// Ids of internal nodes reachable from `root`.
    pub fn reachable(&self, root: usize) -> HashSet<usize> {
        let mut seen = HashSet::new();
        let mut stack = vec![root];
        while let Some(u) = stack.pop() {
            if u < 2 || !seen.insert(u) {
                continue;
            }
            let (_, lo, hi) = self.nodes[u];
            stack.push(lo);
            stack.push(hi);
        }
        seen
    }

    /// Number of internal (non-terminal) nodes reachable from `root`.
    pub fn size(&self, root: usize) -> usize {
        self.reachable(root).len()
    }

    /// Number of satisfying assignments, computed by traversing the
    /// diagram: a skipped variable multiplies the count by 2, reaching
    /// terminal 1 at level `l` contributes `2^(n-l)` assignments.
    pub fn count_sat(&self, root: usize) -> u64 {
        fn rec(mgr: &Robdd, u: usize, level: usize) -> u64 {
            if u == 0 {
                return 0;
            }
            if u == 1 {
                return 1u64 << (mgr.nvars - level);
            }
            let (lvl, lo, hi) = mgr.nodes[u];
            let skipped = lvl - level;
            (1u64 << skipped) * (rec(mgr, lo, lvl + 1) + rec(mgr, hi, lvl + 1))
        }
        rec(self, root, 0)
    }

    /// Variable label of a node id (for printing), e.g. `x2`.
    pub fn label(&self, id: usize) -> String {
        if id == 0 {
            "0".to_string()
        } else if id == 1 {
            "1".to_string()
        } else {
            self.names[self.order[self.nodes[id].0]].clone()
        }
    }

    /// Reachable internal nodes grouped by level: `(level, var, [(id,lo,hi)])`.
    pub fn levels(&self, root: usize) -> BTreeMap<usize, Vec<(usize, usize, usize)>> {
        let mut by: BTreeMap<usize, Vec<(usize, usize, usize)>> = BTreeMap::new();
        for id in self.reachable(root) {
            let (lvl, lo, hi) = self.nodes[id];
            by.entry(lvl).or_default().push((id, lo, hi));
        }
        by
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn majority(v: &[bool]) -> bool {
        v.iter().filter(|&&b| b).count() >= 2
    }

    #[test]
    fn majority_size() {
        let mut m = Robdd::new(3, vec![0, 1, 2]);
        let r = m.build(&majority);
        assert_eq!(m.size(r), 4);
        assert_eq!(m.count_sat(r), 4);
    }

    #[test]
    fn fn_sizes() {
        for (n, inter, seg) in [(1usize, 2usize, 2usize), (2, 4, 6), (3, 6, 14), (4, 8, 30)] {
            let f = |v: &[bool]| (0..n).any(|i| v[2 * i] && v[2 * i + 1]);
            let mut order_i = Vec::new();
            for i in 0..n {
                order_i.push(2 * i);
                order_i.push(2 * i + 1);
            }
            let mut order_s: Vec<usize> = (0..n).map(|i| 2 * i).collect();
            order_s.extend((0..n).map(|i| 2 * i + 1));
            let mut m = Robdd::new(2 * n, order_i);
            let root_i = m.build(&f);
            assert_eq!(m.size(root_i), inter);
            let mut m = Robdd::new(2 * n, order_s);
            let root_s = m.build(&f);
            assert_eq!(m.size(root_s), seg);
        }
    }
}
