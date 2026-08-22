//! ce5 lifetimes — `LftCtx`, the `LftLe`/`LftDead` least fixpoint, and the
//! lifetime relations.  Port of `ce5_prover.py` lines 191-297 (`Lifetime.lean`,
//! `Subtyping.lean:7/32`).
//!
//! `LftCtx` is `Rc`-shared with a cached hash so it can be a cheap key in the
//! prover's memo tables (the Python relies on `frozenset` hashing being cached).

use std::cell::RefCell;
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use super::core::{Lft, Sym};

thread_local! {
    /// The lifetime-name universe (`ce5_prover.UNIVERSE`), sorted, deduped.
    static UNIVERSE: RefCell<Vec<Sym>> = const { RefCell::new(Vec::new()) };
    /// `lru_cache` for `_lft_sat`, cleared by `set_universe`.
    static LFT_SAT: RefCell<HashMap<LftCtx, LftSat>> = RefCell::new(HashMap::new());
}

pub fn set_universe(names: &[Sym]) {
    let mut v: Vec<Sym> = names.to_vec();
    // Python `sorted(set(names))` sorts by the string name; do the same so
    // `opts()` and any `sorted(UNIVERSE)` consumer see the identical order.
    v.sort_by(|&x, &y| super::core::name(x).cmp(&super::core::name(y)));
    v.dedup();
    UNIVERSE.with(|u| *u.borrow_mut() = v);
    LFT_SAT.with(|c| c.borrow_mut().clear());
}

pub fn universe() -> Vec<Sym> {
    UNIVERSE.with(|u| u.borrow().clone())
}

/// `opts()` — `(None,) + UNIVERSE`.
pub fn opts() -> Vec<Lft> {
    let mut o = vec![None];
    o.extend(universe().into_iter().map(Some));
    o
}

pub struct LftData {
    h: u64,
    pub live: BTreeSet<Sym>,
    pub frozen: BTreeSet<Sym>,
    pub cons: BTreeSet<(Sym, Sym)>,
}

#[derive(Clone)]
pub struct LftCtx(Rc<LftData>);

impl LftCtx {
    pub fn new(live: BTreeSet<Sym>, frozen: BTreeSet<Sym>, cons: BTreeSet<(Sym, Sym)>) -> LftCtx {
        let mut hs = DefaultHasher::new();
        live.hash(&mut hs);
        frozen.hash(&mut hs);
        cons.hash(&mut hs);
        LftCtx(Rc::new(LftData {
            h: hs.finish(),
            live,
            frozen,
            cons,
        }))
    }
    pub fn live(&self) -> &BTreeSet<Sym> {
        &self.0.live
    }
    pub fn frozen(&self) -> &BTreeSet<Sym> {
        &self.0.frozen
    }
    pub fn cons(&self) -> &BTreeSet<(Sym, Sym)> {
        &self.0.cons
    }

    /// `LftCtx.kill`.
    pub fn kill(&self, a: Lft) -> LftCtx {
        match a {
            None => self.clone(),
            Some(a) => {
                let mut live = self.0.live.clone();
                let mut frozen = self.0.frozen.clone();
                live.remove(&a);
                frozen.remove(&a);
                LftCtx::new(live, frozen, self.0.cons.clone())
            }
        }
    }
}

impl Hash for LftCtx {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.h);
    }
}
impl PartialEq for LftCtx {
    fn eq(&self, o: &Self) -> bool {
        Rc::ptr_eq(&self.0, &o.0)
            || (self.0.h == o.0.h
                && self.0.live == o.0.live
                && self.0.frozen == o.0.frozen
                && self.0.cons == o.0.cons)
    }
}
impl Eq for LftCtx {}

#[derive(Clone)]
struct LftSat {
    le: Rc<HashSet<(Lft, Lft)>>,
    dead: Rc<HashSet<Lft>>,
}

/// `_lft_sat` — least fixpoint of the mutual inductive `LftLe` / `LftDead`.
fn lft_sat(g: &LftCtx) -> LftSat {
    if let Some(s) = LFT_SAT.with(|c| c.borrow().get(g).cloned()) {
        return s;
    }
    let uni: BTreeSet<Sym> = universe().into_iter().collect();
    let u = opts();

    let mut le: HashSet<(Lft, Lft)> = HashSet::new();
    for &x in &u {
        le.insert((x, x)); // Lft-Refl
    }
    for &(s, l) in g.cons() {
        // Lft-Assum
        if uni.contains(&s) && uni.contains(&l) {
            le.insert((Some(s), Some(l)));
        }
    }
    let mut dead: HashSet<Lft> = HashSet::new();
    dead.insert(None); // Lft-Empty-Dead
    for &a in &uni {
        if !g.live().contains(&a) {
            dead.insert(Some(a)); // Lft-Dead
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        // Lft-Trans
        let mut new: HashSet<(Lft, Lft)> = HashSet::new();
        for &(x, y) in &le {
            for &(y2, z) in &le {
                if y == y2 && !le.contains(&(x, z)) {
                    new.insert((x, z));
                }
            }
        }
        if !new.is_empty() {
            le.extend(new);
            changed = true;
        }
        // Lft-Dead-Le : dead x  ->  x <= y  for every y
        let mut new: HashSet<(Lft, Lft)> = HashSet::new();
        for &x in &dead {
            for &y in &u {
                if !le.contains(&(x, y)) {
                    new.insert((x, y));
                }
            }
        }
        if !new.is_empty() {
            le.extend(new);
            changed = true;
        }
        // Lft-Le-Dead : dead a, b <= a  ->  dead b
        let mut new: HashSet<Lft> = HashSet::new();
        for &(b, a) in &le {
            if dead.contains(&a) && !dead.contains(&b) {
                new.insert(b);
            }
        }
        if !new.is_empty() {
            dead.extend(new);
            changed = true;
        }
    }

    let sat = LftSat {
        le: Rc::new(le),
        dead: Rc::new(dead),
    };
    LFT_SAT.with(|c| c.borrow_mut().insert(g.clone(), sat.clone()));
    sat
}

pub fn lft_le(g: &LftCtx, a: Lft, b: Lft) -> bool {
    lft_sat(g).le.contains(&(a, b))
}
pub fn lft_ge(g: &LftCtx, a: Lft, b: Lft) -> bool {
    lft_le(g, b, a)
}
pub fn lft_dead(g: &LftCtx, a: Lft) -> bool {
    lft_sat(g).dead.contains(&a)
}
pub fn lft_eq(g: &LftCtx, a: Lft, b: Lft) -> bool {
    lft_le(g, a, b) && lft_le(g, b, a)
}
pub fn lft_live_opt(g: &LftCtx, a: Lft) -> bool {
    match a {
        None => true,
        Some(s) => g.live().contains(&s),
    }
}

use super::core::Var;

/// `LftComp`.
pub fn lft_comp(g: &LftCtx, variance: Var, a: Lft, b: Lft) -> bool {
    match variance {
        Var::Cov => lft_ge(g, a, b),
        Var::Contra => lft_le(g, a, b),
        Var::Inv => lft_eq(g, a, b),
    }
}
