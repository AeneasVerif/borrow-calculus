//! `subtype-trans` — an executable model of the `Subtype.trans` construction.
//! Originally a faithful Rust port of the retired `reports/genchain_model_v2.py`.
//!
//! The Python model is the specification.  Every module here cites the Python
//! lines it ports, and every place where the two could differ is documented in
//! `reports/report-rust-model-agent.md`.

pub mod coverage;
pub mod ctx;
pub mod ce5;
pub mod demos;
pub mod deriv;
pub mod driver;
pub mod drivers;
pub mod elem;
pub mod err;
pub mod gen;
/// Facts read out of the Lean development by `lake exe subtype-trans`.  Generated;
/// do not edit.  `tests/lean_facts.rs` checks the hand-written model against it.
pub mod lean_facts;
/// Chain-level MARKERS (`Gen.IsInvGated`, `GenChain.HoldsInvGated`) and the
/// containment evaluator. ⛔ The model computes a FIRING DOMAIN; a containment
/// needs the marker too. See the module docs.
pub mod markers;
pub mod measure;
pub mod probes;
pub mod reach;
pub mod rng;
pub mod shapes;
pub mod step;
pub mod tailcand;
pub mod validate;
pub mod value;

/// Run `f` on a thread with a large stack.  `run` recurses to depth 40 and each
/// level allocates chains, `grow_to` recurses on value structure, and the
/// default 8 MiB is not always enough at the budgets §4 needs.
pub fn with_big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 * 1024 * 1024)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("join")
}
