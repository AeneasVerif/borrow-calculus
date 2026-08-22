//! ce5 — a faithful Rust port of the Borrow-Calculus transitivity-truth prover
//! suite (`reports/ce5_prover.py` et al.), **phase 1 only**: the prover, the
//! lifetime reasoning, the two-mode `Compat`, `ce5_validate` (the five-theorem
//! gate) and `ce5_sanity` (33 oracle cases).  No search batteries yet.
//!
//! The Python is the specification; every module cites the file/lines it ports.
//! Faithfulness is the whole value, so the harness output is diffed against the
//! Python byte-for-byte by `crosscheck.sh`.

pub mod bat_growth;
pub mod bat_lifetimes;
pub mod bat_sandwich;
pub mod bat_scen2;
pub mod bat_two_decls;
pub mod bat_nonuniform;
pub mod bat_forgetattack;
pub mod bat_random;
pub mod bat_search;
pub mod compat;
pub mod core;
pub mod decl;
pub mod deep;
pub mod declwf;
pub mod fmt;
pub mod fxhash;
pub mod gen;
pub mod harness;
pub mod lft;
pub mod prover;

pub use harness::{sanity, validate};
