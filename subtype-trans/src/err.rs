//! The error set.
//!
//! Python's drivers catch exactly
//! `(Unhandled, NotComposable, RecursionError, AssertionError, IndexError,
//!  KeyError, ValueError)` — `genchain_model_v2.py:2005`, `:2413`, `:2445`.
//! Anything else (an `AttributeError` from `_kid` returning the wrong node
//! type, say) would crash the Python driver, so it must never happen; `Bug`
//! records such a case here and the drivers print it loudly.

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Err {
    /// A state the model does not know how to take a step from.
    Unhandled(String),
    /// A state the generator built that no derivation could be.
    NotComposable(&'static str),
    Recursion,
    Assertion(&'static str),
    Index(&'static str),
    Key(&'static str),
    Value(&'static str),
    /// A case Python would have raised `AttributeError`/`TypeError` on, i.e.
    /// one its drivers do **not** catch.  A non-zero count is a port
    /// divergence, not a model result.
    Bug(String),
}

impl Err {
    pub fn kind(&self) -> &'static str {
        match self {
            Err::Unhandled(_) => "Unhandled",
            Err::NotComposable(_) => "NotComposable",
            Err::Recursion => "RecursionError",
            Err::Assertion(_) => "AssertionError",
            Err::Index(_) => "IndexError",
            Err::Key(_) => "KeyError",
            Err::Value(_) => "ValueError",
            Err::Bug(_) => "BUG",
        }
    }
}

pub type Res<T> = Result<T, Err>;

/// `seq[i]`, raising `IndexError` — which the drivers catch.
#[inline]
pub fn idx<'a, T>(v: &'a [T], i: usize, what: &'static str) -> Res<&'a T> {
    v.get(i).ok_or(Err::Index(what))
}
