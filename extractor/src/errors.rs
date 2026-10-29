//! Unsupported features: one stable code per feature.
//!
//! The extractor reports *every* unsupported feature it meets in a crate (not
//! only the first), each with its code, its name, a message and the item it
//! occurs in. Codes are never reused nor renumbered.

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Code {
    /// A trait bound other than `Copy`, `Destruct` or a marker trait.
    TraitBound,
    /// A call to a trait method resolved through a trait bound.
    TraitMethodCall,
    DynTrait,
    RawPointer,
    /// MIR's `unreachable`: undefined behavior if reached.
    Unreachable,
    /// The `core::fmt` machinery (`println!`, `format!`, `assert_eq!`, …).
    Fmt,
    Closure,
    ArraySlice,
    Str,
    Char,
    Float,
    Never,
    ConstGeneric,
    /// An unsupported global: a `static mut`, a generic global, a reference to
    /// a global.
    Global,
    Union,
    InlineAsm,
    /// An unsupported function pointer: unsafe or variadic, a constant, a
    /// cast from a closure, a higher-ranked outlives constraint.
    FnPointer,
    /// An erased lifetime, which the extractor cannot name.
    ErasedLifetime,
    /// `'static` in a type declaration.
    StaticInType,
    /// An operation, rvalue or statement without counterpart in BC.
    Operation,
    /// An associated type.
    AssocType,
    /// A name the extractor reserves.
    ReservedName,
    /// An item Charon failed to translate.
    CharonError,
    /// An integer literal out of range: a `usize`/`isize` literal outside the
    /// 32-bit range (the width is the platform's), a `u128` literal above
    /// `i128::MAX`.
    IntLiteral,
    /// A call to, or a pointer to, an `unsafe` function without extracted
    /// body (an external `unsafe fn`, an unsafe intrinsic, a foreign item): its
    /// signature does not state the conditions under which it is sound.
    UnsafeFn,
    /// An outlives bound on a type, `T: 'a` (also `Self: 'a`), of a function
    /// without extracted body (BC has no such bounds: erased, they would be
    /// unchecked assumptions of trusted code).
    TypeOutlives,
}

impl Code {
    pub fn id(self) -> &'static str {
        match self {
            Code::TraitBound => "BCX-001",
            Code::TraitMethodCall => "BCX-002",
            Code::DynTrait => "BCX-003",
            Code::RawPointer => "BCX-004",
            Code::Unreachable => "BCX-005",
            Code::Fmt => "BCX-006",
            Code::Closure => "BCX-007",
            Code::ArraySlice => "BCX-008",
            Code::Str => "BCX-009",
            Code::Char => "BCX-010",
            Code::Float => "BCX-011",
            Code::Never => "BCX-012",
            Code::ConstGeneric => "BCX-013",
            Code::Global => "BCX-014",
            Code::Union => "BCX-015",
            Code::InlineAsm => "BCX-016",
            Code::FnPointer => "BCX-017",
            Code::ErasedLifetime => "BCX-018",
            Code::StaticInType => "BCX-019",
            Code::Operation => "BCX-020",
            Code::AssocType => "BCX-021",
            Code::ReservedName => "BCX-022",
            Code::CharonError => "BCX-023",
            Code::IntLiteral => "BCX-024",
            Code::UnsafeFn => "BCX-025",
            Code::TypeOutlives => "BCX-026",
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Code::TraitBound => "trait-bound",
            Code::TraitMethodCall => "trait-method-call",
            Code::DynTrait => "dyn-trait",
            Code::RawPointer => "raw-pointer",
            Code::Unreachable => "unreachable",
            Code::Fmt => "fmt",
            Code::Closure => "closure",
            Code::ArraySlice => "array-slice",
            Code::Str => "str",
            Code::Char => "char",
            Code::Float => "float",
            Code::Never => "never-type",
            Code::ConstGeneric => "const-generic",
            Code::Global => "global",
            Code::Union => "union",
            Code::InlineAsm => "inline-asm",
            Code::FnPointer => "fn-pointer",
            Code::ErasedLifetime => "erased-lifetime",
            Code::StaticInType => "static-in-type",
            Code::Operation => "operation",
            Code::AssocType => "assoc-type",
            Code::ReservedName => "reserved-name",
            Code::CharonError => "charon-error",
            Code::IntLiteral => "int-literal",
            Code::UnsafeFn => "unsafe-fn",
            Code::TypeOutlives => "type-outlives",
        }
    }
}

/// An occurrence of an unsupported feature.
#[derive(Clone, Debug)]
pub struct Unsupported {
    pub code: Code,
    /// The Rust item (path) it occurs in.
    pub item: String,
    pub message: String,
}

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "error[{} {}]: {} (in `{}`)",
            self.code.id(),
            self.code.name(),
            self.message,
            self.item
        )
    }
}
