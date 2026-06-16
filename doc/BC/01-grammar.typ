#import "../helpers.typ": *
#align(center, text(size: 24pt, weight: "bold")[The Borrow Calculus])
= Grammar

*Types:*
$
  tau ::=& &"               "& "types" \
    & #tbool | #tuint32 | #tint32 | ... && "literal types" \
    & a, b, ... && "type variables" \
    & (#ov($tau$)) && "tuple (or unit)" \
    & #tmutb($alpha$, $tau_"promise"$, $tau_"actual"$) && "mutable borrow" \
    & #tshrb($alpha$, $tau$) && "shared borrow" \
    & #tresb($alpha$, $tau$) && "reserved borrow" \
    & #tbox($tau$) && "box" \
    & #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] && "ADT" \
    & #tcons($#ov($tau$)$) && "ADT constructor" \
    & #tmutl($alpha$, $tau$) && "mutable loan" \
    & #tshrl($alpha$, $tau$) && "shared loan" \
    & #tbot && "bottom (invalid) value" \
$
where:
$
  alpha, beta "lifetimes" \
  #lerased "erased lifetime" \
  #lstatic "static lifetime"
$

#todo[add bottom and reserved (for reserved: we will have reserved borrows and reserved loans, that are guarded by a lifetime). Also: update the evaluation of operands (no reserved borrow/loan is allowed in the rhs). Also: not allowed to overwrite a reserved loan.]

#todo[assign mutable borrow to mutable borrow, and assign inside mutable borrow: lifetime constraints]

The first types are the obvious Rust types: literal types, variables, tuples, borrows, box and ADTs.
The types specific to our system:
- #tmutb($alpha$, $tau_"promised"$, $tau_"actual"$): mutable borrow. It differs from Rust's borrows in that it takes two types: $ tau_"actual"$ is the type of the value currently hold by the mutable borrow while $tau_"promised"$ is the type that must hold upon ending the borrow. The Rust type #stmutb($alpha$, $tau$) is syntactic sugar for #tmutb($alpha$, $tau$, $tau$): the currently held value has the same type as the promised value.
- #tmutl($alpha$, $tau$): mutable loan. The place is mutably loaned for lifetime $alpha$ and we get access to a value of type $tau$ upon ending the loan.
- #tshrl($alpha$, $tau$): shared loan for lifetime $alpha$. We retrieve full access to a value of type $tau$ upon ending the loan.
- #tbot: bottom, invalid value. For instance, a borrow that was ended or a value that was moved.
- #tcons($#ov($tau$)$): constructor application. We need this in addition to #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] to properly handle projections.

*Static lifetime*: we choose a lifetime identifier for #lstatic that we mark as #lfrozen(lstatic) in the lifetime context for the duration of program execution, meaning we can never end it (see below).

#todo[update the statements: we have a CFG, not an AST! In particular, we need to take the unwind paths into account. Or should we simply list all the cases that can go wrong (function call, panic, etc.) and borrow-check the equivalent of a function return when we reach them, to check that the context is well-formed?
For clarity when writing examples, the simplest will likely be to write snippets that use an AST, but containing unwind paths that refer to blocks (i.e., a CFG). As the unwind paths are quite simple, it should be quite easy to read.]

#todo[Shared borrows actually also need to have both a promised and a current value because of reborrows.

The reason is the following:
```rust
struct F<'a>(&'a u32);

fn get_inner<'a, 'b>(x : &'a F<'b>) -> &'b u32 {
    &x.0
}

fn test<'a>(mut x : F<'a>) {
    let inner = get_inner(&x);
    // x internally hides a loan (after we ended the outer borrow)
    let p = &mut x;
    assert!(*inner == 0);
}
```

We can not end a share borrow if it directly contains a loan (we must enforce lifetime constraints).
Otherwise we forget some loans. In other words, in the current version of Rust's type system, in
#tshrb($alpha$, $#tshrl($beta$, $tau$)$)), we need to end the loan $beta$ before ending the borrow $alpha$, because otherwise we might forget a reborrow.

If we want the type system to be general enough to support self-referential types, we will need a promised value for shared borrows (not only mutable borrows) so that we know which loans we need to end or not upon ending a borrow.
]

#todo[We need two versions of the type system. A general version where *both* mutable borrows and shared borrows have a promised/current value. We will need this to properly support extensions like self-referential types. A restricted version where we do not have promised/current values (because the promised value can be deduced from the current value - we simply remove loans for instance) and that corresponds to the current version of Rust's type system.]

#todo[general explanations about why we need borrows to have both a promised value and a current value]

*Statements:*
$
  s ::=& &"               "& "statement" \
    & emptyset && "empty statement (nil)" \
    & #eseq($s$, $s$) && "sequence (cons)" \
    & #eassign($p$, $r v$) && "assignment" \
    & #eite($o p$, $s$, $s$) && "conditional" \
    & #ematch($p$, $#ov($C arrow.r s$)$) && "data type case analysis" \
    & #eswitch($p$, $#ov($n arrow.r s$)$) && "integer switch" \
    & #edrop($p$) && "drop" \
    & #ereturn && "function exit" \
    & #epanic && "unrecoverable error" \
    & #eloop($s$) && "loop" \
    & #ebreak($i$) | #econtinue($i$) && "break, continue to an outer loop" \
    & p := f chevron.l #ov($rho$), #ov($tau$) chevron.r (#ov($o p$)) && "function call" \
$

Variables and places:
$
  x &&& "variable" \
  p ::=& (x, P) && "place (variable and projections)" \
$

*Place projections:*
$
  P ::=& &"               "& "place projection sequence" \
    & #pempty && "empty" \
    & * :: P && "deref" \
    & .f :: P && "field selection" \
$

Notations like $(*x).f$ are syntactic sugar for $(x, * :: .f :: #pempty)$.

*Rvalues:*
$
  r v ::=& &"               "& "assignable r-values" \
    & o p && "operand" \
    & #embrw($p$) | #ebrw($p$) && "mutable, immutable (shared) borrow" \
    & #tpbrw($p$) && "reserved (two-phase) borrow" \
    & !o p | o p + o p | o p - o p | ... && "operators" \
    & #enew($o p$) && "new" \
$

*Operands:*
$
  o p ::=& &"               "& "operand" \
    & #emove($p$) && "ownership transfer" \
    & #ecopy($p$) && "scalar copy" \
    & l i t && "literal" \
    & C(#ov($o p$)) && "ADT constructor" \
    & (#ov($o p$)) && "tuple (len > 0) or unit (len = 0)" \
$

*Literals:*
$
  l i t ::=& &"               "& "literal" \
    & #ktrue | #kfalse && "boolean" \
    & n_(sans("i32")) | n_(sans("u32")) | ... && "machine integer" \
$

*Top-level declarations:*
$
  cal(D) ::=& &"      "& "top-level declaration" \
    & #kw("fn") f chevron.l #ov($rho$), #ov($tau$) chevron.r
      (#ov($x$)_(#kw("arg")) : #ov($tau$))
      \{ #kw("let") (x_(#kw("ret")) : tau);
      #kw("let") (#ov($x$)_(#kw("local")) : #ov($tau$));
      s \}
    && "function declaration" \
    & #mcopy^? #kw("type") T chevron.l #ov($rho$), #ov($alpha$) chevron.r
      = C_1 (#ov($tau$)) | ... | C_n (#ov($tau$))
    && "(potentially copyable) type declaration" \
$

#todo[remove the copy annotation to type declarations (let's not reason about traits - they are an orthogonal problem)]

*Crate:*
$
  cal(C) ::=& &"               "& "crate" \
    & [] && "empty" \
    & cal(D) :: cal(C) && "declaration" \
$

From now onwards, we implicitly assume a crate $cal(C)$.

