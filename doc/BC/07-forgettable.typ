#import "../helpers.typ": *
=== Forgettable <sec-forgettable>
// DONE: add a big red comment saying that this is the one subtle judgement about which soundness will be hard to assess. In particular, the mutable borrow rule is the tricky one.
// DONE: define a judgement: Gamma, S |- forget(tau) where S is a set of "outlived" lifetimes (using Lambda for S). Rules:
// - type variables are forgettable
// - for box, tuple, cons: forgettable if the inner values/fields are forgettable
// - shared_borrow alpha tau:
//   forall beta in S, Gamma |- beta <= alpha
//   Gamma \{alpha} union {alpha^tombstone}, S union {alpha} |- forget(tau)
//   --------------
//   Gamma, S |- forget(shared_borrow alpha tau)
// - shared_loan alpha tau:
//   forall beta in S, Gamma |- beta <= alpha
//   Gamma \{alpha} union {alpha^tombstone}, S union {alpha} |- forget(tau)
//   --------------
//   Gamma, S |- forget(shared_loan alpha tau)
// - mut_borrow alpha (tau_0 | tau_1):
//   forall beta in S, Gamma |- beta <= alpha
//   Gamma \{alpha} union {alpha^tombstone}, S union {alpha} |- forget(tau_0)
//   Gamma \{alpha} union {alpha^tombstone} |- tau_1 <= tau_0
//   --------------
//   Gamma, S |- forget(mut_borrow alpha (tau_0 | tau_1))
// - mut_loan alpha tau:
//   forall beta in S, Gamma |- beta <= alpha
//   Gamma \{alpha} union {alpha^tombstone}, S union {alpha} |- forget(tau)
//   --------------
//   Gamma, S |- forget(mut_loan alpha tau)
// DONE: add the following examples. Explain that the rules are subtle because we want to support very general types, including borrows of loans (i.e., self-referential) types.
// - {beta <= alpha}, empty |- mut_borrow alpha (tau | mut_loan beta tau)
// - empty, empty |- mut_borrow alpha (mut_borrow beta tau | mut_borrow beta tau)

#todo[Actually we don't need a special judgement! We can define $tau$ as forgettable in $ Gamma$ as: $Gamma tack.r tau <= bot$]

#warning[This is the one subtle judgement about which soundness will be hard to assess. In particular, the mutable borrow rule (Forgettable-MutableBorrow) is the tricky one.]

We define the judgement $#jforget($Gamma$, $Lambda$, $tau$)$, where $Lambda$ is a set of _outlived_ lifetimes. Intuitively, a type is forgettable if we can soundly forget a value of that type without violating the borrow-checking invariants. This is the important rule we use when overwriting values in assignment evaluation: when doing so we have to make sure we do not forget lifetime constraints. The rules are subtle because we want to support very general types, including borrows of loans (i.e., self-referential types).

*Example:*
```rust
let mut x = 0;
let mut p = &mut x;
// x -> mut_loan alpha u32
// p -> mut_borrow alpha (u32|u32)

let q = &mut (*p);
// x -> mut_loan alpha u32
// p -> mut_borrow alpha (u32|mut_loan beta u32)
// q -> mut_borrow beta (u32|u32)

p = move q;
// x -> mut_loan alpha u32
// p -> mut_borrow beta (u32|u32)
// q -> bottom
// We must remember that: beta < alpha
// This constraint is introduced by the fact that upon overriding
// `mut_borrow alpha (u32|mut_loan beta u32)`, this value must be forgettable.
// In other words, forgettable assesses that we have enough lifetime constraints
// in the context to subsume the constraints naturally implied by the structure
// of values like `mut_borrow alpha (u32|mut_loan beta u32)` (in this specific case,
// we must end beta before ending alpha).
```

#warning[Does Forgettable-SharedBorrow really work? (the conditional subtyping between $tau_1$ and $tau_0$)]

#warning[What happens if we use nested borrows with the same lifetime (there might be an issue in reorg): mut_borrow alpha (mut_borrow alpha tau)]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Var],
      $$,
      $#jforget($Gamma$, $Lambda$, $a$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bottom],
      $$,
      $#jforget($Gamma$, $Lambda$, $bot$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforget($Gamma$, $Lambda$, $tau_(l i t)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforget($Gamma$, $Lambda$, $tau$)$,
      $#jforget($Gamma$, $Lambda$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i. quad #jforget($Gamma$, $Lambda$, $tau_i$)$,
      $#jforget($Gamma$, $Lambda$, $(#ov($tau$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Cons],
      $forall i. quad #jforget($Gamma$, $Lambda$, $tau_i$)$,
      $#jforget($Gamma$, $Lambda$, $#tcons($#ov($tau$)$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $forall beta in Lambda. quad Gamma tack.r beta <= alpha quad quad #jforget($(Gamma without {alpha}) union {#ldead($alpha$)}$, $Lambda union {alpha}$, $tau$)$,
      $#jforget($Gamma$, $Lambda$, $#stshrb($alpha$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $forall beta in Lambda. quad Gamma tack.r beta <= alpha quad quad #jforget($(Gamma without {alpha}) union {#ldead($alpha$)}$, $Lambda union {alpha}$, $tau$)$,
      $#jforget($Gamma$, $Lambda$, $#tshrl($alpha$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $forall beta in Lambda. quad Gamma tack.r beta <= alpha quad quad #jforget($(Gamma without {alpha}) union {#ldead($alpha$)}$, $Lambda union {alpha}$, $tau_0$) quad quad (Gamma without {alpha}) union {#ldead($alpha$)} tack.r tau_1 <= tau_0$,
      $#jforget($Gamma$, $Lambda$, $#tmutb($alpha$, $tau_0$, $tau_1$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $forall beta in Lambda. quad Gamma tack.r beta <= alpha quad quad #jforget($(Gamma without {alpha}) union {#ldead($alpha$)}$, $Lambda union {alpha}$, $tau$)$,
      $#jforget($Gamma$, $Lambda$, $#tmutl($alpha$, $tau$)$)$,
    ) $),
  ),
  caption: [Forgettable rules],
)

*Examples:*

- $#jforget(${alpha <= beta}$, $emptyset$, $#tmutb($alpha$, $#tmutb($beta$, $tau$, $tau$)$, $#tmutb($beta$, $tau$, $tau$)$)$)$: the usual constraints about nested mutable borrows.

- $#jforget(${beta <= alpha}$, $emptyset$, $#tmutb($alpha$, $tau$, $#tmutl($beta$, $tau$)$)$)$: in this case we want to force the inner loan to end before the outer borrow.

- $#jforget(${alpha <= beta}$, $emptyset$, $#tmutb($alpha$, $#tmutl($beta$, $tau$)$, $#tmutl($beta$, $tau$)$)$)$: however in this case (self-referential type) it's the contrary!

