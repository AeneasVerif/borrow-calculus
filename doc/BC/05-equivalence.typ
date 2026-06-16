#import "../helpers.typ": *
=== Equivalence and subtyping

Subtyping ($Gamma tack.r tau_1 <= tau_2$) is driven by lifetime ordering. Lifetimes are _covariant_ in loans (a shorter lifetime is a subtype), and _contravariant_ in borrows (a longer lifetime is a subtype).

// DONE: rename the Type-... rules to EquivType-...
// DONE: rename the Sub-... rules to Subtype-...

// DONE: remove the rule for EquivType-Def and replace it with a definition
// DONE: add the following rules:
// - EquivType-Dead-MutLoan: Gamma |- alpha^tombstone => mut_loan alpha tau = tau
// - EquivType-Dead-SharedLoan: Gamma |- alpha^tombstone => shared_loan alpha tau = tau
// - EquivType-Dead-MutBorrow: Gamma |- alpha^tombstone => mut_borrow alpha (tau_0, tau_1) = bottom
// - EquivType-Dead-SharedBorrow: Gamma |- alpha^tombstone => shared_borrow alpha tau = bottom
// - EquivType-Dead-ReservedBorrow: Gamma |- alpha^tombstone => reserved_borrow alpha tau = bottom
// DONE: use full names instead of abbreviations (Shr -> Shared, Brw -> Borrow, etc.)

#warning[TODO: we need transitivity of subtyping]

*Definition (type equivalence):* $Gamma tack.r tau_1 equiv tau_2 ::= Gamma tack.r tau_1 <= tau_2 and Gamma tack.r tau_2 <= tau_1$.

#warning[Double-check the inequality between current types in the Subtype-MutableBorrow rule: I think it's fine to have an inequality about the current type, and it's actually quite important to have it if we want make the type-system usable, but I'm not sure how to justify that. Also double-check the loan rules (Subtype-MutableLoan, Subtype-SharedLoan): I think the inequalities are reversed with regards to the borrow rules.]

#warning[Add Subtype-Cons-Adt rule (that includes lifetime constraints)]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $Gamma tack.r tau <= tau$,
    ) $,
    [],
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r beta <= alpha quad Gamma tack.r tau_"promise"' = tau_"promise" quad Gamma tack.r tau_"cur" <= tau_"cur"'$,
      $Gamma tack.r #tmutb($alpha$, $tau_"promise"$, $tau_"cur"$) <= #tmutb($beta$, $tau_"promise"'$, $tau_"cur"'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r beta <= alpha quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #stshrb($alpha$, $tau$) <= #stshrb($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha <= beta quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tmutl($alpha$, $tau$) <= #tmutl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha <= beta quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) <= #tshrl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tbox($tau$) <= #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $forall i. quad Gamma tack.r tau_i <= tau_i'$,
      $Gamma tack.r (#ov($tau$)) <= (#ov($tau'$))$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $"no loan, borrow" in tau$,
      $Gamma tack.r tau <= #stbot$,
    ) $,
    $ #nrule(
      name: [Subtype-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r tau_j equiv tau_j'$,
      $Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] <= #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [Subtype-Cons],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r #tcons($#ov($tau$)$) <= #tcons($#ov($tau'$)$)$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-MutableLoan],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tmutl($alpha$, $tau$) equiv tau$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-SharedLoan],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tshrl($alpha$, $tau$) equiv tau$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-MutableBorrow],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tmutb($alpha$, $tau_0$, $tau_1$) equiv #stbot$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-SharedBorrow],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #stshrb($alpha$, $tau$) equiv #stbot$,
    ) $,
    $ #nrule(
      name: [EquivType-Dead-ReservedBorrow],
      $Gamma tack.r #ldead($alpha$)$,
      $Gamma tack.r #tresb($alpha$, $tau$) equiv #stbot$,
    ) $,
  ),
  caption: [Equivalence and subtyping rules (definitions)],
)

#v(1em)

// DONE: we need to add explanations about erased lifetimes.
// Erased lifetimes can only appear in the type of binders: they can never appear in a "type value" (i.e., in x : tau -> tau' they can appear in $tau$ but not $tau'$). The subtyping/equivalence rules that mention erased lifetimes are necessary because of the following reasons:
// - whenever we assign to a value, we must make sure that we do not update its type. For instance, we must make sure that we do not assign a u32 to a bool. So in theory we should check that the value $tau$ we assign to a place is a subtype of the type of that place.
// - however this causes issues with borrows. Consider the following example:
//   let x = 0; let y = 1; let p = &mut x; let pp = &mut p; *pp = &mut y;
//   The problem is that if we enforce that &mut y is a subtype of `*pp` at the moment we do the assignment, then the lifetimes of the borrows of x and y get unified, meaning that when retrieving access to x we need to end pp: the code doesn't borrow-check (while rustc successfully validates this code).
// - our solution is as follows: erased lifetimes allow doing a strong update of the binder. When writing to a place whose type contains erased lifetimes, we introduce fresh lifetimes for the erased lifetimes, then do unification (because of subtyping). As there is no point in tracking these lifetimes, we simply keep them as always erased.
// - something else important to mention is that it can happen that the type of a place does mention non erased lifetimes (that is, lifetimes bound in the function signature). In this situation, the fact that we enforce a subtyping relation is good, because the user will expect the lifetimes to be unified.
// - for this to work we need to add rules to the lifetime constraint judgement: put these rules in a figure after Figure 1 that you will name "Lifetime constraint rules: erased lifetimes". Put a comment that links to this paragraph. We need this figure to contain two rules:
//   - erased <= alpha
//   - alpha <= erased

*Erased lifetimes.* <par-erased-lifetimes> Erased lifetimes (#lerased) can only appear in the type of binders: they can never appear in a "type value" (i.e., in the binding $x : tau -> tau'$, they can appear in $tau$ but not in $tau'$). The subtyping and equivalence rules that mention erased lifetimes are necessary for the following reasons.

Whenever we assign to a value, we must make sure that we do not update its type. For instance, we must make sure that we do not assign a `u32` to a `bool`. So in theory we should check that the value type $tau$ we assign to a place is a subtype of the type of that place.

#todo[examples below: we will need extremely general rules that basically allow writing anything to anywhere *as long as the types are compatible* (that is: they essentially have the same layout). This means the lifetime constraints will not be enforced upon assigning (as with rustc's borrow checker) but when ending borrows. This will appear when: ending borrows of course, and in the "forgettable" predicate (when we "forget" a value we override - technically, this happens when assigning, but this doesn't come from a unification of a value with the type of its destination).]

However this causes issues with borrows and lifetimes. Consider the following example:

```rust
let x : u32 = 0;
let y : u32 = 1;
let p : &'_ mut u32 = &mut x;
// x -> mut_loan alpha u32
// y -> u32
// p -> mut_borrow alpha (u32|u32)
p     : &'_ mut u32 = &mut y; // We *mustn't* unify the lifetimes
// x -> mut_loan alpha u32
// y -> mut_loan beta u32
// p -> mut_borrow beta (u32|u32)
```

```rust
let x : u32 = 0;
let y : u32 = 1;
let p : &'_ mut u32 = &mut x;
let pp : &'_ mut (&'_ mut u32) = &mut p;
*pp = &mut y; // We *mustn't* unify the lifetimes
assert!(x == 0);
assert!(**pp == 1);
```
If we enforce that `&mut y` is a subtype of `*pp` when evaluating the assignment, then the lifetimes of the borrows of `x` and `y` get unified, meaning that when retrieving access to `x` we need to end `pp`: the code doesn't borrow-check while `rustc` successfully validates this code.

#todo[show example above with environments]

Our solution is as follows: in practice in the code above the types of the binders `p` and `pp` use erased lifetimes (`pp : &'_ mut &'_ mut u32`). In our semantics, we say that erased lifetimes allow doing a _strong update_ of the binder (i.e., modifying the type of the binder itself — not the type it maps to which is, in a sense, a value): when writing to a place whose type contains erased lifetimes, what we intuitively do is introduce fresh lifetimes for the erased lifetimes, then do unification (because of subtyping). Because the lifetimes are fresh, no constraints are actually introduced. As there is no point in tracking these lifetimes (they do not introduce constraints), we simply keep them as always erased. This allows us to accept the example above.

Something else important to mention is that the type of a place can mention non-erased lifetimes (that is, lifetimes bound in the function signature). In this situation, the fact that we enforce a subtyping relation is good, because the user will expect the lifetimes to be unified.

For this to work we need add rules about erased lifetimes in the lifetime constraint judgement (see @fig-lifetime-erased).

#todo[detail this example:
```rust
fn f<'a>(x : Adt<'a>) {
  let y : &'_ mut Adt<'a> = &mut x;
}

fn g<'a>(x : &'a mut u32, y : u32) {
  x : &'a mut u32 = &mut y; // We forbid this, though it is actually sound
}
```]

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Trans],
      $Gamma tack.r tau_1 <= tau_2 quad Gamma tack.r tau_2 <= tau_3$,
      $Gamma tack.r tau_1 <= tau_3$,
    ) $,
    $ #nrule(
      name: [EquivType-Refl],
      $$,
      $Gamma tack.r tau equiv tau$,
    ) $,
    $ #nrule(
      name: [EquivType-Sym],
      $Gamma tack.r tau_1 equiv tau_2$,
      $Gamma tack.r tau_2 equiv tau_1$,
    ) $,
    $ #nrule(
      name: [EquivType-Trans],
      $Gamma tack.r tau_1 equiv tau_2 quad Gamma tack.r tau_2 equiv tau_3$,
      $Gamma tack.r tau_1 equiv tau_3$,
    ) $,
    $ #nrule(
      name: [EquivType-MutableBorrow],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau_1 equiv tau_1' quad Gamma tack.r tau_2 equiv tau_2'$,
      $Gamma tack.r #tmutb($alpha$, $tau_1$, $tau_2$) equiv #tmutb($beta$, $tau_1'$, $tau_2'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-SharedBorrow],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #stshrb($alpha$, $tau$) equiv #stshrb($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-MutableLoan],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tmutl($alpha$, $tau$) equiv #tmutl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-SharedLoan],
      $Gamma tack.r alpha = beta quad Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) equiv #tshrl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-Box],
      $Gamma tack.r tau equiv tau'$,
      $Gamma tack.r #tbox($tau$) equiv #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [EquivType-Tuple],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r (#ov($tau$)) equiv (#ov($tau'$))$,
    ) $,
    $ #nrule(
      name: [EquivType-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r tau_j equiv tau_j'$,
      $Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] equiv #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [EquivType-Cons],
      $forall i. quad Gamma tack.r tau_i equiv tau_i'$,
      $Gamma tack.r #tcons($#ov($tau$)$) equiv #tcons($#ov($tau'$)$)$,
    ) $,
  ),
  caption: [Equivalence and subtyping (derived rules)],
)

