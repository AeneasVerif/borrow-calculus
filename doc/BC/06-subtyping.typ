#import "../helpers.typ": *
== Subtyping

Subtyping ($Delta, Gamma tack.r tau_1 <= tau_2$) is driven by lifetime ordering. Lifetimes are _covariant_ in loans (a shorter lifetime is a subtype), and _contravariant_ in borrows (a longer lifetime is a subtype).

We define type equivalence as follows:
$
  #jequiv($Delta$, $Gamma$, $tau$, $tau'$)
  ::= #jsubtype($Delta$, $Gamma$, $tau$, $tau'$)
    and #jsubtype($Delta$, $Gamma$, $tau'$, $tau$).
$

#warning[Add Subtype-Cons-Adt rule (that includes lifetime constraints).
The rule should state that:

```
Adt(alpha_i, tau_j) where c_k = ... | Cons(tau'_l) | ... in D
tau'_l[alpha_i/beta_i, tau_j/tau'_j] = tau''_l
Gamma |- tau <= Cons(tau''_l)
TODO: lifetime constraints
-----------------------------------
Gamma |- tau <= Adt(beta_i, tau'_i)
```
]

#warning[Shared borrows are invariant??
We need something that allows us to weaken borrows. But we have to be careful because shared loans accessible from borrows have non-trivial implications. For instance, one might be tempted to provide the following rule:

```
'a >= 'b
tau <= tau'
================================
&'a (tau|tau) <= &'b (tau'|tau')
```

But then the following becomes possible:
```rust
let x = 0;
let p0 = &x;
// x  -> shared_loan 'a u32
// p0 -> &'a (u32|u32) <= &'a (shared_loan 'b u32|shared_loan 'b u32)
let p1 = &*p0;
// x  -> shared_loan 'a u32
// p0 -> &'a (shared_loan 'b u32|shared_loan 'b u32)
// p1 -> &'b (u32|u32)
//
// End 'a:
// x  -> u32
// p0 -> bottom
// p1 -> &'b (u32|u32)
assert!(x == 0);
assert!(*p1 == 0); // !
```
]

#todo[We need to think more about shared subtyping of mutable borrows: we can actually relax the rules (we can ignore the promised type).]
#todo[Convert mutable borrows to shared borrows, and vice-versa (in the latter case: if we're behind a shared borrow).
A mutable borrow behind a shared borrow essentially behaves like a shared borrow. In particular, the presence of the shared borrow allows us to completely forget about the promised type - this is fine, because the corresponding mutable borrow should exist somewhere and enforce the lifetime constraints we need.
]

#todo[
```
loan 'a (T, U) <= (loan 'a T, loan 'a U)
shared_loan 'a (shared_loan 'a T) <= shared_loan 'a T
```
]

#info[No need for primitive rules to convert shared loans to mutable loans: they are derivable from the rules below.]

#info[
We used to enforcing that outer borrows end before inner borrows.
The purpose was to make rules like Subtype-MutableBorrow-Bot work nicely (we can assume that the outer lifetimes are dead when subtyping the inner values), which is useful when typechecking functions that perform reborrows. In particular, I do not see a way of making self-referential types work without it:
```rust
struct S {
  'a,
  x : mut_loan 'a u32,
  p : &'a mut u32,
}

fn reborrow<'b>(s : &'b mut S) -> &'b mut u32 {
  // s -> &'b mut S
  // After unfolding:
  // s -> &'b mut S {
  //   'a,
  //   x : mut_loan 'a u32,
  //   p : &'a mut (u32|u32),
  // }
  &mut (*(*s).p);
  // s -> &'b mut S {
  //   'a,
  //   x : mut_loan 'a u32,
  //   p : &'a mut (u32|mut_loan 'b u32),
  // }
  // out -> &'b mut u32
  //
  // Now, we need the following to hold: `Gamma |- s <= bot`.
  // The subtle part is the mut_loan 'b introduced by the reborrow.
  // If we can assume that outer borrows end before inner borrows, then we can
  // assume that 'b is dead when subtyping: `mut_loan 'b u32 <= bot`, which works.
  // Otherwise, we might need to constraint the existentially quantified lifetime
  // 'a, which we can't (it's existentially quantified, so it must never be constrained
  // so that we can refold the type S in such a way that we can "forget" it).
}
```
]

Note that the subtyping rules for #ssubtype and $<=$ reverse the lifetime constraints about the shared loans.

#info[
SharedSubtype-MutableBorrow is subtle as the lifetime of the mutable borrow may evole
independently of the lifetime we see through the shared view. For this reason, in the proof,
we have to remember the original lifetime that the borrow and the loan agreed on when the
borrow was created. Moreover, we do not check that the current type is a subtype of the
promised type when ending mutable borrows inside of shared borrows: this contract is
checked directly on the mutable borrow (not through the _shared view_ the shared borrow
gives us), hence the reason why we can basically pick any $tau'_"p"$.
]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Refl],
      $$,
      $Delta, Gamma tack.r tau ssubtype tau$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $tau_"p" ~ tau'_"p" quad Delta, Gamma tack.r tau_"c" ssubtype tau'_"c"$,
      $Delta, Gamma tack.r #tmutb($alpha^?$, $tau_"p"$, $tau_"c"$) ssubtype #tmutb($beta^?$, $tau'_"p"$, $tau'_"c"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^? quad jssubtype(Delta, Gamma, tau, tau')$,
      $Delta, Gamma tack.r #tshrb($alpha^?$, $tau$) ssubtype #tshrb($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $Gamma tack.r alpha^? <= beta^? quad Delta, Gamma tack.r tau ssubtype tau'$,
      $Delta, Gamma tack.r #tmutl($alpha^?$, $tau$) ssubtype #tmutl($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $Gamma tack.r alpha^? >= beta^? quad Delta, Gamma tack.r tau ssubtype tau'$,
      $Delta, Gamma tack.r #tshrl($alpha^?$, $tau$) ssubtype #tshrl($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $Delta, Gamma tack.r tau ssubtype tau'$,
      $Delta, Gamma tack.r #tbox($tau$) ssubtype #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $forall i. quad Delta, Gamma tack.r tau_i ssubtype tau'_i$,
      $Delta, Gamma tack.r (#ov($tau_i$)) ssubtype (#ov($tau'_i$))$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($tau$, $tau_p$)$,
      $Delta, Gamma tack.r tau ssubtype #tbot($tau_p$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jcompat($tau_0$,
          $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $Delta, Gamma tack.r tau_0 ssubtype
        #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jcompat($tau_0$, $#tshrb($alpha^?$, $tau$)$)$,
      $Delta, Gamma tack.r tau_0 ssubtype #tshrb($alpha^?$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$) quad Delta, Gamma tack.r tau ssubtype tau'$,
      $Delta, Gamma tack.r #tmutl($alpha^?$, $tau$) ssubtype tau'$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $Delta, Gamma tack.r tau ssubtype tau'$,
      $Delta, Gamma tack.r #tshrl($alpha^?$, $tau$) ssubtype tau'$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $Delta, Gamma."kill"(alpha^?) tack.r tau ssubtype tau'$,
      $Delta, Gamma tack.r tau ssubtype #tmutl($alpha^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$) quad Delta, Gamma tack.r tau ssubtype tau'$,
      $Delta, Gamma tack.r tau ssubtype #tshrl($alpha^?$, $tau'$)$,
    ) $,
    /*$ #nrule(
      name: [SharedSubtype-ReservedBorrow-Bot],
      $$,
      $Gamma tack.r #tresb_old($l$, $tau$) ssubtype #stbot$,
    ) $,*/
    $ #nrule(
      name: [SharedSubtype-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Delta, Gamma tack.r tau_j equiv tau'_j$,
      $Delta, Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] ssubtype #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $forall i. quad Delta, Gamma tack.r tau_i ssubtype tau'_i$,
      $Delta, Gamma tack.r #tcons($#ov($tau$)$) ssubtype #tcons($#ov($tau'$)$)$,
    ) $,
  ),
  caption: [Shared subtyping rules (definition)],
)
#todo[Mutable borrow: could we assume that the shorter lifetime is dead when comparing the promised types?]
#info[I considered adding subtyping rules that would allow:
1. converting a mutable borrow to a shared borrow
2. seeing mutable borrows and shared borrows as equivalent when they are behind a shared borrow indirection

After investigating the proofs, I think 1. is possible but tedious and perhaps not that interesting (in many situations we can just introduce a shared reborrow - this doesn't work when converting an ADT that contains mutable borrows, though), while 2. actually does not hold:
```rust
// p0 -> shared_loan 'a &'b mut u32
// p1 -> &'a &'b mut u32 <= &'a &'b u32
p1 = &**p0;
// p0 -> shared_loan 'a &'b mut u32
// p1 -> &'a &'b u32
// p2 -> &'b u32 // points to the inside of p0 actually
//
// End 'a:
// p0 -> &'b mut u32
// p2 -> &'b u32 // reborrows p0, which can modify its borrowed value again!
```
]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $Delta, Gamma tack.r tau <= tau$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^? quad Delta, Gamma tack.r tau_"p" >= tau'_"p" quad Delta, Gamma tack.r tau_"c" <= tau'_"c"$,
      $Delta, Gamma tack.r #tmutb($alpha^?$, $tau_"p"$, $tau_"c"$) <= #tmutb($beta^?$, $tau'_"p"$, $tau'_"c"$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^? quad jssubtype(Delta, Gamma, tau, tau')$,
      $Delta, Gamma tack.r #tshrb($alpha^?$, $tau$) <= #tshrb($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha^? <= beta^? quad Delta, Gamma tack.r tau <= tau'$,
      $Delta, Gamma tack.r #tmutl($alpha^?$, $tau$) <= #tmutl($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha^? <= beta^? quad Delta, Gamma tack.r tau <= tau'$,
      $Delta, Gamma tack.r #tshrl($alpha^?$, $tau$) <= #tshrl($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $Delta, Gamma tack.r tau <= tau'$,
      $Delta, Gamma tack.r #tbox($tau$) <= #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple],
      $forall i. quad Delta, Gamma tack.r tau_i <= tau'_i$,
      $Delta, Gamma tack.r (#ov($tau_i$)) <= (#ov($tau'_i$))$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $#jforgetbc($Delta$, $Gamma$, $emptyset$, $#kw("false")$, $tau$)
        quad #jcompat($tau_b$, $tau$)$,
      $Delta, Gamma tack.r tau <= #tbot($tau_b$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jforgetbc($Delta$, $Gamma$, $emptyset$, $#kw("false")$, $tau_0$)
        quad #jcompat($tau_p$, $tau_c$)
        quad #jcompat($tau_0$,
          $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $Delta, Gamma tack.r tau_0 <=
        #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jforgetbc($Delta$, $Gamma$, $emptyset$, $#kw("false")$, $tau_0$)
        quad #jcompat($tau_0$, $#tshrb($alpha^?$, $tau$)$)$,
      $Delta, Gamma tack.r tau_0 <= #tshrb($alpha^?$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$) quad Delta, Gamma tack.r tau <= tau'$,
      $Delta, Gamma tack.r #tmutl($alpha^?$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$) quad Delta, Gamma tack.r tau <= tau'$,
      $Delta, Gamma tack.r #tshrl($alpha^?$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      $Delta, #lkill($Gamma$, $alpha^?$) tack.r tau <= tau'
        quad #jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("true")$, $tau$)$,
      $Delta, Gamma tack.r tau <= #tmutl($alpha^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Same],
      $Delta, Gamma tack.r tau <= tau'$,
      $Delta, Gamma tack.r tau <= #tmutl($alpha^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $Delta, Gamma tack.r tau <= tau'$,
      $Delta, Gamma tack.r tau <= #tshrl($alpha^?$, $tau'$)$,
    ) $,
    /*$ #nrule(
      name: [Subtype-ReservedBorrow-Bot],
      $$,
      $Gamma tack.r #tresb_old($l$, $tau$) <= #stbot$,
    ) $,*/
    $ #nrule(
      name: [Subtype-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Delta, Gamma tack.r tau_j equiv tau'_j$,
      $Delta, Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] <= #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [Subtype-Cons],
      $forall i. quad Delta, Gamma tack.r tau_i <= tau'_i$,
      $Delta, Gamma tack.r #tcons($#ov($tau$)$) <= #tcons($#ov($tau'$)$)$,
    ) $,
  ),
  caption: [Subtyping rules (definition)],
)

#info[
The borrow dead-right rules are useful to subtype a $#tmutb($emptyset$, $tau_p$, $tau_c$)$ to a $bot$ in a promised type (we need $#tmutb($emptyset$, $tau_p$, $tau_c$) >= bot$, not $#tmutb($emptyset$, $tau_p$, $tau_c$) <= bot$).
]

#info[
`Subtype-MutableLoan` used in combination with `Subtype-MutableLoan-Right` used to be
inconsistent. More precisely, the original version of `Subtype-MutableLoan-Right`
did not require the original type to be forgettable, allowing the following
counterexample:
```
&'a mut (u32|mut_loan 'b u32)
<= mut_loan 'b (&'a mut (u32|mut_loan 'b u32)) by Subtype-MutableLoan-Right
<= mut_loan 'b (&'a mut (u32|u32)) by the Subtype-MutableLoan above
```
and now we lost the fact that we can not end 'a without ending 'b first!

The new rule is consistent with the fact that we're essentially creating a "ghost"
mutable borrow that we then forget (it would be equivalent to create a mutable
borrow that we then put in an anonymous variable before forgetting it).
]

*Forgettable judgement*:
A type is "forgettable" if we can remove it from the context (by replacing it with a
$bot$) without losing information (all constraints are satisfied between current types and
promised types, etc.).
The forgettable judgement
$#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $tau$)$ records both the optional
lifetime of the most recent mutable borrow entered and whether the current
position is inside a mutable borrow.

A mutable borrow is forgettable in two situations:
- when its current type is already a subtype of its promised type, in which case
  we can technically already end it
- or if the current type is a subtype of its promised type _later_, under the
  assumption that the borrow's own lifetime is dead, and also if the current
  value is forgettable.
A loan is forgettable when it is
inside a mutable borrow or its lifetime is dead. Subtyping and forgettability
are mutually recursive.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $a$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $a$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $tau$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i. quad #jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $tau_i$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Cons],
      $forall i. quad #jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $tau_i$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#tcons($#ov($tau_i$)$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $tau_"lit"$)$,
    ) $,
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $Delta, #lkill($Gamma$, $beta^?$) tack.r tau_c <= tau_p
        quad #jforgetbc($Delta$, $Gamma$, $beta^?$, $#kw("true")$,
          $tau_c$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow-Endable],
      $Delta, Gamma tack.r tau_c <= tau_p$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#tshrb($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $tau$)
        quad #kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#tmutl($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$, $tau$)
        quad #kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#tshrl($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bot],
      $$,
      $#jforgetbc($Delta$, $Gamma$, $alpha^?$, $#kw("inside")$,
        $#tbot($tau$)$)$,
    ) $,
  ),
  caption: [Forgettable rules (definition)],
)

#info[Subtyping is transitive]

#info[The subtyping rule for construtors and ADTs can be relaxed (rather than requesting equivalence, we could analyze the use of the lifetimes and request covariance or contravariance when this is enough). We keep things simple for now.]
