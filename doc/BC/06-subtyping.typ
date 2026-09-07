#import "../helpers.typ": *
== Subtyping <sec-subtyping>

The subtyping judgement $cal(D), Delta, Gamma, Alpha tack.r tau_1 <= tau_2$ means that
$tau_1$ is a subtype of $tau_2$ in declaration context $cal(D)$, variable
context $Delta$, and lifetime context $Gamma$.
Lifetimes are _covariant_ in loans (a loan with a shorter lifetime is a subtype), and
_contravariant_ in borrows (a borrow with a longer lifetime is a subtype).
The judgement additionally carries a set of lifetimes $Alpha$, which records
the lifetimes of directly encompassing shared loans.
This set of lifetimes allows us to ignore shared loans that are directly inside
other shared loans with a longer lifetimes. We will need this to define the
join operation (this allows us to push shared loans outside of ADT variants).

We define type equivalence, and likewise *shared* type equivalence, as follows:
$
  #jequiv($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)
  &::= #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau$, $tau'$)
    and #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'$, $tau$) \
  #jsequiv($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)
  &::= #jssubtype($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)
    and #jssubtype($cal(D)$, $Delta$, $Gamma$, $tau'$, $tau$).
$

*Variance-indexed comparisons.*
The subtyping rules for ADTs and constructor applications compare the ADT arguments
according to the variance declared for the corresponding binder
(@sec-type-declarations). We therefore introduce the following abbreviations, where
$#kw("variance")$ ranges over ${#vcovar, #vcontra, #vinv}$:
$
  #vssubtype($cal(D)$, $Delta$, $Gamma$, $#vcovar$, $tau$, $tau'$)
    &::= #jssubtype($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$) \
  #vssubtype($cal(D)$, $Delta$, $Gamma$, $#vcontra$, $tau$, $tau'$)
    &::= #jssubtype($cal(D)$, $Delta$, $Gamma$, $tau'$, $tau$) \
  #vssubtype($cal(D)$, $Delta$, $Gamma$, $#vinv$, $tau$, $tau'$)
    &::= #jsequiv($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$) \
  #vsubtype($cal(D)$, $Delta$, $Gamma$, $#vcovar$, $tau$, $tau'$)
    &::= #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau$, $tau'$) \
  #vsubtype($cal(D)$, $Delta$, $Gamma$, $#vcontra$, $tau$, $tau'$)
    &::= #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'$, $tau$) \
  #vsubtype($cal(D)$, $Delta$, $Gamma$, $#vinv$, $tau$, $tau'$)
    &::= #jequiv($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$) \
  #vlftcomp($Gamma$, $#vcovar$, $alpha^?$, $beta^?$)
    &::= Gamma tack.r alpha^? >= beta^? \
  #vlftcomp($Gamma$, $#vcontra$, $alpha^?$, $beta^?$)
    &::= Gamma tack.r alpha^? <= beta^? \
  #vlftcomp($Gamma$, $#vinv$, $alpha^?$, $beta^?$)
    &::= Gamma tack.r alpha^? = beta^?
$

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
      $cal(D), Delta, Gamma tack.r tau ssubtype tau$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $tau_"p" ~ tau'_"p" quad cal(D), Delta, Gamma tack.r tau_"c" ssubtype tau'_"c"$,
      $cal(D), Delta, Gamma tack.r #tmutb($alpha^?$, $tau_"p"$, $tau_"c"$) ssubtype #tmutb($beta^?$, $tau'_"p"$, $tau'_"c"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^? quad jssubtype(cal(D), Delta, Gamma, tau, tau')$,
      $cal(D), Delta, Gamma tack.r #tshrb($alpha^?$, $tau$) ssubtype #tshrb($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $Gamma tack.r alpha^? <= beta^? quad cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r #tmutl($alpha^?$, $tau$) ssubtype #tmutl($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r #tshrl($alpha^?$, $tau$) ssubtype #tshrl($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r #tbox($tau$) ssubtype #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($cal(D)$, $tau$, $tau_p$)$,
      $cal(D), Delta, Gamma tack.r tau ssubtype #tbot($tau_p$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_0$,
          $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $cal(D), Delta, Gamma tack.r tau_0 ssubtype
        #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)
        quad #jcompat($cal(D)$, $tau_0$, $#tshrb($alpha^?$, $tau$)$)$,
      $cal(D), Delta, Gamma tack.r tau_0 ssubtype #tshrb($alpha^?$, $tau$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$) quad cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r #tmutl($alpha^?$, $tau$) ssubtype tau'$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r #tshrl($alpha^?$, $tau$) ssubtype tau'$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $cal(D), Delta, Gamma."kill"(alpha^?) tack.r tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r tau ssubtype #tmutl($alpha^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Right],
      $cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r tau ssubtype #tshrl($alpha^?$, $tau'$)$,
    ) $,

    $ #nrule(
      name: [SharedSubtype-Tuple],
      $#ov($tau_i$).#kw("length") = #ov($tau'_i$).#kw("length")$,
      $forall i. quad cal(D), Delta, Gamma tack.r tau_i ssubtype tau'_i$,
      $cal(D), Delta, Gamma tack.r (#ov($tau_i$)) ssubtype (#ov($tau'_i$))$,
    ) $,

    /*$ #nrule(
      name: [SharedSubtype-ReservedBorrow-Bot],
      $$,
      $Gamma tack.r #tresb($l$, $tau$) ssubtype #stbot$,
    ) $,*/
        grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Adt],
      $#ov($alpha^?$).#kw("length") = #ov($alpha'^?$).#kw("length")
        quad #ov($tau$).#kw("length") = #ov($tau'$).#kw("length")$,
      $forall i. quad vlftcomp(Gamma, dvariance(dlookup(cal(D), Tau), "lifetimes", i), alpha^?_i, alpha'^?_i)$,
      $forall j. quad vssubtype(cal(D), Delta, Gamma, dvariance(dlookup(cal(D), Tau), "typeVars", j), tau_j, tau'_j)$,
      $cal(D), Delta, Gamma tack.r #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]
        ssubtype #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $cal(D), Delta, Gamma tack.r #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]
        ssubtype #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$,
      $#ov($upsilon$).#kw("length") = #ov($upsilon'$).#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma tack.r upsilon_k ssubtype upsilon'_k$,
      $cal(D), Delta, Gamma tack.r
        #tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)
        ssubtype
        #tcons($Tau$, $n$, $#ov($alpha'^?$)$, $#ov($tau'$)$, $#ov($upsilon'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Cons-Adt],
      $cal(D), Delta, Gamma tack.r #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]
          ssubtype #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$,
      $n < #dfield(dlookup($cal(D)$, $Tau$), "constructors").#kw("length")$,
      $sigma = {#dat(dlookup($cal(D)$, $Tau$), "lifetimes", $i$) |-> alpha'^?_i,
        #dat(dlookup($cal(D)$, $Tau$), "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon$).#kw("length") = #dcons(dlookup($cal(D)$, $Tau$), $n$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma tack.r upsilon_k ssubtype
        #tsubst($sigma$, dconsfield(dlookup($cal(D)$, $Tau$), $n$, $k$))$,
      $cal(D), Delta, Gamma tack.r
        #tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)
        ssubtype #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Adt-Struct],
      $#dfield(dlookup($cal(D)$, $Tau$), "constructors").#kw("length") = 1$,
      $cal(D), Delta, Gamma tack.r #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]
        ssubtype #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$,
      $sigma = {#dat(dlookup($cal(D)$, $Tau$), "lifetimes", $i$) |-> alpha^?_i,
        #dat(dlookup($cal(D)$, $Tau$), "typeVars", $j$) |-> tau_j}$,
      $#ov($upsilon$).#kw("length") = #dcons(dlookup($cal(D)$, $Tau$), $0$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma tack.r
        #tsubst($sigma$, dconsfield(dlookup($cal(D)$, $Tau$), $0$, $k$)) ssubtype upsilon_k$,
      $cal(D), Delta, Gamma tack.r #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]
        ssubtype
        #tcons($Tau$, $0$, $#ov($alpha'^?$)$, $#ov($tau'$)$, $#ov($upsilon$)$)$,
    ) $),),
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
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Refl],
      $$,
      $cal(D), Delta, Gamma, Alpha tack.r tau <= tau$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Trans],
      $cal(D), Delta, Gamma, Alpha tack.r tau_0 <= tau_1$,
      $cal(D), Delta, Gamma, Alpha tack.r tau_1 <= tau_2$,
      $cal(D), Delta, Gamma, Alpha tack.r tau_0 <= tau_2$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^? quad cal(D), Delta, Gamma, emptyset tack.r tau_"p" >= tau'_"p" quad cal(D), Delta, Gamma, emptyset tack.r tau_"c" <= tau'_"c"$,
      $cal(D), Delta, Gamma, Alpha tack.r #tmutb($alpha^?$, $tau_"p"$, $tau_"c"$) <= #tmutb($beta^?$, $tau'_"p"$, $tau'_"c"$)$,
    ) $),
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha^? >= beta^? quad jssubtype(cal(D), Delta, Gamma, tau, tau')$,
      $cal(D), Delta, Gamma, Alpha tack.r #tshrb($alpha^?$, $tau$) <= #tshrb($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha^? <= beta^? quad cal(D), Delta, Gamma, Alpha tack.r tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r #tmutl($alpha^?$, $tau$) <= #tmutl($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan],
      $Gamma tack.r alpha^? <= beta^?
        quad cal(D), Delta, Gamma, Alpha union {beta^?} tack.r tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r #tshrl($alpha^?$, $tau$) <= #tshrl($beta^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Subsumed],
      $beta^? in Alpha quad Gamma tack.r alpha^? <= beta^?
        quad cal(D), Delta, Gamma, Alpha tack.r tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r #tshrl($alpha^?$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [Subtype-Box],
      $cal(D), Delta, Gamma, Alpha tack.r tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r #tbox($tau$) <= #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $tau$)
        quad #jcompat($cal(D)$, $tau_b$, $tau$)$,
      $cal(D), Delta, Gamma, Alpha tack.r tau <= #tbot($tau_b$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $tau_0$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)$,
      $#jcompat($cal(D)$, $tau_0$,
          $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $cal(D), Delta, Gamma, Alpha tack.r tau_0 <=
        #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $tau_0$)$,
      $#jcompat($cal(D)$, $tau_0$, $#tshrb($alpha^?$, $tau$)$)$,
      $cal(D), Delta, Gamma, Alpha tack.r tau_0 <= #tshrb($alpha^?$, $tau$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$) quad cal(D), Delta, Gamma, Alpha tack.r tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r #tmutl($alpha^?$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha^?$) quad cal(D), Delta, Gamma, Alpha tack.r tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r #tshrl($alpha^?$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      $cal(D), Delta, #lkill($Gamma$, $alpha^?$), Alpha tack.r tau <= tau'$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $tau$)$,
      $cal(D), Delta, Gamma, Alpha tack.r tau <= #tmutl($alpha^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Same],
      $cal(D), Delta, Gamma, Alpha tack.r tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r tau <= #tmutl($alpha^?$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $cal(D), Delta, Gamma, Alpha union {alpha^?} tack.r tau <= tau'$,
      $cal(D), Delta, Gamma, Alpha tack.r tau <= #tshrl($alpha^?$, $tau'$)$,
    ) $,
    /*$ #nrule(
      name: [Subtype-ReservedBorrow-Bot],
      $$,
      $Gamma tack.r #tresb($l$, $tau$) <= #stbot$,
    ) $,*/
    [],

    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Tuple],
      $#ov($tau_i$).#kw("length") = #ov($tau'_i$).#kw("length")$,
      $forall i. quad cal(D), Delta, Gamma, Alpha tack.r tau_i <= tau'_i$,
      $cal(D), Delta, Gamma, Alpha tack.r (#ov($tau_i$)) <= (#ov($tau'_i$))$,
    ) $),

    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Adt],
      $#ov($alpha^?$).#kw("length") = #ov($alpha'^?$).#kw("length")
        quad #ov($tau$).#kw("length") = #ov($tau'$).#kw("length")$,
      $forall i. quad vlftcomp(Gamma, dvariance(dlookup(cal(D), Tau), "lifetimes", i), alpha^?_i, alpha'^?_i)$,
      $forall j. quad vsubtype(cal(D), Delta, Gamma, dvariance(dlookup(cal(D), Tau), "typeVars", j), tau_j, tau'_j)$,
      $cal(D), Delta, Gamma, Alpha tack.r #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]
        <= #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Cons],
      $cal(D), Delta, Gamma, Alpha tack.r #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]
        <= #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$,
      $#ov($upsilon$).#kw("length") = #ov($upsilon'$).#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma, Alpha tack.r upsilon_k <= upsilon'_k$,
      $cal(D), Delta, Gamma, Alpha tack.r
        #tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)
        <=
        #tcons($Tau$, $n$, $#ov($alpha'^?$)$, $#ov($tau'$)$, $#ov($upsilon'$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Cons-Adt],
      $cal(D), Delta, Gamma, Alpha tack.r #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]
          <= #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$,
      $n < #dfield(dlookup($cal(D)$, $Tau$), "constructors").#kw("length")$,
      $sigma = {#dat(dlookup($cal(D)$, $Tau$), "lifetimes", $i$) |-> alpha'^?_i,
        #dat(dlookup($cal(D)$, $Tau$), "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon$).#kw("length") = #dcons(dlookup($cal(D)$, $Tau$), $n$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma, Alpha tack.r upsilon_k <=
        #tsubst($sigma$, dconsfield(dlookup($cal(D)$, $Tau$), $n$, $k$))$,
      $cal(D), Delta, Gamma, Alpha tack.r
        #tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)
        <= #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Adt-Struct],
      $#dfield(dlookup($cal(D)$, $Tau$), "constructors").#kw("length") = 1$,
      $cal(D), Delta, Gamma, Alpha tack.r #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]
        <= #tadt[$Tau$][$#ov($alpha'^?$)$][$#ov($tau'$)$]$,
      $sigma = {#dat(dlookup($cal(D)$, $Tau$), "lifetimes", $i$) |-> alpha^?_i,
        #dat(dlookup($cal(D)$, $Tau$), "typeVars", $j$) |-> tau_j}$,
      $#ov($upsilon$).#kw("length") = #dcons(dlookup($cal(D)$, $Tau$), $0$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma, Alpha tack.r
        #tsubst($sigma$, dconsfield(dlookup($cal(D)$, $Tau$), $0$, $k$)) <= upsilon_k$,
      $cal(D), Delta, Gamma, Alpha tack.r #tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]
        <=
        #tcons($Tau$, $0$, $#ov($alpha'^?$)$, $#ov($tau'$)$, $#ov($upsilon$)$)$,
    ) $),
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

#info[
The `Subtype-MutableLoan-Right` and `Subtype-SharedLoan-Subsumed` allow us to
prove the following, that we need to make the join operation work:
```rust
Cons (mut_loan 'a T) List<T> <= mut_loan 'a (Cons T List<T>)
                             <= mut_loan 'a List<T>

Cons (shared_loan 'a T) List<T> <= shared_loan 'a (Cons T List<T>)
                                <= shared_loan 'a List<T>
```
We need it to do things like this:
```rust
join(Nil, Cons (mut_loan 'a T) List<T>) = mut_loan 'a ADT<T>
```
]

*Forgettable judgement*:
A type is "forgettable" if we can remove it from the context (by replacing it with a
$bot$) without losing information (all constraints are satisfied between current types and
promised types, etc.).
The forgettable judgement
$#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)$
carries the same parameters as the subtyping judgement, together with the
$#kw("inside")$ boolean that records whether the current type appears inside
a mutable borrow (we need it for loans: for instance a mutable loan is forgettable
only if it appears inside a mutable borrow).

A mutable borrow is forgettable when:
- in the future, when the borrow's lifetime is killed, the current type is
  a subtype of its promised type
- its current type is itself forgettable (at $#kw("inside") = #kw("true")$).
A loan is forgettable when it is inside a mutable borrow or its lifetime is
dead; a *shared* loan is additionally forgettable when it is subsumed by an
enclosing shared loan recorded in $Alpha$, exactly as in
#box[Subtype-SharedLoan-Subsumed]. Subtyping and forgettability are mutually
recursive.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Forgettable-Var],
      $#jtyforget($Delta$, $a$, $#kw("inside")'$)
        quad #kw("inside")' arrow.r.double #kw("inside")$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $a$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $#tbox($tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Literal],
      $$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-SharedBorrow],
      $$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tshrb($beta^?$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Bot],
      $$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tbot($tau$)$)$,
    ) $,

    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i. quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_i$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $(#ov($tau_i$))$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)
        quad #kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta^?$, $tau$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)$,
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)
        or (exists gamma^? in Alpha, Gamma tack.r beta^? <= gamma^?)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tshrl($beta^?$, $tau$)$)$,
    ) $),


    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $cal(D), Delta, #lkill($Gamma$, $beta^?$), emptyset tack.r tau_c <= tau_p
        quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$,
          $tau_c$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Adt],
      $#dfield(dlookup($cal(D)$, $Tau$), "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length")
        quad #dfield(dlookup($cal(D)$, $Tau$), "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $#dfield(dlookup($cal(D)$, $Tau$), "forget") = #psome($(#kw("inside")_Tau, C)$)
        quad #kw("inside")_Tau arrow.r.double #kw("inside")
        quad #padtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?$)$)$,
      $forall j. quad C[j] = #psome($#kw("inside")_j$) arrow.r.double
        #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$,
          $#kw("inside")_j$, $tau_j$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Cons],
      $#dfield(dlookup($cal(D)$, $Tau$), "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length")
        quad #dfield(dlookup($cal(D)$, $Tau$), "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $n < #dfield(dlookup($cal(D)$, $Tau$), "constructors").#kw("length")$,
      $#ov($upsilon$).#kw("length") = #dcons(dlookup($cal(D)$, $Tau$), $n$).#kw("fields").#kw("length")$,
      $forall k. quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tcons($Tau$, $n$, $#ov($alpha^?$)$, $#ov($tau$)$, $#ov($upsilon$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Struct],
      $#dfield(dlookup($cal(D)$, $Tau$), "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length")
        quad #dfield(dlookup($cal(D)$, $Tau$), "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $#dfield(dlookup($cal(D)$, $Tau$), "constructors").#kw("length") = 1$,
      $sigma = {#dat(dlookup($cal(D)$, $Tau$), "lifetimes", $i$) |-> alpha^?_i,
        #dat(dlookup($cal(D)$, $Tau$), "typeVars", $j$) |-> tau_j}$,
      $forall k. quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        tsubst($sigma$, dconsfield(dlookup($cal(D)$, $Tau$), $0$, $k$)))$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau$)$]$)$,
    ) $),),
  caption: [Forgettable rules (definition)],
)

where $#box[#raw("adt_lft_forgettable")]$ checks that the ambient lifetime context
entails every lifetime constraint declared by the ADT --- not necessarily at the
instantiated lifetime arguments themselves, but at arguments they may first be
weakened to along the declared variances (essentially we allow leveraging this:
$tau <= bot <-> exists tau', tau <= tau' and tau' <= bot$):
$
&#padtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?$)$) ::= \
&quad exists #ov($alpha'^?$). thin #ov($alpha^?$).#kw("length") = #ov($alpha'^?$).#kw("length") and\
&quad quad (forall i. thin #vlftcomp($Gamma$, dlftvariance(dlookup($cal(D)$, $Tau$), $i$), $alpha^?_i$, $alpha'^?_i$)) and \
&quad quad #kw("let") thin sigma = {#dat(dlookup($cal(D)$, $Tau$), "lifetimes", $i$) |-> alpha'^?_i} thin #kw("in") \
&quad quad forall (beta <= gamma) in #dfield(dlookup($cal(D)$, $Tau$), "lifetimeConstraints"),
  thin Gamma tack.r sigma(beta) <= sigma(gamma)
$

#info[Subtyping is transitive]

#info[The subtyping rules for ADTs and constructor applications rely on the variance
annotations of the type declaration (see @sec-type-declarations): a
covariant binder is compared covariantly, a contravariant binder contravariantly and
an invariant binder up to equivalence.]

*Environment subtyping:*
#metadata(none) <sec-env-subtyping>
Subtyping is lifted to environments pointwise:
$
  #jsubenv($cal(D)$, $Delta$, $Gamma$, $[]$, $[]$) &::= #kw("true") \
  #jsubenv($cal(D)$, $Delta$, $Gamma$,
    $(x arrow.r.bar tau :: Omega)$, $(x' arrow.r.bar tau' :: Omega')$) &::=
    x = x' and #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau$, $tau'$)
      and #jsubenv($cal(D)$, $Delta$, $Gamma$, $Omega$, $Omega'$) \
  #jsubenv($cal(D)$, $Delta$, $Gamma$, $\_$, $\_$) &::= #kw("false")
$
