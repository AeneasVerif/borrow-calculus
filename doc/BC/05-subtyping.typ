#import "../helpers.typ": *
== Subtyping

Subtyping ($Gamma tack.r tau_1 <= tau_2$) is driven by lifetime ordering. Lifetimes are _covariant_ in loans (a shorter lifetime is a subtype), and _contravariant_ in borrows (a longer lifetime is a subtype).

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

#info[In the reorganization we enforce that we end outer borrows before ending inner borrows. This is useful to make rules like Subtype-MutableBorrow-Bot work nicely (we can assume that the outer lifetimes are dead when subtyping the inner values), which is useful when typechecking functions that perform reborrows. In particular, I do not see a way of making self-referential types work without it:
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
For SharedSubtype-MutableBorrow we used to require that $Gamma tack.r alpha >= beta$ but that doesn't work (we can't prove that the invariant is preserved) because the lifetime in the mutable borrow and the lifetime of the mutable borrow seen through the shared borrow can evolve independently through subtyping. Interestingly, we actually do not need this condition because we forbid ending outer borrows before ending inner borrows: in the present case, we use shared subtyping to relate the type seen through a shared borrow with the value that is being pointed to. If we get to the mutable borrow case, this means this mutable borrow is inside a shared loan and we need to end the shared loan before ending the mutable borrow: independently of the lifetime inside the mutable borrow, as long as the shared borrow exists we know we have access to the mutable borrow and the lifetime doesn't really matter. This also works because we can not derive shared borrows directly from mutable borrows (contrary to shared borrows - see the rules to create shared borrows).
]

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [SharedSubtype-Refl],
      $$,
      $Gamma tack.r tau ssubtype tau$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $tau_"p" ~ tau'_"p" quad Gamma tack.r tau_"c" ssubtype tau'_"c"$,
      $Gamma tack.r #tmutb($alpha$, $tau_"p"$, $tau_"c"$) ssubtype #tmutb($beta$, $tau'_"p"$, $tau'_"c"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow],
      $Gamma tack.r alpha >= beta quad jssubtype(Gamma, tau, tau')$,
      $Gamma tack.r #tshrb($alpha$, $tau$) ssubtype #tshrb($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan],
      $Gamma tack.r alpha <= beta quad (Gamma without {beta}) union {#ldead($beta$)} tack.r tau ssubtype tau'$,
      $Gamma tack.r #tmutl($alpha$, $tau$) ssubtype #tmutl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan],
      $Gamma tack.r alpha >= beta quad Gamma tack.r tau ssubtype tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) ssubtype #tshrl($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box],
      $Gamma tack.r tau ssubtype tau'$,
      $Gamma tack.r #tbox($tau$) ssubtype #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple],
      $forall i. quad Gamma tack.r tau_i ssubtype tau'_i$,
      $Gamma tack.r (#ov($tau_i$)) ssubtype (#ov($tau'_i$))$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Box-Bot],
      $#jcompat($#tbox($tau$)$, $tau_#kw("b")$) quad Gamma tack.r tau ssubtype #tbot($tau$)$,
      $Gamma tack.r #tbox($tau$) ssubtype #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Tuple-Bot],
      $#jcompat($(#ov($tau_i$))$, $tau_#kw("b")$) quad forall i. quad Gamma tack.r tau_i ssubtype #tbot($tau_i$)$,
      $Gamma tack.r (#ov($tau_i$)) ssubtype #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Cons-Bot],
      $#jcompat($#tcons($#ov($tau_i$)$)$, $tau_#kw("b")$) quad forall i. quad Gamma tack.r tau_i ssubtype #tbot($tau_i$)$,
      $Gamma tack.r #tcons($#ov($tau_i$)$) ssubtype #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Literal-Bot],
      $jcompat(tau_"lit", tau_#kw("b"))$,
      $Gamma tack.r tau_"lit" ssubtype #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow-Bot],
      $jcompat(#tmutb($alpha$, $tau_p$, $tau_c$), tau_#kw("b"))$,
      $Gamma tack.r #tmutb($alpha$, $tau_p$, $tau_c$) ssubtype #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedBorrow-Bot],
      $jcompat(#stshrb($alpha$, $tau$), tau_#kw("b"))$,
      $Gamma tack.r #stshrb($alpha$, $tau$) ssubtype #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot-Bot],
      $jcompat(tau, tau_#kw("b"))$,
      $Gamma tack.r #tbot($tau$) ssubtype #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha$) quad Gamma tack.r tau ssubtype tau'$,
      $Gamma tack.r #tmutl($alpha$, $tau$) ssubtype tau'$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Left],
      $Gamma tack.r tau ssubtype tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) ssubtype tau'$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableLoan-Right],
      $(Gamma without {alpha}) union {#ldead($alpha$)} tack.r tau ssubtype tau'$,
      $Gamma tack.r tau ssubtype #tmutl($alpha$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SharedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha$) quad Gamma tack.r tau ssubtype tau'$,
      $Gamma tack.r tau ssubtype #tshrl($alpha$, $tau'$)$,
    ) $,
    /*$ #nrule(
      name: [SharedSubtype-ReservedBorrow-Bot],
      $$,
      $Gamma tack.r #tresb_old($l$, $tau$) ssubtype #stbot$,
    ) $,*/
    $ #nrule(
      name: [SharedSubtype-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r tau_j equiv tau'_j$,
      $Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] ssubtype #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $forall i. quad Gamma tack.r tau_i ssubtype tau'_i$,
      $Gamma tack.r #tcons($#ov($tau$)$) ssubtype #tcons($#ov($tau'$)$)$,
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
      $Gamma tack.r tau <= tau$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha >= beta quad Gamma tack.r tau_"p" >= tau'_"p" quad Gamma tack.r tau_"c" <= tau'_"c"$,
      $Gamma tack.r #tmutb($alpha$, $tau_"p"$, $tau_"c"$) <= #tmutb($beta$, $tau'_"p"$, $tau'_"c"$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow],
      $Gamma tack.r alpha >= beta quad jssubtype(Gamma, tau, tau')$,
      $Gamma tack.r #tshrb($alpha$, $tau$) <= #tshrb($beta$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan],
      $Gamma tack.r alpha <= beta quad (Gamma without {beta}) union {#ldead($beta$)} tack.r tau <= tau'$,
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
      $forall i. quad Gamma tack.r tau_i <= tau'_i$,
      $Gamma tack.r (#ov($tau_i$)) <= (#ov($tau'_i$))$,
    ) $,
    $ #nrule(
      name: [Subtype-Box-Bot],
      $#jcompat($#tbox($tau$)$, $tau_#kw("b")$) quad Gamma tack.r tau <= #tbot($tau$)$,
      $Gamma tack.r #tbox($tau$) <= #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Tuple-Bot],
      $#jcompat($(#ov($tau_i$))$, $tau_#kw("b")$) quad forall i. quad Gamma tack.r tau_i <= #tbot($tau_i$)$,
      $Gamma tack.r (#ov($tau_i$)) <= #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Cons-Bot],
      $#jcompat($#tcons($#ov($tau_i$)$)$, $tau_#kw("b")$) quad forall i. quad Gamma tack.r tau_i <= #tbot($tau_i$)$,
      $Gamma tack.r #tcons($#ov($tau_i$)$) <= #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Literal-Bot],
      $jcompat(tau_"lit", tau_#kw("b"))$,
      $Gamma tack.r tau_"lit" <= #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableBorrow-Bot],
      $jcompat(#tmutb($alpha$, $tau_p$, $tau_c$), tau_#kw("b")) quad (Gamma without {alpha}) union {#ldead($alpha$)} tack.r tau_c <= tau_p$,
      $(Gamma without {alpha}) union {#ldead($alpha$)} tack.r tau_c <= #tbot($tau_c$)$,
      $Gamma tack.r #tmutb($alpha$, $tau_p$, $tau_c$) <= #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedBorrow-Bot],
      $jcompat(#stshrb($alpha$, $tau$), tau_#kw("b"))$,
      $Gamma tack.r #stshrb($alpha$, $tau$) <= #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [Subtype-Bot-Bot],
      $jcompat(tau, tau_#kw("b"))$,
      $Gamma tack.r #tbot($tau$) <= #tbot($tau_#kw("b")$)$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha$) quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tmutl($alpha$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Dead-Left],
      $Gamma tack.r #ldead($alpha$) quad Gamma tack.r tau <= tau'$,
      $Gamma tack.r #tshrl($alpha$, $tau$) <= tau'$,
    ) $,
    $ #nrule(
      name: [Subtype-MutableLoan-Right],
      $(Gamma without {alpha}) union {#ldead($alpha$)} tack.r tau <= tau'$,
      $Gamma tack.r tau <= #tmutl($alpha$, $tau'$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SharedLoan-Right],
      $Gamma tack.r tau <= tau'$,
      $Gamma tack.r tau <= #tshrl($alpha$, $tau'$)$,
    ) $,
    /*$ #nrule(
      name: [Subtype-ReservedBorrow-Bot],
      $$,
      $Gamma tack.r #tresb_old($l$, $tau$) <= #stbot$,
    ) $,*/
    $ #nrule(
      name: [Subtype-Adt],
      $forall i. quad Gamma tack.r alpha_i = beta_i quad forall j. quad Gamma tack.r tau_j equiv tau'_j$,
      $Gamma tack.r #tadt[$Tau$][$#ov($alpha$)$][$#ov($tau$)$] <= #tadt[$Tau$][$#ov($beta$)$][$#ov($tau'$)$]$,
    ) $,
    $ #nrule(
      name: [Subtype-Cons],
      $forall i. quad Gamma tack.r tau_i <= tau'_i$,
      $Gamma tack.r #tcons($#ov($tau$)$) <= #tcons($#ov($tau'$)$)$,
    ) $,
  ),
  caption: [Subtyping rules (definition)],
)
#todo[We don't need the forgettable judgement anymore! A type is forgettable if it is a subtype of bottom.]

#info[Subtyping is transitive]

#info[The subtyping rule for construtors and ADTs can be relaxed (rather than requesting equivalence, we could analyze the use of the lifetimes and request covariance or contravariance when this is enough). We keep things simple for now.]
