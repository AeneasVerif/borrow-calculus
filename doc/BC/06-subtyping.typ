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
The subtyping rules for folded ADTs compare the ADT arguments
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

#info[
SharedSubtype-MutableBorrow is subtle as the lifetime of the mutable borrow may evolve
independently of the lifetime we see through the shared view. For this reason, in the proof,
we have to remember the original lifetime that the borrow and the loan agreed on when the
borrow was created. Moreover, we do not check that the current type is a subtype of the
promised type when ending mutable borrows inside of shared borrows: this contract is
checked directly on the mutable borrow (not through the _shared view_ the shared borrow
gives us).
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
      name: [SharedSubtype-Trans],
      $#jssubtype($cal(D)$, $Delta$, $Gamma$, $tau_0$, $tau_1$)
        quad #jssubtype($cal(D)$, $Delta$, $Gamma$, $tau_1$, $tau_2$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$, $tau_0$, $tau_2$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Literal-Value],
      $$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$, $l i t$, $tau_(l i t)$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$, $tau'_"p"$, $tau_"p"$)
        quad #pwellformed($cal(D)$, $Delta$, $tau'_"p"$)$,
      $cal(D), Delta, Gamma tack.r tau_"c" ssubtype tau'_"c"$,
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
    [],
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow],
      $Gamma tack.r alpha^? <= alpha'^? quad Gamma tack.r beta^? >= beta'^?$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$, $tau_p$, $tau'_p$)
        quad #jssubtype($cal(D)$, $Delta$, $Gamma$, $tau'_f$, $tau_f$)
        quad #pwellformed($cal(D)$, $Delta$, $tau'_f$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedBorrow-Right],
      $$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?$,
      $#jcompat($cal(D)$, $tau_p$, $tau'_p$)
        quad #pwellformed($cal(D)$, $Delta$, $tau'_p$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$, $tau_c$, $tau'_c$)
        quad #jssubtype($cal(D)$, $Delta$, $Gamma$, $tau_f$, $tau'_f$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tmutl($beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-ReservedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#pwellformed($cal(D)$, $Delta$, $tau_p$)
        quad #pwellformed($cal(D)$, $Delta$, $tau_c$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$,
        $#tmutl($beta^?$, $tau_f$)$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtype-Box],
      $cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
      $cal(D), Delta, Gamma tack.r #tbox($tau$) ssubtype #tbox($tau'$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-Bot],
      $#jcompat($cal(D)$, $tau$, $tau_p$) quad #pwellformed($cal(D)$, $Delta$, $tau_p$)$,
      $cal(D), Delta, Gamma tack.r tau ssubtype #tbot($tau_p$)$,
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
    [],

    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #ov($alpha'^?_i$).#kw("length")
        quad #ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall i. quad vlftcomp(Gamma, dvariance(T_d, "lifetimes", i), alpha^?_i, alpha'^?_i)$,
      $forall j. quad
        vssubtype(cal(D), Delta, Gamma, dvariance(T_d, "typeVars", j), tau_j, tau'_j)$,
      $forall j. quad #pwellformed($cal(D)$, $Delta$, $tau'_j$)$,
      $forall j. quad #dat($T_d$, "callable", $j$) arrow.r.double
        #pcallable($cal(D)$, $Delta$, $tau_j$)
        and #pcallable($cal(D)$, $Delta$, $tau'_j$)$,
      $cal(D), Delta, Gamma tack.r #tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]
        ssubtype #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)
        quad forall j. quad #pwellformed($cal(D)$, $Delta$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma tack.r upsilon_k ssubtype upsilon'_k$,
      $cal(D), Delta, Gamma tack.r
        #tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)
        ssubtype
        #tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Cons-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $forall j. quad #dat($T_d$, "callable", $j$) arrow.r.double
        #pcallable($cal(D)$, $Delta$, $tau'_j$)
        quad forall j. quad #pwellformed($cal(D)$, $Delta$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma tack.r upsilon_k ssubtype
        #tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$,
      $cal(D), Delta, Gamma tack.r
        #tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)
        ssubtype #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-Adt-Struct],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#dfield($T_d$, "constructors").#kw("length") = 1$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $forall j. quad #dat($T_d$, "callable", $j$) arrow.r.double
        #pcallable($cal(D)$, $Delta$, $tau_j$)
        quad forall j. quad #pwellformed($cal(D)$, $Delta$, $tau_j$)
        quad forall j. quad #pwellformed($cal(D)$, $Delta$, $tau'_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $0$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma tack.r
        #tsubst($sigma$, dconsfield($T_d$, $0$, $k$)) ssubtype upsilon_k$,
      $cal(D), Delta, Gamma tack.r #tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]
        ssubtype
        #tcons($Tau$, $0$, $#ov($tau'_j$)$, $#ov($upsilon_k$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-FnPtr],
      $#pcallable($cal(D)$, $Delta$, $tau_"fn"$)$,
      $#pcallable($cal(D)$, $Delta$, $tau'_"fn"$)$,
      $#pwellformed($cal(D)$, $Delta$, $tau'_"fn"$)$,
      $gamma in.not #plfts($Gamma$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$,
      $Gamma' = #lfreshbelow($Gamma$, $gamma$)$,
      $#preplacedead($Gamma$, $gamma$, $tau_"fn"$) = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$,
      $#preplacedead($Gamma$, $gamma$, $tau'_"fn"$) = #tfnptr($n'$, $C'$, $#ov($tau'_k$)$, $tau'$)$,
      $#ov($tau_k$).#kw("length") = #ov($tau'_k$).#kw("length")$,
      $#pfreshv($n'$, $#ov($beta$)$, $#plfts($Gamma'$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$)$,
      $Gamma'' = #lextend($Gamma'$, $#ov($beta$)$, $#topen($#ov($beta$)$, $C'$)$)$,
      $delta in.not #plfts($Gamma''$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$,
      $Gamma''' = #lfreshbelow($Gamma''$, $delta$)$,
      $#ov($iota_i$).#kw("length") = n$,
      $forall i. thin #jlftlive($Gamma'''$, $iota_i$)$,
      $Gamma''' tack.r #topen($#ov($iota_i$)$, $C$)$,
      $forall k. quad #jssubtype($cal(D)$, $Delta$, $Gamma'''$,
          $#topen($#ov($beta$)$, $tau'_k$)$, $#topen($#ov($iota_i$)$, $tau_k$)$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma'''$,
          $#topen($#ov($iota_i$)$, $tau$)$, $#topen($#ov($beta$)$, $tau'$)$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$, $tau_"fn"$, $tau'_"fn"$)$,
    ) $),
    $ #nrule(
      name: [SharedSubtype-Symbolic-Elim],
      $$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$,
        $#tsymb($s$, $tau_"lit"$)$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [SharedSubtype-SymbolicSubtype],
      $#jssubtype($cal(D)$, $Delta$, $Gamma$, $tau_"lit"$, $tau'_"lit"$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$,
        $#tsymb($s$, $tau_"lit"$)$, $#tsymb($s$, $tau'_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [SharedSubtype-IfThenElse],
      $#jssubtype($cal(D)$, $Delta$, $Gamma$, $tau_0$, $tau'_0$)
        quad #jssubtype($cal(D)$, $Delta$, $Gamma$, $tau_1$, $tau'_1$)$,
      $#jssubtype($cal(D)$, $Delta$, $Gamma$,
        $#tite($s$, $tau_0$, $tau_1$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),),
  caption: [Shared subtyping rules (definition)],
)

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
      name: [Subtype-Literal-Value],
      $$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $l i t$, $tau_(l i t)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-MutableBorrow],
      $Gamma tack.r alpha^? >= beta^?$,
      $cal(D), Delta, Gamma, emptyset tack.r tau_"p" >= tau'_"p"
        quad #pwellformed($cal(D)$, $Delta$, $tau'_"p"$)$,
      $cal(D), Delta, Gamma, #plftfilter($Gamma$, $alpha^?$, $Alpha$) tack.r tau_"c" <= tau'_"c"$,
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
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedBorrow],
      $Gamma tack.r alpha^? <= alpha'^? quad Gamma tack.r beta^? >= beta'^?$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $beta^?$, $Alpha$)$,
          $tau_p$, $tau'_p$)
        quad #jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'_f$, $tau_f$)
        quad #pwellformed($cal(D)$, $Delta$, $tau'_f$)$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tresb($alpha'^?$, $tau'_p$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedBorrow-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedBorrow-Right],
      $$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedLoan],
      $Gamma tack.r alpha^? >= alpha'^? quad Gamma tack.r beta^? <= beta'^?$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $emptyset$, $tau'_p$, $tau_p$)
        quad #pwellformed($cal(D)$, $Delta$, $tau'_p$)$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $#plftfilter($Gamma$, $alpha^?$, $Alpha$)$,
          $tau_c$, $tau'_c$)
        quad #jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_f$, $tau'_f$)$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tresl($alpha'^?$, $tau'_p$, $tau'_c$, $beta'^?$, $tau'_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedLoan-Activate],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$,
        $#tmutl($beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-ReservedLoan-Dead-Right],
      $Gamma tack.r #ldead($alpha^?$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_c$, $tau_f$)$,
      $#pwellformed($cal(D)$, $Delta$, $tau_p$)
        quad #pwellformed($cal(D)$, $Delta$, $tau_c$)$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tmutl($beta^?$, $tau_f$)$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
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
      $#pwellformed($cal(D)$, $Delta$, $tau_b$)$,
      $cal(D), Delta, Gamma, Alpha tack.r tau <= #tbot($tau_b$)$,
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
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #ov($alpha'^?_i$).#kw("length")
        quad #ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")$,
      $forall i. quad vlftcomp(Gamma, dvariance(T_d, "lifetimes", i), alpha^?_i, alpha'^?_i)$,
      $forall j. quad vsubtype(cal(D), Delta, Gamma, dvariance(T_d, "typeVars", j), tau_j, tau'_j)$,
      $forall j. quad #pwellformed($cal(D)$, $Delta$, $tau'_j$)$,
      $forall j. quad #dat($T_d$, "callable", $j$) arrow.r.double
        #pcallable($cal(D)$, $Delta$, $tau_j$)
        and #pcallable($cal(D)$, $Delta$, $tau'_j$)$,
      $cal(D), Delta, Gamma, Alpha tack.r #tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]
        <= #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Cons],
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)
        quad forall j. quad #pwellformed($cal(D)$, $Delta$, $tau'_j$)$,
      $#ov($upsilon_k$).#kw("length") = #ov($upsilon'_k$).#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma, Alpha tack.r upsilon_k <= upsilon'_k$,
      $cal(D), Delta, Gamma, Alpha tack.r
        #tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)
        <=
        #tcons($Tau$, $n$, $#ov($tau'_j$)$, $#ov($upsilon'_k$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Cons-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha'^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $forall j. quad #dat($T_d$, "callable", $j$) arrow.r.double
        #pcallable($cal(D)$, $Delta$, $tau'_j$)
        quad forall j. quad #pwellformed($cal(D)$, $Delta$, $tau'_j$)$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau'_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma, Alpha tack.r upsilon_k <=
        #tsubst($sigma$, dconsfield($T_d$, $n$, $k$))$,
      $cal(D), Delta, Gamma, Alpha tack.r
        #tcons($Tau$, $n$, $#ov($tau_j$)$, $#ov($upsilon_k$)$)
        <= #tadt[$Tau$][$#ov($alpha'^?_i$)$][$#ov($tau'_j$)$]$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-Adt-Struct],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#ov($alpha^?_i$).#kw("length") = #dfield($T_d$, "lifetimes").#kw("length")$,
      $#dfield($T_d$, "constructors").#kw("length") = 1$,
      $#ov($tau_j$).#kw("length") = #ov($tau'_j$).#kw("length")
        quad forall j. quad #jcompat($cal(D)$, $tau_j$, $tau'_j$)$,
      $forall j. quad #dat($T_d$, "callable", $j$) arrow.r.double
        #pcallable($cal(D)$, $Delta$, $tau_j$)
        quad forall j. quad #pwellformed($cal(D)$, $Delta$, $tau_j$)
        quad forall j. quad #pwellformed($cal(D)$, $Delta$, $tau'_j$)$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $0$).#kw("fields").#kw("length")$,
      $forall k. quad cal(D), Delta, Gamma, Alpha tack.r
        #tsubst($sigma$, dconsfield($T_d$, $0$, $k$)) <= upsilon_k$,
      $cal(D), Delta, Gamma, Alpha tack.r #tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]
        <=
        #tcons($Tau$, $0$, $#ov($tau'_j$)$, $#ov($upsilon_k$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-FnPtr],
      $#pcallable($cal(D)$, $Delta$, $tau_"fn"$)$,
      $#pcallable($cal(D)$, $Delta$, $tau'_"fn"$)$,
      $#pwellformed($cal(D)$, $Delta$, $tau'_"fn"$)$,
      $gamma in.not #plfts($Gamma$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$,
      $Gamma' = #lfreshbelow($Gamma$, $gamma$)$,
      $#preplacedead($Gamma$, $gamma$, $tau_"fn"$) = #tfnptr($n$, $C$, $#ov($tau_k$)$, $tau$)$,
      $#preplacedead($Gamma$, $gamma$, $tau'_"fn"$) = #tfnptr($n'$, $C'$, $#ov($tau'_k$)$, $tau'$)$,
      $#ov($tau_k$).#kw("length") = #ov($tau'_k$).#kw("length")
        quad #pfreshv($n'$, $#ov($beta$)$, $#plfts($Gamma'$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$)$,
      $Gamma'' = #lextend($Gamma'$, $#ov($beta$)$, $#topen($#ov($beta$)$, $C'$)$)$,
      $delta in.not #plfts($Gamma''$) union #plfts($tau_"fn"$) union #plfts($tau'_"fn"$)$,
      $Gamma''' = #lfreshbelow($Gamma''$, $delta$)$,
      $#ov($iota_i$).#kw("length") = n$,
      $forall i. thin #jlftlive($Gamma'''$, $iota_i$)$,
      $Gamma''' tack.r #topen($#ov($iota_i$)$, $C$)$,
      $forall k. quad #jsubtype($cal(D)$, $Delta$, $Gamma'''$, $emptyset$,
          $#topen($#ov($beta$)$, $tau'_k$)$, $#topen($#ov($iota_i$)$, $tau_k$)$)$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma'''$, $emptyset$,
          $#topen($#ov($iota_i$)$, $tau$)$, $#topen($#ov($beta$)$, $tau'$)$)$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_"fn"$, $tau'_"fn"$)$,
    ) $),
    $ #nrule(
      name: [Subtype-Symbolic-Elim],
      $$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tsymb($s$, $tau_"lit"$)$, $tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Subtype-SymbolicSubtype],
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_"lit"$, $tau'_"lit"$)$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tsymb($s$, $tau_"lit"$)$, $#tsymb($s$, $tau'_"lit"$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Subtype-IfThenElse],
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_0$, $tau'_0$)
        quad #jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_1$, $tau'_1$)$,
      $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
        $#tite($s$, $tau_0$, $tau_1$)$, $#tite($s$, $tau'_0$, $tau'_1$)$)$,
    ) $),
),
  caption: [Subtyping rules (definition)],
)

*Function pointers (Subtype-FnPtr, SharedSubtype-FnPtr):*
we preserve the invariant that function pointers use callable types.
We open the bound lifetimes of the supertype with fresh lifetimes $#ov($beta$)$, and
instantiate those of the subtype with lifetimes $#ov($iota_i$)$ that need only
be live (this means
in particular that we can substitute some bound lifetimes of the subtype with,
for instance, free lifetimes - i.e., we can partially instantiate the subtype).

Note that _before_ opening the binders in function pointer types,
we replace all dead lifetimes with a fresh lifetime $gamma$ that is
shorter than all live lifetimes in the context.
The reason is that the dead lifetimes are problematic when comparing
function pointers; in particular, they allow replacing a dead, free lifetime
with a bound lifetime, like here (this leads to an unsoundness, see information
snippet below):
$
  #tfnptrnowhere($1$, ${}$, $#tshrb($emptyset$, $#tu32$)$, $#tu32$)
    lt.eq #tfnptrnowhere($1$, ${}$, $#tshrb($#lbound($0$, $0$)$, $#tu32$)$, $#tu32$)
$

The trick is to use the fact that we are allowed to use a function pointer only
if all its lifetimes are live (in practice in the proofs we need to exhibit
a lifetime $gamma$  that is used exactly for the duration of the call):
by "reviving" the dead lifetimes when subtyping two function pointers, we
can prevent the problematic subtyping from happening, while having a type
system that is sound and has the required properties (subtyping is preserved
by ending lifetimes, for instance).
Note that in the implementation for Rust we do not track the $emptyset$
lifetime (all lifetimes in the environment are always live) and replace
types that might need to use $emptyset$ with $bot$. This means that we can
resort to a more natural version of the subtyping rules that do not introduce
the $gamma$ lifetime.

#info[*Why do we need to introduce the fresh lifetime $gamma$ before opening
binders in Subtype-FnPtr and SharedSubtype-FnPtr?*

Without this, the following program is accepted and performs a
use-after-free:
```rust
fn f<'a>(p: for<'b2> fn(&'b2 u32) -> &'a u32) -> u32 {
    let x = Box::new(0);
    // x -> Box<u32>
    Let r = p(&'c *x);
    // x -> Box<shared_loan 'c u32>
    // r -> &'a u32
    // end('c):
    // x -> Box<u32>
    // r -> &'a u32
    drop(x);
    // r -> &'a u32
    *r
}

fn g<'b2>(y: &'b2 u32) -> &'b2 u32 { y }

fn main() {
    let z: u32 = 0;
    let s = &'ρ z;
    // z -> shared_loan 'ρ u32
    // s -> &'ρ u32
    let q = f<'ρ>;
    // q -> fn(for<'b2> fn(&'b2 u32) -> &'ρ u32) -> u32
    // end('ρ):
    // z -> u32
    // s -> &∅ u32
    // q -> fn(for<'b2> fn(&'b2 u32) -> &∅ u32) -> u32
    //   <= fn(for<'b2> fn(&'b2 u32) -> &'b2 u32) -> u32
    //
    // The subtyping of q uses the contravariance of the function arguments:
    //   for<'b2> fn(&'b2 u32) -> &'b2 u32  <=  for<'b2> fn(&'b2 u32) -> &∅ u32
    // which requires (output type):
    //   &β u32 <= &∅ u32

    let h = g;
    // h -> for<'b2> fn(&'b2 u32) -> &'b2 u32
    q(h);
    // calls f's body with p = g: r points into x, which is freed before *r
}
```
By introducing the lifetime $gamma$, whatever the instantiation $iota$ of `'b2`, the
subtyping requires $iota <= beta$ (input) and $gamma <= iota$ (output), while
$gamma <= beta$ does not hold (rejected).
]

#info[*Why the lifetime $delta$ in (Shared)Subtype-FnPtr?*
When designing the type system I was very careful not to put too much semantic
content in the lifetimes (which are essentially identifiers) so that we would
have flexibility with regards to the constraints they satisfy. More specifically,
with the borrow-calculus as it is today, it is always possible to _add_
lifetime constraints with `Reorg-AddConstraint`, or replace a lifetime with
another lifetime with `Reorg-CollapseLifetimes`. This flexibility is very convenient
because it opens the possibility of implementing borrow-checkers that are essentially
type-inferencers: because we don't need to guess all the constraints a lifetime
may need to satisfy at the moment we introduce it, the borrow-checker implementation
can be very close to the type system. Going further, there are examples that I don't
see how to accept without this flexibility (see the example where we join types
that are invariant in their lifetime parameter, in the intro, for which we
use `Reorg-CollapseLifetimes`).

The cost is that we currently don't have an operation for lifetime intersections,
and function pointer subtyping is where it bites us. This being said, we can probably
make our notion of lifetimes more general to support that (following what RustBelt
does, typically - our lifetimes correspond to atomic lifetimes, but our types could
manipulate intersections of atomic lifetimes instead, so that lifetime inequalities
_combine_ this notion of intersection with the lifetime
constraints carried by the lifetime context), but at the moment I don't see a strong need.
However, if we want to be complete with regards to rustc, we need to support
cases like the following one (this is inspired by comparators and
equality functions):

```rust
fn same<'a>(x: &'a u32, y: &'a u32) -> bool { x == y }
fn apply(p: fn(&u32, &u32) -> bool) -> bool { ... }
apply(same); // 'a must be shorter than two unrelated bound lifetimes
```

The problem is that in rust, `fn(&u32, &u32) -> bool` gets elaborated
to `for<'b, 'c> fn(&'b u32, &'c u32) -> bool`, which means that we need
to be able subtype `for<'a> fn(&'a u32, &'a u32) -> bool` to
`for<'b, 'c> fn(&'b u32, &'c u32) -> bool`.
Note that the type on the left binds a single lifetime, while the type on the
right has two unrelated lifetimes. Skipping the details, when doing the subtyping
we need to be able to use a lifetime that is shorter than both `'b` and `'c`: it
would be trivial if we had a notion of lifetime intersection, but we currently don't.

The trick is to allow subtyping the function pointer parameters by using another
fresh lifetime $delta$ that we assume is shorter than all the lifetimes in the
context (in a sense, it is the intersection of all the lifetimes). As far as I can
say, this is quite general (we could imagine introducing the set of lifetimes
that are shorter than all the subset of live lifetimes in the context, but I
believe that this doesn't actually allow more subtypings).
]

Subtype-MutableBorrow, Subtype-ReservedBorrow and Subtype-ReservedLoan use the
following to update the set of enclosing shared loan lifetimes:
$
  #plftfilter($Gamma$, $alpha$, $Alpha$) &::=
    {gamma | gamma in Gamma.#kw("live") and Gamma tack.r gamma <= alpha
      and exists beta in Alpha, Gamma tack.r gamma <= beta} \
  #plftfilter($Gamma$, $emptyset$, $Alpha$) &::= emptyset
$
where $alpha$, $beta$ and $gamma$ are non-empty lifetimes (the result is lifted
to a set of optional lifetimes).

#info[
Several rules like `(Shared)Subtype-MutableBorrow` have very specific well-formedness
premises (e.g., $#pwellformed($cal(D)$, $Delta$, $tau'_"p"$)$). These
premises are present only to ensure that types inside function pointers
remain callable - this is not necessarily preserved by the subtyping relation.
In practice, an implementation should always manipulate well-formed types,
but in the rules we have to make these explicit; we add exactly the premises
we need (in `Subtype-MutableBorrow`, the well-formedness of the current
type is preserved by subtyping, which goes in the right direction).

We add similar premises to `End-Bottom` for that reason (note that the End- rules
need access to the declaration context only because of this rule).
]

#info[
Subtyping implies shared subtyping: if
$#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau$, $tau'$)$ and $tau$ is
well-formed, then $#jssubtype($cal(D)$, $Delta$, $Gamma$, $tau$, $tau'$)$.
See #link("../../lean/BorrowCheck/BC/Proofs/ToShared.lean")[`Subtype.toShared`].
]

#info[
We used to have the following rule, which eliminates a conditional type, together
with a similar shared-subtyping rule (`SharedSubtype-IfThenElse-Elim`):
$ #nrule(
  name: [Subtype-IfThenElse-Elim],
  $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_0$, $tau'$)
    quad #jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$, $tau_1$, $tau'$)$,
  $#jsubtype($cal(D)$, $Delta$, $Gamma$, $Alpha$,
    $#tite($s$, $tau_0$, $tau_1$)$, $tau'$)$,
) $
We dropped both rules: they are not necessary in practice, and they made the
simulation proofs significantly more complex for technical reasons.
]

#info[
We used to have the following rules (`Subtype-MutableBorrow-Dead-Right`,
`Subtype-SharedBorrow-Dead-Right`), together with their shared-subtyping
versions (`SharedSubtype-MutableBorrow-Dead-Right`,
`SharedSubtype-SharedBorrow-Dead-Right`):
$ #nrule(
  name: [Subtype-MutableBorrow-Dead-Right],
  $Gamma tack.r #ldead($alpha^?$)$,
  $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $tau_0$)$,
  $#jcompat($cal(D)$, $tau_p$, $tau_c$)$,
  $#jcompat($cal(D)$, $tau_0$, $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
  $cal(D), Delta, Gamma, Alpha tack.r tau_0 <= #tmutb($alpha^?$, $tau_p$, $tau_c$)$,
) $
$ #nrule(
  name: [Subtype-SharedBorrow-Dead-Right],
  $Gamma tack.r #ldead($alpha^?$)$,
  $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("false")$, $tau_0$)$,
  $#jcompat($cal(D)$, $tau_0$, $#tshrb($alpha^?$, $tau$)$)$,
  $cal(D), Delta, Gamma, Alpha tack.r tau_0 <= #tshrb($alpha^?$, $tau$)$,
) $
We needed them to replace dead borrows with $bot$ in _promised_ types
in strong-endability (so that we could get rid of the $emptyset$ lifetime):
subtyping in promised types is indeed contravariant, meaning we have to go
from the right to the left.

We removed them because they are incompatible with function pointers.
Example:

```rust
fn f<'a>(p : &'a mut &'a u32, x : &'a u32) { *p = x }

let h : fn(&'a mut &'a u32, &'a u32) = f<'a>;
end('a);
// h -> fn(&'empty mut &'empty u32, &'empty u32)
//
// Importantly, the borrow inside the mutable borrow is stuck at lifetime
// empty (because mutable borrows are invariant) and it must stay so:
// in particular we must preserve the fact that the shared borrow `x` must
// outlive the lifetime of the inner borrow of `p` (otherwise `*p = x`
// is not legal).
//
// But if we allow subtyping `&empty mut` as `bot` and back, we can,
// leveraging the contravariance of function inputs, forget that fact
// and subtype h to (where 'b is some live lifetime):
// h -> fn(&'empty mut &'empty u32, &'empty u32)
//   <= fn(bot(&'empty mut &'empty u32), &'empty u32)
//   <= fn(&'c mut &'b u32, &'d u32)
//
// And now we've lost the link between `p` and `x`: we can now trigger a
// use after free by calling h.
```

However, `Subtype-ReservedBorrow-Right` and `Subtype-ReservedLoan-Dead-Right`,
which we introduced for the same purpose, are valid in the presence of function
pointers.
] <info-dead-right>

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
a mutable borrow or a box (we need it for loans: a loan is forgettable
only if it appears inside a mutable borrow or a box).

A mutable borrow is forgettable when:
- in the future, when the borrow's lifetime is killed, the current type is
  a subtype of its promised type
- its current type is itself forgettable (at $#kw("inside") = #kw("true")$).

A box is forgettable when its inner type is forgettable at
$#kw("inside") = #kw("true")$. The reason is that forgetting a box does not
deallocate it (it leaks it): the box is thus allowed to contain outer borrows;
in contrast, #box[Eval-Free] separately requires
its inner type to be forgettable at $#kw("inside") = #kw("false")$.
A loan is forgettable when it is inside a mutable borrow or a box, or its lifetime is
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
      $#jtyforget($Delta$, $a$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $a$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Box],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("true")$, $tau$)$,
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
      name: [Forgettable-FnPtr],
      $$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tfnptr($n$, $C$, $#ov($tau$)$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-Tuple],
      $forall i. quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_i$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $(#ov($tau_i$))$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-MutableLoan],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)
        quad #kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutl($beta^?$, $tau$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-SharedLoan],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau$)$,
      $#kw("inside") = #kw("true") or Gamma tack.r #ldead($beta^?$)
        or (exists gamma^? in Alpha, Gamma tack.r beta^? <= gamma^?)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tshrl($beta^?$, $tau$)$)$,
    ) $),

    $ #nrule(
      name: [Forgettable-MutableBorrow],
      $cal(D), Delta, #lkill($Gamma$, $beta^?$), emptyset tack.r tau_c <= tau_p
        quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("true")$,
          $tau_c$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_p$, $tau_c$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-ReservedBorrow],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($beta^?$, $tau_f$, $tau_p$)$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tresb($alpha^?$, $tau_p$, $beta^?$, $tau_f$)$)$,
    ) $,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-ReservedLoan],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tmutb($alpha^?$, $tau_p$, $tau_c$)$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$,
        $Alpha$, $#kw("inside")$, $#tmutl($beta^?$, $tau_f$)$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tresl($alpha^?$, $tau_p$, $tau_c$, $beta^?$, $tau_f$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Adt],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $#padtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?$)$)$,
      $forall j. quad #dat($T_d$, "forget", $j$) arrow.r.double
        #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$,
          $#kw("false")$, $tau_j$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tadt[$Tau$][$#ov($alpha^?$)$][$#ov($tau_j$)$]$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Cons],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "typeVars").#kw("length") = #ov($tau$).#kw("length")$,
      $n < #dfield($T_d$, "constructors").#kw("length")$,
      $#ov($upsilon_k$).#kw("length") = #dcons($T_d$, $n$).#kw("fields").#kw("length")$,
      $forall k. quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $upsilon_k$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tcons($Tau$, $n$, $#ov($tau$)$, $#ov($upsilon_k$)$)$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Forgettable-Struct],
      $#dlookup($cal(D)$, $Tau$) = T_d$,
      $#dfield($T_d$, "lifetimes").#kw("length") = #ov($alpha^?_i$).#kw("length")
        quad #dfield($T_d$, "typeVars").#kw("length") = #ov($tau_j$).#kw("length")$,
      $#dfield($T_d$, "constructors").#kw("length") = 1$,
      $sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha^?_i,
        #dat($T_d$, "typeVars", $j$) |-> tau_j}$,
      $forall k. quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        tsubst($sigma$, dconsfield($T_d$, $0$, $k$)))$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tadt[$Tau$][$#ov($alpha^?_i$)$][$#ov($tau_j$)$]$)$,
    ) $),
    $ #nrule(
      name: [Forgettable-Symbolic],
      $$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tsymb($s$, $tau_"lit"$)$)$,
    ) $,
    $ #nrule(
      name: [Forgettable-IfThenElse],
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_0$)
        quad #jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$, $tau_1$)$,
      $#jforgetbc($cal(D)$, $Delta$, $Gamma$, $Alpha$, $#kw("inside")$,
        $#tite($s$, $tau_0$, $tau_1$)$)$,
    ) $,),
  caption: [Forgettable rules (definition)],
)

where $#box[#raw("adt_lft_forgettable")]$ checks that the ambient lifetime context
entails every lifetime constraint declared by the ADT --- not necessarily at the
instantiated lifetime arguments themselves, but at arguments they may first be
weakened to along the declared variances (essentially we allow leveraging this:
$tau <= bot <-> exists tau', tau <= tau' and tau' <= bot$):
$
&#padtlftforgettable($cal(D)$, $Gamma$, $Tau$, $#ov($alpha^?_i$)$) ::= \
&quad exists T_d. thin #dlookup($cal(D)$, $Tau$) = T_d and \
&quad exists #ov($alpha'^?_i$). thin #ov($alpha^?_i$).#kw("length") = #ov($alpha'^?_i$).#kw("length") and\
&quad quad (forall i. thin #vlftcomp($Gamma$, dlftvariance($T_d$, $i$), $alpha^?_i$, $alpha'^?_i$)) and \
&quad quad #kw("let") thin sigma = {#dat($T_d$, "lifetimes", $i$) |-> alpha'^?_i} thin #kw("in") \
&quad quad forall (beta <= gamma) in #dfield($T_d$, "lifetimeConstraints"),
  thin Gamma tack.r sigma(beta) <= sigma(gamma)
$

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
