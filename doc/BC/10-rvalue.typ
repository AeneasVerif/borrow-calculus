#import "../helpers.typ": *
== Rvalue

The evaluation of rvalues uses the same judgement as operands: $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $r v$, $tau$, $Omega'$)$.
Note that operands are also rvalues: there is therefore no rule to state here.
We only show an excerpt of the rules for unary and binary operations.

*Definition (instantiated signature):* given a function $f$ with
$#dlookup($cal(D)$, $f$) = f_d$ and $#dfield($f_d$, "inputs") = #ov($(x_k, tau_k)$)$,
and arguments $#ov($alpha^?_i$)$ and $#ov($tau'_j$)$ of the proper lengths, we
write $#tfnsig($cal(D)$, $f$, $#ov($alpha^?_i$)$, $#ov($tau'_j$)$)$ for the signature of
$f$ instantiated with these arguments. It gathers the type of a pointer to $f$
instantiated with these arguments, and the instantiated lifetime constraints of $f$.
Writing $sigma = {#dat($f_d$, "lifetimes", $i$) |-> alpha^?_i,
#dat($f_d$, "typeVars", $j$) |-> tau'_j}$ for the substitution of the parameters of $f_d$
by the lifetime and type arguments, we define:
$
  #dfield($#tfnsig($cal(D)$, $f$, $#ov($alpha^?_i$)$, $#ov($tau'_j$)$)$, "type") &::=
    #tfnptr($#ov($#tsubst($sigma$, $tau_k$)$)$, $#tsubst($sigma$, $#dfield($f_d$, "output")$)$) \
  #dfield($#tfnsig($cal(D)$, $f$, $#ov($alpha^?_i$)$, $#ov($tau'_j$)$)$, "constraints") &::=
    {#tsubst($sigma$, $alpha$) <= #tsubst($sigma$, $beta$) |
      (alpha <= beta) in #dfield($f_d$, "lifetimeConstraints")}
$
Given a set of constraints $C$ between optional lifetimes, we write
$Gamma tack.r C$ when $Gamma tack.r alpha^? <= beta^?$ for every
$(alpha^? <= beta^?) in C$.

*Definition (all valid):* $#jallvalid($Gamma$, $tau$)$ means that all the lifetimes used
in $tau$ are valid according to $Gamma$; see @sec-all-live for the defining clauses.

#figure(
  grid(
    columns: 2,
    column-gutter: 0em,
    row-gutter: 2em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-MutableBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau_c$, $pi$)$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$) quad #jallvalid($Gamma$, $tau_p$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jwrite($Omega$, $pi$, $#tmutl[$alpha$][$tau_p$]$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#embrw($p$)$, $#tmutb[$beta$][$tau_p$][$tau_c$]$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-ReservedBorrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kmut$, $tau_c$, $pi$)$,
      $Gamma tack.r alpha quad Gamma tack.r beta quad Gamma tack.r alpha <= beta$,
      $#jcompat($cal(D)$, $tau_p$, $tau_c$)
        quad #jcompat($cal(D)$, $tau_p$, $tau_f$)$,
      $#jallvalid($Gamma$, $tau_p$) quad #jallvalid($Gamma$, $tau_f$)$,
      $#jwrite($Omega$, $pi$,
        $#tresl($alpha$, $tau_p$, $tau_c$, $beta$, $tau_f$)$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#tpbrw($p$)$,
        $#tresb($alpha$, $tau_p$, $beta$, $tau_f$)$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Fresh],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$, $tau$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $cal(D), Delta, Gamma tack.r tau ssubtype tau_c quad #jallvalid($Gamma$, $tau_c$)$,
      $#jwrite($Omega$, $pi$, $#tshrl[$alpha$][$tau$]$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($p$)$, $#tshrb[$beta$][$tau_c$]$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Borrow],
      $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
          $#tshrb($alpha$, $tau_l$)$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplacetyg($Gamma$, $tau_l$, $P$, $#kderef($beta$)$, $tau$, $pi'$)$,
      $cal(D), Delta, Gamma tack.r tau ssubtype tau_c quad #jallvalid($Gamma$, $tau_c$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat [*] pconcat P)$)$, $#tshrb[$beta$][$tau_c$]$, $Omega$)$,
    ) $),
      grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-SharedBorrow-Loan],
      $#jplaceg($Gamma$, $Omega$, $p$, $#knoshrderef$,
          $#tshrl($alpha$, $tau_l$)$, $pi$)$,
      $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
      $#jplacetyg($Gamma$, $tau_l$, $P$, $#kderef($beta$)$, $tau$, $pi'$)$,
      $cal(D), Delta, Gamma tack.r tau ssubtype tau_c quad #jallvalid($Gamma$, $tau_c$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$, $#tshrb[$beta$][$tau_c$]$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Rv-FnPtr],
      $#dlookup($cal(D)$, $f$) = f_d
        quad #ov($alpha_i$).#kw("length") = #dfield($f_d$, "lifetimes").#kw("length")
        quad #ov($tau_j$).#kw("length") = #dfield($f_d$, "typeVars").#kw("length")$,
      $s = #tfnsig($cal(D)$, $f$, $#ov($alpha_i$)$, $#ov($tau_j$)$)
        quad tau_"fn" = #dfield($s$, "type")$,
      $forall i, thin #jlftlive($Gamma$, $alpha_i$)
        quad forall j, thin #jalllive($Gamma$, $tau_j$)
        quad forall j, thin #pwellformed($cal(D)$, $Delta$, $tau_j$)$,
      $Gamma tack.r #dfield($s$, "constraints")$,
      $forall j, thin #dat($f_d$, "move", $j$) arrow.r.double
        #pmoveable($cal(D)$, $Delta$, $tau_j$)
        quad forall j, thin #dat($f_d$, "forget", $j$) arrow.r.double
        #jforgetbc($cal(D)$, $Delta$, $Gamma$, $emptyset$, $#kw("false")$, $tau_j$)$,
      $forall j, thin #dat($f_d$, "callable", $j$) arrow.r.double
        #pcallable($cal(D)$, $Delta$, $Gamma$, $tau_j$)$,
      $#pcallable($cal(D)$, $Delta$, $Gamma$, $tau_"fn"$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$,
        $#efnptr($f$, $#ov($alpha_i$)$, $#ov($tau_j$)$)$, $tau_"fn"$, $Omega$)$,
    ) $),
    $ #nrule(
      name: [Rv-BoolNeg],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $sans("bool")$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $!o p$, $sans("bool")$, $Omega'$)$,
    ) $,
    $ #nrule(
      name: [Rv-U32Add],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1$, $sans("u32")$, $Omega_1$) quad #jeval($cal(D)$, $Delta$, $Gamma$, $Omega_1$, $o p_2$, $sans("u32")$, $Omega_2$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p_1 + o p_2$, $sans("u32")$, $Omega_2$)$,
    ) $,
    $ #nrule(
      name: [Rv-New],
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $o p$, $tau$, $Omega'$)$,
      $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#enew($o p$)$, $#tbox($tau$)$, $Omega'$)$,
    ) $,
    $... #text("(remaining unops, binops, etc.)")$
  ),
  caption: [Rvalue evaluation rules],
) <fig-rvalue-eval>

Creating a function pointer (#link(<fig-rvalue-eval>)[_Rv-FnPtr_]) requires the
same conditions as calling the function (_Eval-Call_, @sec-statements), except
that the input and output types must be `Callable`.

#info[
We used to allow creating shared reborrows from shared loans hidden inside shared borrows.
In such setting, a longer lifetime for a shared loan in a shared borrow implies
that we can do more things (we can create longer reborrows), so in the subtyping
relation we have to _shorten_ lifetimes when subtyping the types accessible behind
shared borrows. We dropped that because of ADTs: the rules about ADTs are a bit heavy
if we allow that, because we need to take into account regular subtyping and shared
subtyping, making reasoning about the ADT parameters and their variance overly complex
for not much expressiveness gain.

The rules were as follows (the important difference is that, as stated above, shared
subtyping of shared loans required _shortening_ the loans):

#grid(
  columns: 2,
  column-gutter: 1.5em,
  row-gutter: 1.5em,
  $ #nrule(
    name: [SharedSubtype-SharedLoan],
    $Gamma tack.r alpha^? >= beta^? quad cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
    $cal(D), Delta, Gamma tack.r #tshrl($alpha^?$, $tau$) ssubtype #tshrl($beta^?$, $tau'$)$,
  ) $,
  $ #nrule(
    name: [SharedSubtype-SharedLoan-Dead-Right],
    $Gamma tack.r #ldead($alpha^?$) quad cal(D), Delta, Gamma tack.r tau ssubtype tau'$,
    $cal(D), Delta, Gamma tack.r tau ssubtype #tshrl($alpha^?$, $tau'$)$,
  ) $,
  grid.cell(colspan: 2,
  $ #nrule(
    name: [Rv-SharedBorrow-Loan],
    $#jplaceg($Gamma$, $Omega$, $p$, $#kimmut$,
        $#tshrl($alpha$, $tau_l$)$, $pi$)$,
    $Gamma tack.r beta quad Gamma tack.r alpha >= beta$,
    $#jplacetyg($Gamma$, $tau_l$, $P$, $#kderef($beta$)$, $tau$, $pi'$)$,
    $cal(D), Delta, Gamma tack.r tau ssubtype tau_c quad #jallvalid($Gamma$, $tau_c$)$,
    $#jeval($cal(D)$, $Delta$, $Gamma$, $Omega$, $#ebrw($(p pconcat P)$)$, $#tshrb[$beta$][$tau_c$]$, $Omega$)$,
  ) $),
)

We could use the rules to do the following:
```rust
let x = (0, 1);
let p0 = &x.0;
let p1 = &x;
// x  -> shared_loan beta (shared_loan alpha u32, u32)
// p0 -> &alpha u32
// p1 -> &beta (shared_loan alpha u32, u32)
let p2 = &x.0; // we can use the loan lifetime (alpha)
// p2 -> &alpha u32
let p3 = &x.0; // we can also use the borrow lifetime (beta)
// p3 -> &beta u32
```

The problem with ADTs is as follows:
```rust
struct A<'a>(shared_loan 'a u32);
```
The invariant about the concrete values specifies that all field values
must be `<=` the expected type. This means that `A` should contain a value
that is shared for `'b <= 'a`. But if we have a shared borrow of `A`,
we expect the fields of `A` to be `<=^&` the expected field types.
This means that if we want ADTs to be usable with shared borrows, we need
their field values to be both `<=` and `<=^&` the expected field types.
The consequence is that under the older rules, we would need all lifetimes
used for shared loans inside ADTs to be invariant, which is a bit restrictive.
I decided to relax the ADT subtyping rules in exchange of restricting the
creation of shared reborrows - the former seems more useful.
]
