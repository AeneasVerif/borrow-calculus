#import "../helpers.typ": *
== Operand

// TODO (done): define a copyable predicate (about types). Use a set of rules in a figure.
// Are copyable: literals, shared borrows, tuples of copyable types, copyable ADTs.
// An ADT is copyable if the type declaration has the copy modifier in front of it
// (update the grammar to add the possibility of adding the `copy` modifier — introduce mcopy for that).

// TODO (done): define the evaluation rules for the operands.
// Judgement shape: Ω, Γ ⊢ op ⇓ τ, Ω', Γ'
// - move p: read place p with capability mut → path π, read Ω at π → τ,
//   no bottom/loan/reserved borrow in τ, write bottom at π → Ω'
// - copy: read place p with capability immut → path π, read Ω at π → τ, τ is copyable
// - literal: evaluate to the literal's type, preserving Ω and Γ
// - ADT constructor: evaluate operands one by one, threading Ω and Γ
// - tuple: similar to ADT constructor

We define the evaluation of operands with the judgement $#jeval($Gamma$, $Omega$, $o p$, $tau$, $Gamma'$, $Omega'$)$: operand $o p$ in environment $Omega$ and lifetime context $Gamma$ evaluates to type $tau$, producing the new environment $Omega'$ and lifetime context $Gamma'$.

This requires a predicate on types to determine whether they are copyable.

=== Copyable types

#todo[remove the ADT case, remove the copy modifier from type declarations (this takes us into trait territory, we don't want that)]

We define the $#pcopy($tau$)$ predicate for _copyable_ types.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [Copy-Literal],
      $$,
      $#pcopy($tau_"lit"$)$,
    ) $,
    $ #nrule(
      name: [Copy-SharedBorrow],
      $$,
      $#pcopy($#tshrb($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #pcopy($tau_i$)$,
      $#pcopy($(#ov($tau$))$)$,
    ) $,
    $ #nrule(
      name: [Copy-Adt],
      $#kw("copy") #kw("type") T ... in cal(C) quad forall i. quad #pcopy($tau_i$)$,
      $#pcopy($#tadt[$T$][$#ov($alpha$)$][$#ov($tau$)$]$)$,
    ) $,
  ),
  caption: [Copyable types],
)

where $tau_"lit"$ ranges over literal types (#kw("bool"), #kw("i32"), #kw("u32"), ...).

=== Moveable and Assignable
// DONE: Define a moveable predicate. A value can be moved if it does not contain "outer loans" in the following sense:
// - forall pi, if tau[pi] is a loan, then there exists a strict prefix pi' of pi s.t.: tau[pi] is a borrow or a box.
//   This means that a value can be moved if loans only appear behind a pointer indirection.
//   Add a comment stating that to properly handle ADTs we will need information about the way they use their signature (in particular, is a type parameter used behind a box/borrow) but for now we don't do it for the purpose of simplicity.
// DONE: define an assignable predicate. A value tau can be assigned to (i.e., overwritten) if it satisfies assignable(tau). The definition:
// - forall pi, if tau[pi] is a loan, then there exists a strict prefix pi' of pi s.t.: tau[pi] is a borrow
//   We need something stronger than moveable because intuitively if we overwrite a box we are allowed to drop it, meaning if this box contains a loan we need to end it first. Add a big red box saying that we will actually need to adjust that depending on how we handle the semantics of drops in the future.

// DONE: the formal definition of "pi' is strict prefix of pi" is: exists pi'', pi'' <> [] /\ pi = pi' ++ pi''
// DONE: introduce a predicate is_borrow: is_borrow(tau) <-> tau = mut_borrow ... \/ tau = shared_borrow ...
// DONE: similarly, introduce a predicate is_box
// DONE: use these predicates in the definitions below

*Definition (strict prefix):* $#pstrict_prefix($pi'$, $pi$) ::= exists pi'', pi'' eq.not #pempty and pi = pi' #pconcat pi''$.

*Definition ($#box[#raw("is_loan")]$):* $#pisloan($tau$) ::= exists alpha, tau', tau = #tmutl($alpha$, $tau'$) or tau = #tshrl($alpha$, $tau'$)$.

*Definition ($#box[#raw("is_borrow")]$):* $#pisborrow($tau$) ::= exists alpha, tau', tau = #stmutb($alpha$, $tau'$) or tau = #tshrb($alpha$, $tau'$) or tau = #tresb($alpha$, $tau'$)$.

*Definition ($#box[#raw("is_box")]$):* $#pisbox($tau$) ::= exists tau', tau = #tbox($tau'$)$.

*Definition (moveable):* $#pmoveable($tau$) ::= forall pi, #pisloan($tau[pi]$) arrow.r.double exists pi', #pstrict_prefix($pi'$, $pi$) and (#pisborrow($tau[pi']$) or #pisbox($tau[pi']$))$.

A type is moveable if all loans appear behind a pointer indirection (a borrow or a box).

Note: to properly handle ADTs, we would need information about the way they use their type parameters (in particular, whether a type parameter is used behind a box or borrow). For simplicity, we do not model this here.

*Definition (assignable):* $#passignable($tau$) ::= forall pi, #pisloan($tau[pi]$) arrow.r.double exists pi', #pstrict_prefix($pi'$, $pi$) and #pisborrow($tau[pi']$)$.

A type is assignable (i.e., can be overwritten) if all loans appear behind a borrow (not a box). This is stronger than moveable because overwriting a box entails dropping it, which would require ending any loan inside.

#warning[The assignable predicate will need to be adjusted depending on how we handle the semantics of drops in the future.]

=== Operand evaluation rules

// DONE: similarly to the rules about evaluating borrows, we want several rules for the move:
// - one general rule that only requires that the value is moveable
// - a more precise rule for the move actually used by rustc that also requires the value to not contain bottom
// - put the general rule in the main figure
// - add another figure for the derived rules where you put the more precise rule.

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Move-General],
      $#jaccess($Omega$, $p$, $#kmut$, $tau$, $pi$) quad #pmoveable($tau$)$,
      $#jwrite($Omega$, $pi$, $bot$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#emove($p$)$, $tau$, $Gamma$, $Omega'$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Copy],
      $#jaccess($Omega$, $p$, $#kimmut$, $tau$, $pi$) quad #pcopy($tau$)$,
      $#jeval($Gamma$, $Omega$, $#ecopy($p$)$, $tau$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Literal],
      $$,
      $#jeval($Gamma$, $Omega$, $l i t$, $tau_(l i t)$, $Gamma$, $Omega$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Cons],
      $forall i. quad #jeval($Gamma_(i-1)$, $Omega_(i-1)$, $o p_i$, $tau_i$, $Gamma_i$, $Omega_i$)$,
      $#jeval($Gamma_0$, $Omega_0$, $C(o p_1, ..., o p_n)$, $#tcons($tau_1, ..., tau_n$)$, $Gamma_n$, $Omega_n$)$,
    ) $),
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Tuple],
      $forall i. quad #jeval($Gamma_(i-1)$, $Omega_(i-1)$, $o p_i$, $tau_i$, $Gamma_i$, $Omega_i$)$,
      $#jeval($Gamma_0$, $Omega_0$, $(o p_1, ..., o p_n)$, $(tau_1, ..., tau_n)$, $Gamma_n$, $Omega_n$)$,
    ) $),
  ),
  caption: [Operand evaluation rules],
) <fig-operand-eval>

#v(1em)

#figure(
  grid(
    columns: 2,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    grid.cell(colspan: 2,
    $ #nrule(
      name: [Op-Move],
      $#jaccess($Omega$, $p$, $#kmut$, $tau$, $pi$)$,
      $#kw("no") bot, #kw("loan"), #kw("reserved borrow") in tau$,
      $#jwrite($Omega$, $pi$, $bot$, $Omega'$)$,
      $#jeval($Gamma$, $Omega$, $#emove($p$)$, $tau$, $Gamma$, $Omega'$)$,
    ) $),
  ),
  caption: [Derived operand evaluation rules],
) <fig-operand-derived>

*Remark:* similarly to the borrowing rules, we provide two sets of rules for moving values. The general rule (Op-Move-General in @fig-operand-eval) only requires that the type is moveable. The derived rule (Op-Move in @fig-operand-derived) additionally requires the absence of $bot$, loans, and reserved borrows — this matches rustc's current behavior. We allow moving values from under mutable borrows: in order to make this sound we borrow-check the unwind paths.

