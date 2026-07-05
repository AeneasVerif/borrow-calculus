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
    columns: 3,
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
      $#pcopy($#stshrb($alpha$, $tau$)$)$,
    ) $,
    $ #nrule(
      name: [Copy-Tuple],
      $forall i. quad #pcopy($tau_i$)$,
      $#pcopy($(#ov($tau$))$)$,
    ) $,
  ),
  caption: [Copyable types],
)

where $tau_"lit"$ ranges over literal types (#kw("bool"), #kw("i32"), #kw("u32"), ...).

=== Moveable and Assignable

A type is *moveable* (i.e., we can evaluate $#move tau$) if all loans appear behind a pointer indirection (a borrow _or_ a box).

A type is *assignable* (i.e., can be overwritten) if all loans appear behind a borrow (a box is not enough). This is stronger than moveable because overwriting a box entails dropping it, which would require ending any loan inside.

#todo[Make sure this is consistent with promised and current values]

#todo[better to define these as plain functions rather than predicates that use paths]

*Definition (strict prefix):* $#pstrict_prefix($pi'$, $pi$) ::= exists pi'', pi'' eq.not #pempty and pi = pi' #pconcat pi''$.

*Definition ($#box[#raw("is_loan")]$):* $#pisloan($tau$) ::= exists alpha, tau', tau = #tmutl($alpha$, $tau'$) or tau = #tshrl($alpha$, $tau'$)$.

*Definition ($#box[#raw("is_borrow")]$):* $#pisborrow($tau$) ::= exists alpha, tau', tau = #stmutb($alpha$, $tau'$) or tau = #stshrb($alpha$, $tau'$) or tau = #tresb($alpha$, $tau'$)$.

*Definition ($#box[#raw("is_box")]$):* $#pisbox($tau$) ::= exists tau', tau = #tbox($tau'$)$.

*Definition (moveable):* $#pmoveable($tau$) ::= forall pi, #pisloan($tau[pi]$) arrow.r.double exists pi', #pstrict_prefix($pi'$, $pi$) and (#pisborrow($tau[pi']$) or #pisbox($tau[pi']$))$.

#todo[moveable for ADTs should require that all type parameters are moveable. We also need well-formedness constraints for ADTs (for self-referential types: all loans appear behind indirections).]

#remark[Properly handling ADTs would require information about the way they use their type parameters (in particular, whether a type parameter is used behind a box or borrow). For simplicity, we do not model this here.]

*Definition (assignable):* $#passignable($tau$) ::= forall pi, #pisloan($tau[pi]$) arrow.r.double exists pi', #pstrict_prefix($pi'$, $pi$) and #pisborrow($tau[pi']$)$.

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

