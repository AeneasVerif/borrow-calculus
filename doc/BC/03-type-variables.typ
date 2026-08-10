#import "../helpers.typ": *
== Type variables

A *type-variable context* $Delta$ contains a set of declared type-variable
names and a set of constraints:
$
  Delta = (Delta.#kw("names"), Delta.#kw("constraints")) \
  delta ::= a : #kw("Copy") | a : #kw("Move") | a : #kw("Forget").
$

The empty type-variable context, written $emptyset$, has no names and no
constraints.

The constraint judgements are defined by membership:

#figure(
  grid(
    columns: 3,
    column-gutter: 1.5em,
    row-gutter: 1.5em,
    $ #nrule(
      name: [TyVar-Copy],
      $(a : #kw("Copy")) in Delta.#kw("constraints")$,
      $#jtycopy($Delta$, $a$)$,
    ) $,
    $ #nrule(
      name: [TyVar-Move],
      $(a : #kw("Move")) in Delta.#kw("constraints")$,
      $#jtymove($Delta$, $a$)$,
    ) $,
    $ #nrule(
      name: [TyVar-Forget],
      $(a : #kw("Forget")) in Delta.#kw("constraints")$,
      $#jtyforget($Delta$, $a$)$,
    ) $,
  ),
  caption: [Type-variable constraint rules],
)

*Definition ($#box[#raw("has_no_variable")]$):*
The predicate recursively checks that a BC type is concrete. Unlike the
lifetime-oriented predicates, it also checks the type annotation stored in
$bot$:
$
&#phasnovar($tau_"lit"$) = #kw("true") \
&#phasnovar($a$) = #kw("false") \
&#phasnovar($(#ov($tau_i$))$)
  = forall i. thin #phasnovar($tau_i$) \
&#phasnovar($#tmutb($alpha^?$, $tau_p$, $tau_c$)$)
  = #phasnovar($tau_p$) and #phasnovar($tau_c$) \
&#phasnovar($#tshrb($alpha^?$, $tau$)$)
  = #phasnovar($tau$) \
&#phasnovar($#tresb_old($ell$, $tau$)$)
  = #phasnovar($tau$) \
&#phasnovar($#tmutl($alpha^?$, $tau$)$)
  = #phasnovar($tau$) \
&#phasnovar($#tshrl($alpha^?$, $tau$)$)
  = #phasnovar($tau$) \
&#phasnovar($#tshrresl($alpha$, $tau$)$)
  = #phasnovar($tau$) \
&#phasnovar($#tbox($tau$)$)
  = #phasnovar($tau$) \
&#phasnovar($#tadt[$Tau$][$#ov($alpha$)$][$#ov($tau_i$)$]$)
  = forall i. thin #phasnovar($tau_i$) \
&#phasnovar($#tcons($#ov($tau_i$)$)$)
  = forall i. thin #phasnovar($tau_i$) \
&#phasnovar($#tbot($tau$)$)
  = #phasnovar($tau$).
$
