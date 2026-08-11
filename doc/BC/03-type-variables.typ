#import "../helpers.typ": *
== Type variables <sec-type-variables>

A *type-variable context* $Delta$ contains a set of declared type-variable
names and a set of constraints:
$
  Delta = { #kw("names") ; #kw("constraints") } \
  delta ::= a : #kw("Copy") | a : #kw("Move") | a : #kw("Forget")_#kw("inside").
$

The forgettability constraint is indexed by a boolean $#kw("inside")$: a type
variable may be forgettable only when it appears behind an indirection (see the
forgettable judgement in @sec-subtyping). The constraint
$a : #kw("Forget")_#kw("false")$ is therefore stronger than
$a : #kw("Forget")_#kw("true")$.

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
      $(a : #kw("Forget")_#kw("inside")) in Delta.#kw("constraints")$,
      $#jtyforget($Delta$, $a$, $#kw("inside")$)$,
    ) $,
  ),
  caption: [Type-variable constraint rules],
)
