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
