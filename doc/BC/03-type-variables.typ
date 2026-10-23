#import "../helpers.typ": *
== Type variables <sec-type-variables>

A type-variable context $Delta$ contains a set of type variable
names and a set of constraints:
$
  Delta = { #kw("names") ; #kw("constraints") } \
  delta ::= a : #kw("Copy") | a : #kw("Move") | a : #kw("Forget").
$

The constraint $a : #kw("Forget")$ requires the type variable to be forgettable
(with $#kw("inside") = #kw("false")$) (see @sec-subtyping).

We note use notation $emptyset$ for the empty type-variable context (no
variables and no constraints).

We define the copyable, moveable, and forgettable judgements for type variables as follows:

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
