#import "../helpers.typ": *
= Function declarations <sec-function-declarations>

We define a function declaration as follows:

A function declaration binds a list of lifetimes and a list of type variables,
declares its input variables with their types and its output type, and gives its
body as a block, preceded by the declaration of the local variables. It is
followed by a #kw("where") block gathering the _moveability_ and
_forgettability_ clauses of its type parameters together with its lifetime
constraints.

$
  #kw("fn") thin f chevron.l #ov($alpha$), #ov($a$) chevron.r
    (#ov($x$)_#kw("arg") : #ov($tau$)) &arrow.r tau_#kw("out")
    thin { #kw("let") (#ov($x$)_#kw("local") : #ov($tau$)); thin #sblock } \
  #kw("where") quad
    & #ov($#kw("move_clause")$) \
    & #ov($#kw("forget_clause")$) \
    & #ov($#kw("lifetime_constraint")$)
$

where:
- $#ov($alpha$)$: bound lifetime variables (can't be $emptyset$)
- $#ov($a$)$: bound type variables
- $#ov($x$)_#kw("arg")$: inputs
- $tau_#kw("out")$: output type
- $#ov($x$)_#kw("local")$: local variables (excluding the special #xout variable
  that is reserved for the output value)

The moveability and forgettability clauses, and the lifetime constraints, are
the same as for type declarations (@sec-type-declarations):
$
  #kw("move_clause") ::=& a : #kw("Move") | a : emptyset && "moveability clause" \
  #kw("forget_clause") ::=& a : #kw("Forget")_#kw("inside") | a : emptyset
    && "forgettability clause" \
  #kw("lifetime_constraint") ::=& alpha <= beta &&
$

They must be discharged upon calling a function (#link(<sec-statements>)[_Eval-Call_]).

The output variable of a function is a distinguished variable named #xout: this variable
must be assigned before reaching a $#ereturn$. It is not part of $#dfield($f_d$, "locals")$.

We write $#dlookup($cal(D)$, $f$)$ for the lookup of the declaration of $f$ in
$cal(D)$. Given a function declaration $f_d$ we write:
- $#dfield($f_d$, "lifetimes")$: the lifetimes bound by $f_d$;
- $#dfield($f_d$, "typeVars")$: the type variables bound by $f_d$;
- $#dfield($f_d$, "inputs")$: its input variables, a list of pairs of an input
  name and a type; $#dat($f_d$, "inputs", $k$)$ is its $k$-th input;
- $#dfield($f_d$, "output")$: its output type;
- $#dfield($f_d$, "locals")$: its local variables, a list of pairs of a name and
  a type (it does not include the special output variable #xout);
- $#dfield($f_d$, "body")$: its body, a block;
- $#dfield($f_d$, "move")$: its moveability clauses, with
  $#dat($f_d$, "move", $j$)$ the boolean stating whether the type parameter of
  index $j$ must be moveable;
- $#dfield($f_d$, "forget")$: its forgettability clauses, with
  $#dat($f_d$, "forget", $j$)$ the optional $#kw("inside")$ boolean of the type
  parameter of index $j$: $#psome($#kw("inside")$)$ for
  $a_j : #kw("Forget")_#kw("inside")$, and $emptyset$ for $a_j : emptyset$, which
  imposes no condition. Unlike a type declaration, a function declaration carries
  no declaration-level $#kw("inside")$ boolean, so each clause carries its own;
- $#dfield($f_d$, "lifetimeConstraints")$: its lifetime constraints.

#info[
Unlike the lookup of a *type* declaration, which is total (@sec-type-declarations),
the lookup of a function declaration is *partial*: $#dlookup($cal(D)$, $f$) = f_d$
states that $f$ is declared in $cal(D)$ with declaration $f_d$. A default
declaration would let #link(<sec-statements>)[_Eval-Call_] call an undeclared
function, exactly the situation #link(<fig-operand-eval>)[_Op-Cons_] rules out
with $#dmem($cal(D)$, $Tau$)$; making the lookup partial rules it out here.
]

We write $#dtyvarctx($f_d$)$ for the *type-variable context of* $f_d$: it binds
the type variables of $f_d$, carrying the #kw("Move") constraints of its move
clause and the #kw("Forget") constraints of its forget clause.

== Well-formed function declarations

A function declaration $f_d$ is *well formed* --- written
$#pwffundecl($cal(D)$, $f_d$)$ --- when:

- the lifetimes it binds have pairwise distinct names;
- the type variables it binds have pairwise distinct names;
- its input and local variables have pairwise distinct names, all distinct from
  the reserved name $#xout$;
- every lifetime and every type variable referred to in an input type or in the
  output type is bound by $f_d$;
- every type variable referred to in the type of a local variable is bound by $f_d$;
- the moveability and the forgettability clause each have one entry per bound
  type variable;
- every lifetime and every type variable referred to by a clause or by a lifetime
  constraint is bound in $f_d$;
- every input type, every local type and the output type is well formed
  (@sec-well-formed) in a context initialized with the variables bound by $f_d$:
  $
    & forall (x, tau) in #dfield($f_d$, "inputs") #pconcat
        #dfield($f_d$, "locals"), quad
      #pwellformed($cal(D)$, $#dtyvarctx($f_d$)$, $tau$) \
    & #pwellformed($cal(D)$, $#dtyvarctx($f_d$)$, $#dfield($f_d$, "output")$)
  $
- no empty lifetime occurs in an input type or in the output type.

The conditions on the lifetimes of a local type are deliberately weaker than on
those of the signature: the declared type of a local is only ever used as layout
information, so its lifetimes are neither required to be bound by $f_d$ nor
required to be non-empty. Its type variables must still be bound, and the type
itself must still be well formed, since both are needed to make sense of the
layout at all. The condition forbidding an empty lifetime is likewise stated on
the inputs and the output only.

A declaration context is well formed when all its type declarations and all its
function declarations are well formed. We will only manipulate well-formed declaration
contexts.

== Borrow-checking a function <sec-borrow-checking>

We now define what it means for a function to *borrow-check*, written
$#jborrowchecks($cal(D)$, $f_d$)$. In the simulation proof we assume, in addition
to well-formedness, that every function of the declaration context borrow-checks.

Borrow-checking evaluates the body of the function in the contexts induced by its
signature:
- the type-variable context is $#dtyvarctx($f_d$)$, the type-variable context of
  $f_d$ defined above;
- the lifetime context is
  $Gamma_(f_d) ::= {#kw("live") = #dfield($f_d$, "lifetimes"), thin
    #kw("frozen") = #dfield($f_d$, "lifetimes"), thin
    #kw("constraints") = #dfield($f_d$, "lifetimeConstraints")}$.
  All the signature lifetimes are frozen: they must outlive the function body
  (@sec-lifetimes);
- the environment $Omega_(f_d)$ contains the inputs initialized at their declared types,
  while the remaining local variables and the output variable are initialized at $bot$:
$
  Omega_(f_d) ::=
    #ov($x_#kw("local") |-> bot(tau_#kw("local"))$),
    #ov($x_#kw("arg") |-> tau_#kw("arg")$),
    #xout |-> bot(#dfield($f_d$, "output"))
$
  The variables are pushed in declaration order, so the environment lists them in
  reverse: the *last* declared local is the first binding.

$#jborrowchecks($cal(D)$, $f_d$)$ then holds when there exists an outcome set
$#kw("Out")$ such that
$
  #jevalblock($cal(D)$, $#dtyvarctx($f_d$)$, $Gamma_(f_d)$, $Omega_(f_d)$,
    $#dfield($f_d$, "body")$, $#kw("Out")$)
$
and every outcome of $#kw("Out")$ is either an aborts or a return with the proper state:
$
  forall o in #kw("Out"), quad
  & o = #oabort or \
  & (exists Gamma' Omega', o = #ostate($#rreturn$, $Gamma'$, $Omega'$) and \
  & quad (forall (x, tau) in #dfield($f_d$, "inputs") #pconcat
      #dfield($f_d$, "locals"), thin exists tau', Omega'[x] = bot(tau')) and \
  & quad (exists tau_"out", Omega'[#xout] = tau_"out" and
      #jsubtype($cal(D)$, $#dtyvarctx($f_d$)$, $Gamma'$, $emptyset$,
        $tau_"out"$, $#dfield($f_d$, "output")$)) and \
  & quad #jlftctxle($Gamma'$, $Gamma_(f_d)$))
$

The three conditions on a returning outcome are, in order: every input and every
local has been dropped to $bot$; the
output variable holds a value of the declared output type; and the final lifetime
context is subsumed in the signature context (@sec-lft-ctx-le) (borrow-checking the call
does not require more constraints than what is declared by the signature).
