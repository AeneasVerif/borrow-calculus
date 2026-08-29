#import "../helpers.typ": *
= Semantics
== Environments <sec-environments>

*Environment*:
$
  Omega ::=& &"               "& "environment" \
    & [] && "empty" \
    & x arrow.r.bar tau :: Omega && "binding" \
$

An environment is a list of bindings. A binding maps a variable name to a type (rather than a value - as in our setting values and types are interchangeable). Of course, the type of the variable will change during the symbolic evaluation: this is the whole point of the approach.

*Notations:*
We use the notation $Omega[x]$ to designate the type mapped to by $x$ in $Omega$ (this implicitly assumes that $x in Omega$), and notation $Omega[x := tau]$ for environment $Omega$ where the mapping of $x$ is udpated with $tau$.


