#import "../helpers.typ": *
= Semantics
== Environments

*Environment*:
$
  Omega ::=& &"               "& "environment" \
    & [] && "empty" \
    & x : tau arrow.r.bar tau' :: Omega && "binding" \
$

An environment is a list of bindings. A binding has a type $tau$ and maps to a value. In our setting, values are themselves described by types, so a binding maps a variable $x$ of type $tau$ to a type $tau'$ that describes its current value. The type of the binding ($tau$) is fixed and never changes during evaluation — it is used for the compatibility relation below (e.g., when writing to a place, we check that the types are compatible in that they have the same size). The value ($tau'$) changes during evaluation as the variable is assigned to, borrowed, or moved.

*Notations:*
We use notation $Omega[x]$ for the type mapped to by $x$ in $Omega$ (this implicitly assumes that $x in Omega$), and notation $Omega[x := tau]$ for the environment where the mapping of $x$ is replaced with $tau$. We also use $Omega[x : tau]$ to indicate that $x$ has type $tau$ ($tau$ is the type in the binder, not the type mapped to by $x$). For instance: $Omega[x : tau] = tau'$ is equivalent to $x : tau arrow.r.bar tau' in Omega$.

