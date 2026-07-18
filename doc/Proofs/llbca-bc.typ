#import "../helpers.typ": *

= Path definitions and properties

*Definition (prefix):* $pi prec pi' <-> exists pi'', pi' = pi ++ pi''$

*Definition (disjoint paths)*: `disjoint pi pi' := not (pi prec pi') /\ not (pi' prec pi)`

Concatenation equalities between paths (pay attention: it's about paths, not places):
- `forall v_0 v_1 v_2 pi_0 pi_1, v_0[pi_0] = v_1 => v_1[pi_1] = v_2 => v_0[pi_0 ++ pi_1] = v_2`
- `forall v_0 v_2 pi_0 pi_1, v_0[pi_0 ++ pi_1] = v_2 =>
   exists v_1, v_0[pi_0] = v_1 /\ v_1[pi_1] = v_2`
- similar theorems for environments (`Omega[pi_0 ++ pi_1] = v => ...`)
- similar theorems about writing to values/environments

Injectivity of path read/write (for values and environments):
- `|- v[pi] = v' => |- v[pi] = v'' => v'' = v'`
- `|- Omega[pi] = v => |- Omega[pi] = v' => v' = v`
- same for write (the resulting value/environment is the same)

Write then read, disjoint paths:
- `|- Omega[pi] <- v = Omega' => disjoint pi pi' => |- Omega'[pi'] = Omega[pi]`
- `|- Omega[pi] <- v = Omega' =>
   (forall v', |- Omega'[pi ++ pi'] = v' => |- v[pi'] = v') /\
   (forall v', |- v[pi'] = v' => |- Omega'[pi ++ pi'] = v')`
- similar theorems for environments

= Warming up proofs:
- subtyping implies compatibility
- transitivity of subtyping

- copy: mask and subtyping
- shared borrows: mask and subtyping

- Compatible updates preserve compatibility:
  `v_0 ~ v_1 => v_0[pi] = v' => v'' ~ v' => v_0[pi] <- v'' = v'_0 => v'_0 ~ v_1`
- Similar with subtyping (note that subtyping is not symmetric so we have to prove two theorems):
  `v_0 <= v_1 => v_0[pi] = v' => v'' <= v' => v_0[pi] <- v'' = v'_0 => v'_0 <= v_1`
  `v_0 <= v_1 => v_1[pi] = v' => v' <= v'' => v_1[pi] <- v'' = v'_1 => v_0 <= v'_1`

= Typing + subtyping

If $v$ has type $tau$ and $tau <= tau'$ then $v$ has type $tau'$.

= Forward simulation between LLBC^$alpha$ and BC

== Invariant

```
LftCtx.wellFormed Gamma :=
  Gamma.frozen included in Gamma.live
```

```
relatedMutb Gamma alpha tau beta tau_p tau_c tau_s? :=
  Gamma |- tau_p <= tau /\ tau_c ~ tau_p /\
  Gamma |- beta <= alpha /\
  Gamma |- beta /\
  -- Optional tau_s "shared typed" in case we use the mutable borrow as a shared borrow
  match tau_s? with
  | None => True
  | Some tau_s => Gamma |- tau_c <= tau_p /\ Gamma |- tau_c <&= tau_s
```

```
Value.allLive Gamma tau :=
  ... -- recurse in the value (including both promised and current types, but ignoring bottom types - lifetimes in bottom types don't count) and check that all lifetimes referred to in the types are in Gamma.live

Env.allLive Gamma Omega :=
  ... -- for all binders in Omega: the value/type satisfies Value.allLive
```

TODO: wellTyped (pay attention to MB: we need to take into account promised and current types as well as the value - probably need an hasType predicate).

Remark: <&= stands for the shared subtyping relation

For Gamma a lifetime context and Omega an LLBC^$alpha$ state:
```
Env.wellFormed Gamma Omega :=
  -- Lifetimes
  Gamma.wellFormed /\
  -- Bindings
  forall x -> v binding in Omega, wellTyped v /\
  -- Relation between mutable loans and borrows
  (forall pi_l l alpha tau, |- Omega[pi_l] = ML l alpha tau =>
   exists pi_b beta tau_p tau_c tau_s? v, |- Omega[pi_b] = MB l beta (tau_p|tau_c) v tau_s? /\
   disjoint pi_l pi_b /\
   relatedMutb Gamma alpha tau beta tau_p tau_c tau_s?) /\
  (forall pi_b beta tau_p tau_c v, |- Omega[pi_b] = MB l beta (tau_p|tau_c) v tau_s? =>
   exists pi_l l alpha tau, |- Omega[pi_l] = ML l alpha tau /\
   disjoint pi_l pi_b /\
   relatedMutb Gamma alpha tau beta tau_p tau_c tau_s?) /\
   -- For every borrow, promise type and current type are compatible
   (forall pi_b beta tau_p tau_c v, |- Omega[pi_b] = MB l beta (tau_p|tau_c) v => |- tau_p ~ tau_c)
   -- All lifetimes used are live
   Env.allLive Gamma Omega /\
   -- Unicity of mutable loan/mutable borrow
   (forall pi l apha tau pi' alpha' tau',
    |- Omega[pi] = ML l alpha tau => |- Omega[pi'] = ML l alpha' tau' => pi' = pi)
   (forall pi l apha v tau_p tau_c pi' alpha' v' tau'_p tau'_c,
    |- Omega[pi] = MB l alpha v (tau_p|tau_c) => |- Omega[pi'] = MB l alpha' v' (tau'_p|tau'_c) =>
    pi' = pi)
  -- Shared borrows/loans
  (forall pi_b alpha tau_b, |- Omega[pi_b] = SB l proj alpha tau_b =>
   exists pi_l l beta tau v v', |- Omega[pi_l] = SL l beta tau v /\
   disjoint pi_l pi_b /\
   Gamma |- alpha <= beta /\
   |- v[proj] = v' /\
   Gamma |- v' <&= tau_b) /\
  -- Bottom:
  (forall pi v, |- Omega[pi] = bot_v(v) => Gamma |- v <= bot(v.toBC))
  -- TODO: conversion shared/mut: if the optional type is there, check we are inside a shared borrow

-- The invariant we preserve during execution, etc.
Env.wellFormedStrict Gamma Omega :=
  Env.wellFormed Gamma Omega /\
  -- Bindings
  no anonymous binding in Omega -- (cf mechanisation)

LftCtx.wellFormed Gamma :=
  (forall alpha beta, Gamma |- alpha => Gamma |- alpha <= beta => Gamma |- beta)
```

== Operands

We define wellFormed (v, Omega) as: `wellFormed (_ -> v, Omega)` (that is: the well-formedness of a pair (value, env) is defined as the well formedness of the environment extended with an anonymous binding).

Move lemma:
```
Env.wellFormedStrict Gamma Omega =>
Omega |- move p down (v, Omega') =>
wellFormed (v, Omega') /\
no anonymous bindings in Omega'
```

Borrow lemma:
```
Env.wellFormedStrict Gamma Omega =>
Omega |- &mut p down (v, Omega') =>
wellFormed (v, Omega') /\
no anonymous bindings in Omega'
```

== Rvalues

Assign lemma:
```
Env.wellFormed (v, Omega) =>
no anonymous bindings in Omega =>
Omega |- p =>mut tau_dest, pi_dest =>
assignable(tau_dest) =>
Gamma |- tau_dest <= bot(tau_dest) =>
Omega[pi_dest] <- pi_dest = Omega' =>
Env.wellFormedStrict Gamma Omega'
```

== Reorg

End lifetime: TODO