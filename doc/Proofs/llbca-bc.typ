#import "../helpers.typ": *

= Warming up proofs:
- subtyping implies compatibility
- transitivity of subtyping

- copy: mask and subtyping
- shared borrows: mask and subtyping

= Path definitions and properties

*Definition (prefix):* $pi prec pi' <-> exists pi'', pi' = pi ++ pi''$

*Definition (disjoint paths)*: `disjoint pi pi' := not (pi prec pi') /\ not (pi' prec pi)`

Concatenation equalities.

= Forward simulation between LLBC^$alpha$ and BC

== Invariant

```
LftCtx.wellFormed Gamma :=
  Gamma.frozen included in Gamma.live
```

```
relatedMutb Gamma alpha tau beta tau_p tau_c :=
  Gamma |- tau_p <= tau /\ tau_c ~ tau_p /\
  Gamma |- beta <= alpha /\
  Gamma |- beta
```

For Gamma a lifetime context and Omega an LLBC^$alpha$ state:
```
Env.wellFormed Gamma Omega :=
  -- Lifetimes
  Gamma.wellFormed /\
  -- Bindings
  no anonymous binding in Omega /\ -- (cf mechanisation)
  forall x -> v binding in Omega, well_typed v /\
  -- Lifetimes
  (forall alpha beta, Gamma |- alpha => Gamma |- alpha <= beta => Gamma |- beta) /\
  -- Relation between mutable loans and borrows
  (forall pi_l l alpha tau, |- Omega[pi_l] = ML l alpha tau =>
   exists pi_b beta tau_p tau_c v,
   disjoint pi_l pi_b /\
   |- Omega[pi_b] = MB l beta (tau_p|tau_c) v /\
   relatedMutb Gamma alpha tau beta tau_p tau_c) /\
  (forall pi_l l alpha tau, |- Omega[pi_l] = ML l alpha tau =>
   exists pi_b beta tau_p tau_c v,
   disjoint pi_l pi_b /\
   |- Omega[pi_b] = MB l beta (tau_p|tau_c) v /\
   relatedMutb Gamma alpha tau beta tau_p tau_c) /\
   
```

== Reorg
During a reorg, we will maintain the invariant that 