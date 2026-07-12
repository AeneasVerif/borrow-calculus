#import "../helpers.typ": *

= Warming up proofs:
- subtyping implies compatibility
- transitivity of subtyping

- copy: mask and subtyping
- shared borrows: mask and subtyping

= Path definitions and properties

*Definition (prefix):* $pi prec pi' <-> exists pi'', pi' = pi ++ pi''$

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
  -- 
  (forall pi l alpha tau, |- Omega[pi] = ML l alpha tau =>
   exists pi' beta tau_p tau_c v,
   not (pi' prec pi) /\
   |- Omega[pi'] = MB l beta (tau_p|tau_c) v /\
   
```

== Reorg
During a reorg, we will maintain the invariant that 