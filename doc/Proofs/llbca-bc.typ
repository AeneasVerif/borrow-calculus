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
  Gamma |- beta
```

```
Value.allLive Gamma tau :=
  ... -- recurse in the value (including both promised and current types, but ignoring bottom types - lifetimes in bottom types don't count) and check that all lifetimes referred to in the types are in Gamma.live

Env.allLive Gamma Omega :=
  ... -- for all binders in Omega: the value/type satisfies Value.allLive
```

TODO: wellTyped: this is defined recursively. One of the interesting cases is for the mutable borrows:
```
Gamma |- v <= tau_c
tau_c ~ tau_p
============
Gamma |- wellTyped (MB ell (tau_p|tau_c) v)
```

Remark: <&= stands for the shared subtyping relation.

For Gamma a lifetime context and Omega an LLBC^$alpha$ state:
```
Env.wellFormed Gamma Omega :=
  -- Lifetimes
  Gamma.wellFormed /\
  -- Bindings
  forall x -> v binding in Omega, wellTyped v /\
  -- Relation between mutable loans and borrows
  (forall pi_l l alpha tau, |- Omega[pi_l] = ML l alpha tau =>
   exists pi_b beta tau_p tau_c v, |- Omega[pi_b] = MB l beta (tau_p|tau_c) v /\
   disjoint pi_l pi_b /\
   relatedMutb Gamma alpha tau beta tau_p tau_c) /\
  (forall pi_b beta tau_p tau_c v, |- Omega[pi_b] = MB l beta (tau_p|tau_c) v =>
   exists pi_l l alpha tau, |- Omega[pi_l] = ML l alpha tau /\
   disjoint pi_l pi_b /\
   relatedMutb Gamma alpha tau beta tau_p tau_c) /\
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
  -- Shared borrows/loans: for each shared borrow, there exists a corresponding shared loan
  (forall pi_b alpha tau_b, |- Omega[pi_b] = SB l proj alpha tau_b =>
   exists pi_l l beta tau v v', |- Omega[pi_l] = SL l beta tau v /\
   disjoint pi_l pi_b /\
   Gamma |- alpha <= beta /\
   |- v[proj] = v' /\
   Gamma |- v' <&= tau_b) /\
  -- TODO: unicity of shared loans (similar to unicity of mutable borrows/loans) - note that shared borrows are not unique

LftCtx.wellFormed Gamma :=
  (forall alpha beta, Gamma |- alpha => Gamma |- alpha <= beta => Gamma |- beta)
```

== Exact simulation

The conversion $Omega."toBC"$ discards anonymous bindings and converts the value of every named
binding. Typed-binder annotations are ignored. The simulation therefore does not track a separate
BC input environment: the BC execution starts directly from $Omega."toBC"$.

Intermediate operand results are held in a distinguished prefix. They are stored using anonymous
binders as an implementation device, but are not persistent anonymous values and need not be
droppable. Persistent anonymous values in the base environment must satisfy
$Gamma tack.r v <= bot$.

Define $"simInv"(Gamma, H, Omega)$ to mean:
- the LLBC^α environment obtained by prefixing the held values $H$ to $Omega$ is well formed;
- every reachable virtual mutable loan $"VML" alpha v tau$ satisfies
  $(Gamma without {alpha}) union {#ldead($alpha$)} tack.r v <= tau$;
- every persistent anonymous binding in $Omega$ is droppable.

*Operand simulation:*
```lean
simInv Gamma [] Omega ->
Gamma; Omega.toBC |- op down (tau, Omega'_r) ->
exists Omega' v,
  Gamma; Omega |- op down (v, Omega') /\
  simInv Gamma [v] Omega' /\
  |- v ~> tau /\
  Omega'.toBC = Omega'_r
```

The held-value generalization uses the same statement with an arbitrary held prefix $H$; tuple
evaluation extends it with the already-evaluated component.

*Rvalue simulation:* the same exact statement holds for rvalue evaluation.

*Assignment simulation:*
```lean
simInv Gamma [] Omega ->
Gamma; Omega.toBC |- s down (Gamma', Omega'_r) ->
exists Omega',
  Gamma; Omega |- s down (Gamma', Omega') /\
  simInv Gamma' [] Omega' /\
  Omega'.toBC = Omega'_r
```

The proof is decomposed by evaluation rule. Access and write correspondence are stated directly
against $Omega."toBC"$; no environment-subtyping relation is used.


== Reorg

End lifetime: TODO