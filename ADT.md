# ADT

I want to add support for ADTs.
We will start by updating the reference (do not update the 00-examples.typ file: it has drifted):

## Reference

Update Cons to `Cons<vec(alpha), vec(tau)> Vec(tau)`: the lifetimes and the types in the
`<...>` are for the parameters of the ADT (like in `T<vec(alpha), vec(tau)>`), the
`vec(tau)` that comes last is for the current types/values of the fields.

Update the type top-level declaration to:
```
type T<vec<alpha^variance>, vec<a^variance>> = // `a` refers to type variables
  // No need to write Cons_1<vec<alpha>, vec<a>>(vec(tau)) because it is obvious
  // from the context what the instantiation of T is.
  | Cons_1(vec(tau))
  | Cons_2(vec(tau))
  ...
  | Cons_n(vec(tau))

where
  (T : Move if vec(move_clause))^?
  (T : Forget if vec(forget_clause))^?
  (T : End if vec(end_clause))
  vec(lifetime_constraint)
```

where:
- `variance ::= + | - | =` (covariance, contravariance, invariance).
- `move_clause ::= a : Move | a : emptyset` (moveability clause: `a : Move` if we require
  `a` to be moveable, `a : emptyset` if there are no conditions over `a`)
- `forget_clause ::= a : Forget | a : emptyset` (forgettability clause)
- `end_clause ::= a : End | a : emptyset` (endability clause) (lists the type parameters whose endability
  we need to check when checking the endability of the ADT)
- `lifetime_constraint ::= alpha <= beta`

The type declaration receives two optional clauses stating under which conditions the
type is moveable and/or forgettable. The absence of one such clause indicates that the
type is not moveable/not forgettable (for instance,
`type Pinned<alpha^+, tau^+> = MkPinned (mut_loan alpha tau)` can be moved or forgotten
under no conditions, as outer loans are not moveable nor forgettable).
The clauses list conditions about the input types: which ones should be moveable to make
the type moveable, and which ones should be forgettable to make the type forgettable.

In the mechanization, we will represent the moveability clause, the
forgettability clause and the endability clause as (optional for moveability and
forgettability) lists of booleans - one boolean per input variable.
For instance, `a : Move` will be `true` and `a : emptyset` will be false (and the type
variable this refers to will be identified by the index in the list).

Note that this definition encompasses enumerations and structures (if there is a single
constructor in the latter case).

The lifetimes and type parameters are annotated with a variance, that indicates
how they should evolve when subtyping elements of `T`.

Note that we sometimes use `T` to refer to a *type*, and sometimes use it to refer
to a *type declaration*. We define `𝒟︀[T]` as the lookup operation of
the declaration corresponding to `T` in `𝒟`.

We'll note:
- `T.constructors`: the constructors of `T`.
  `T.constructors[i]` is the ith constructor of `T`.
  Given a constructor `Cons` we note `Cons.fields` for its list of fields (it's a list of types).
- `T.lifetimes`: the lifetimes bound in `T`
  We'll note: `T.lifetimes[i].variance` for the variance of lifetime `i`.
  In the mechanization, a bound lifetime will be a structure with a name and a variance.
- `T.typeVars`: the type variables bound in `T`
  We'll note: `T.typeVars[i].variance` for the variance of type variable `i`.
  In the mechanization, a bound type varable will be a structure with a name and a variance.
- `T.move`: the optional move clause of `T` (which itself is simply a list of booleans).
  We will note `T.move[i]` for the boolean stating whether type variable of index `i`
  needs to be moveable.
- `T.forget`: the optional forget clause of `T` (which itself is simply a list of
  booleans). Also admits the `T.forget[i]` notation.
- `T.end`: the endability clause of `T`. Also admits the `T.end[i]` notation.
- `T.lifetimeConstraints`: the lifetime constraints of `T`

Add a note stating that we in the future we may have more fine-grained forgettability
conditions, for instance of the shape: `dead(Alpha) |- tau <= tau'` (some type should be a
subtype of another type under the condition a set of lifetimes are dead).

The type is also parameterized by a set of lifetime constraints that we use when ending
lifetimes that are used by the ADT.

We will need to update some judgements/predicates to use the declaration context `𝒟`
(don't make it implicit). When needed, add `𝒟` before the type variable context `Delta`.

## Reference: well-formedness conditions

Define the following set of well-formedness conditions (note that they are defined in such
a way that implementing the corresponding decision procedures should be straightforward,
but in the mechanization we will have to show they imply relevant theorems about, for
instance, forgettability, moveability, etc.):

**Consistent**:
All lifetimes and types refered to by the constructor fields and the clauses (lifetime
constraints) are bound (i.e., appear) in `T<vec<alpha^variance>, vec<a^variance>>`.
No empty lifetime appears in the constructor fields.

All lifetimes bound in `T<vec<alpha^variance>, vec<a^variance>>` are distinct (their names
are distinct).
All type variables bound in `T<vec<alpha^variance>, vec<a^variance>>` are distinct.

The moveable, forgettable and endable clauses, if present, have a length equal to the
number of type parameters (remember that we model these clauses as lists of booleans).

**Well-typed constructors**:
The use of ADTs and constructors is consistent in terms of parameters.

We define the following well-typedness predicate:
```
WellTyped-Lit
  ---
  well_typed(𝒟︀, lit)

WellTyped-Var
  ---
  well_typed(𝒟︀, a)

... // the only conditions are about ADTs and constructors:

WellTyped-Adt
  // T is a type while T_d is its corresponding type declaration
  𝒟︀[T] = T_d
  T_d.lifetimes.length = vec(alpha).length
  T_d.typeVars.length = vec(tau_j).length
  forall j, well_typed(𝒟︀, tau_j)
  ---
  well_typed(𝒟︀, T<vec(alpha), vec(tau_j)>)

WellTyped-Cons
  // T is a type while T_d is its corresponding type declaration
  𝒟︀[T] = T_d<beta_i, a_j>
  well_typed(𝒟︀, T<vec(alpha), vec(tau_j)>)

  T.constructors[n].fields.length = vec(tau'_k).length
  forall k, subst({beta_i -> alpha_i, a_j -> tau_j}, T.constructors[n].fields[k]) ~ tau'_k
  forall k, well_typed(𝒟︀, vec(tau'_k))
  ---
  // T.constructors[n] is the nth constructor of T
  well_typed(𝒟︀, T.constructors[n]<vec(alpha_i), vec(tau_j)> vec(tau'_k))
```

`T` is well-typed if for every of its constructors
`Cons<vec<alpha_i>, vec<a_j>> vec(tau_k)` we have:
```
well_typed(𝒟︀, Cons<vec<alpha_i>, vec<a_j>> vec(tau_k))
```

**Well-formed variance conditions:**

We'll define variance reversal as:
```
reverse(+) ::= -
reverse(-) ::= +
reverse(=) ::= =
```

We'll define variance ordering as:
```
variance <= variance // reflexive
variance <= = // invariance is the top element
```

We'll define variance composition as (note that this operation is symmetric):
```
compose(+, variance) ::= variance
compose(-, variance) ::= reverse(variance)
compose(=, variance) ::= =
```

We'll define the well-formed variance predicate as
`wf_variance(𝒟︀, shared, polarity, T, tau)` (where `shared` is a boolean indicating whether
we're inside a shared borrow, `T` is a type declaration, and `polarity` is a variance):

```
WfVariance-Literal
  ----
  wf_variance(𝒟︀, shared, polarity, T, lit)

WfVariance-Var
  T.typeVariables[i] = a^variance
  polarity <= variance
  ----
  wf_variance(𝒟︀, shared, polarity, T, a)

WfVariance-Tuple
  forall i, wf_variance(𝒟︀, shared, polarity, T, vec(tau_i))
  ----
  wf_variance(𝒟︀, shared, polarity, T, (vec(tau_i)))

WfVariance-MutBorrow
  // The polarity at which we are is subsumed by the variance of the lifetime
  // as declared in the ADT declaration.
  T.lifetimes[i] = alpha^variance
  polarity <= variance
  // Explore the promised type only if we're not inside a shared borrow
  not shared => wf_variance(𝒟︀, shared, reverse(polarity), T, tau_p)
  wf_variance(𝒟︀, shared, polarity, T, tau_c)
  ----
  wf_variance(𝒟︀, shared, polarity, T, &alpha mut (tau_p|tau_c))

WfVariance-SharedBorrow
  T.lifetimes[i] = alpha^variance
  polarity <= variance
  // We set the shared boolean to true
  wf_variance(𝒟︀, true, polarity, T, tau)
  ----
  wf_variance(𝒟︀, shared, polarity, T, &alpha tau)

WfVariance-MutLoan
  T.lifetimes[i] = alpha^variance
  polarity <= variance
  wf_variance(𝒟︀, shared, polarity, T, tau)
  ----
  wf_variance(𝒟︀, shared, polarity, T, mut_loan alpha tau)

WfVariance-SharedLoan-Regular
  T.lifetimes[i] = alpha^variance
  polarity <= variance
  wf_variance(𝒟︀, false, polarity, T, tau)
  ----
  wf_variance(𝒟︀, false, polarity, T, shared_loan alpha tau)

WfVariance-SharedLoan-Shared
  wf_variance(𝒟︀, true, polarity, T, tau)
  ----
  wf_variance(𝒟︀, true, polarity, T, shared_loan alpha tau)

WfVariance-Box
  wf_variance(𝒟︀, shared, polarity, T, tau)
  ----
  wf_variance(𝒟︀, shared, polarity, T, Box tau)

// For ADTs and constructors, we need to compose the variances when exploring
// the parameters.
WfVariance-Adt
  // U is a type while U_d is its corresponding type declaration
  𝒟[U] = U_d
  
  forall i,
    exists j,
      T.lifetimes[j] = alpha_i^variance /\
      variance <= compose(polarity, U.lifetimes[i].variance)
  
  forall j,
    wf_variance(𝒟︀, shared, compose(polarity, U_d.typeVariables[j].variance), T, tau_j)
  ----
  wf_variance(𝒟︀, shared, polarity, T, U<alpha_i, tau_j>)

WfVariance-Cons
  wf_variance(𝒟︀, shared, polarity, T, U<alpha_i, tau_j>)
  forall k, wf_variance(𝒟︀, shared, polarity, T, tau'_k)
  ----
  // U.constructors[n] is the nth constructor of U
  wf_variance(𝒟︀, shared, polarity, T, U.constructors[n]<alpha_i, tau_j> tau'_k)
  
WfVariance-Bottom
  ----
  wf_variance(𝒟︀, shared, polarity, T, bot(tau))
```

Then, we'll define that `T<vec<alpha^variance_i>, vec<a^variance_j>>` has well-formed
variance conditions if for all constructor `Cons<vec<alpha>, vec<a>> tau_j` we have:
```
wf_variance(𝒟︀, false, +, T, Cons<vec<alpha>, vec<a>> tau_j)
```
(every constructor uses lifetimes and type variables consistently with the declared variance).

**Well-formed moveability conditions:**
If the type declaration `T` has the non-empty move clause `C` then:
Let's pose `Delta := T.typeVariables U C`.
We have for every constructor `Cons(vec(tau_i))` in `T`:
`Delta |- tau_i : Move`
(all the fields of all the constructors are moveable, assuming the variables declared as
requiring moveability are moveable).

**Well-formed forgettability conditions:**
If the type declaration `T` has the non-empty forget clause `C`, then:
- let's pose: `Delta := T.typeVariables U C`
- let's pose: `Gamma := T.lifetimes U T.lifetimeConstraints`

We have for every constructor `Cons(vec(tau_i))` in `T`:
`𝒟︀, Delta, Gamma |- tau_i <= bot`
(all the fields of all the constructors are forgettable, assuming the variables
declared as requiring forgettability are forgettable, and assuming the
lifetime constraints declared in the ADT top-level declaration).

**Well-formed type lifetime constraints:**
Define the predicate `wf_endable(𝒟︀, Delta, Gamma, tau)` as:
```
wf_endable(𝒟︀, Delta, Gamma, lit) ::= true
wf_endable(𝒟︀, Delta, Gamma, a) ::= true
wf_endable(𝒟︀, Delta, Gamma, (vec(tau_i))) ::= forall i, wf_endable(𝒟︀, Delta, Gamma, tau_i)
wf_endable(𝒟︀, Delta, Gamma, &alpha^? tau) ::= true
wf_endable(𝒟︀, Delta, Gamma, &alpha^? mut (tau_p|tau_c)) ::=
  // The borrow must be endable
  (𝒟︀, Delta, Gamma.kill alpha^? |- tau_c <= tau_p) /\
  // We recursively explore the current type
  wf_endable(𝒟︀, Delta, Gamma, tau_c)

wf_endable(𝒟︀, Delta, Gamma, T<alpha^?_i, tau_j>) ::=
  if T has no endable clause, then false, otherwise:
  forall j, T.end[i] => wf_endable(𝒟︀, Delta, Gamma, tau_j)

wf_endable(𝒟︀, Delta, Gamma, Cons<alpha^?_i, tau_j> tau'_k) ::=
  if T has no endable clause, then false, otherwise:
  (forall j, T.end[i] => wf_endable(𝒟︀, Delta, Gamma, tau_j)) /\
  (forall k, wf_endable(𝒟︀, Delta, Gamma, tau'_k))

// box: recursively explore the inner type
// loans: recursively explore the future type
// bottom: true
```

Given the type declaration `T`:
- let's pose: `Delta := T.typeVariables U C`
- let's pose: `Gamma := T.lifetimes U T.lifetimeConstraints`

We have for every constructor `Cons(vec(tau_i))` in `T`:
`wf_endable(𝒟︀, Delta, Gamma, tau_i)`
(all constructor fields are endable according to wf_endable)

**Well-formed type declaration**:
Finally, we will define the well-formedness of a type declaration as the conjunction of
all the above well-formedness conditions.

## BC reference: subtyping, etc.

We define `shared_subtype(𝒟, Delta, Gamma, variance, tau, tau')`,
`subtype(𝒟, Delta, Gamma, variance, tau, tau')`, and `lifetime_comp` as:
```
shared_subtype(𝒟, Delta, Gamma, +, tau, tau') := 𝒟, Delta, Gamma |- tau <=^& tau'
shared_subtype(𝒟, Delta, Gamma, -, tau, tau') := 𝒟, Delta, Gamma |- tau >=^& tau'
shared_subtype(𝒟, Delta, Gamma, =, tau, tau') := 𝒟, Delta, Gamma |- tau ≡^& tau'
// you will probably need to add ≡ to shared-subtyping (similar to ≡ in subtyping)

subtype(𝒟, Delta, Gamma, +, tau, tau') := 𝒟, Delta, Gamma |- tau <= tau'
subtype(𝒟, Delta, Gamma, -, tau, tau') := 𝒟, Delta, Gamma |- tau >= tau'
subtype(𝒟, Delta, Gamma, =, tau, tau') := 𝒟, Delta, Gamma |- tau ≡ tau'

lifetime_comp(Gamma, +, alpha, beta) := Gamma |- alpha <= beta
lifetime_comp(Gamma, -, alpha, beta) := Gamma |- alpha >= beta
lifetime_comp(Gamma, =, alpha, beta) := Gamma |- alpha ≡ beta
```

```
Compat-Adt
  forall j, tau_j ~ tau'_j
  --------
  T<alpha_i, tau_j> ~ T<alpha'_i, tau'_j>

Compat-Cons
  forall j, tau_j ~ tau'_j
  𝒟[T] = T_d
  forall k,
    upsilon_k ~
      subst({T_d.lifetimes[i] -> alpha_i, T_d.typeVars[j] -> tau_j}, T_d.constructor[n].fields[j])
  ---------
  𝒟, T.constructors[n]<alpha_i, tau_j> upsilon_k ~ T<alpha'_i, tau'_j>

SharedSubtype-Adt
  𝒟[T] = T_d
  forall i, lifetime_comp(Gamma, T_d.lifetimes[i].variance, alpha^?_i, alpha'^?_i)
  forall j, shared_subtype(𝒟, Delta, Gamma, T_d.typeVars[j].variance, tau_j, tau'_j)
  ------
  𝒟, Delta, Gamma |- T<alpha^?_i, tau_j> <=^& T<alpha'^?_i, tau'_j>
  
SharedSubtype-Cons
  𝒟[T] = T_d
  forall i, lifetime_comp(Gamma, T_d.lifetimes[i].variance, alpha^?_i, alpha'^?_i)
  forall j, shared_subtype(𝒟, Delta, Gamma, T_d.typeVars[j].variance, tau_j, tau'_j)
  forall k, 𝒟, Delta, Gamma |- upsilon_k <=^& upsilon'_k
  ------
  𝒟, Delta, Gamma |- T.constructors[n]<alpha^?_i, tau_j> upsilon_k <=^&
    T.constructors[n]<alpha'^?_i, tau'_j> upsilon'_k

SharedSubtype-ConsAdt
  𝒟[T] = T_d<beta_i, a_j>
  forall i, lifetime_comp(Gamma, T_d.lifetimes[i].variance, alpha^?_i, alpha'^?_i)
  forall j, shared_subtype(𝒟, Delta, Gamma, T_d.typeVars[j].variance, tau_j, tau'_j)
  forall k, 𝒟, Delta, Gamma |- upsilon_k <=^&
    subst({beta_l -> alpha'^?_i, a_j -> tau'_j}, T_d.constructors[n].fields[k])
  ------
  𝒟, Delta, Gamma |- T.constructors[n]<alpha^?_i, tau_j> upsilon_k <=^&
    T<alpha'^?_i, tau'_j>

SharedSubtype-AdtStruct
  𝒟[T] = T_d<beta_i, a_j>
  T_d.constructors.length = 1
  forall i, lifetime_comp(Gamma, T_d.lifetimes[i].variance, alpha^?_i, alpha'^?_i)
  forall j, shared_subtype(𝒟, Delta, Gamma, T_d.typeVars[j].variance, tau_j, tau'_j)
  forall k, 𝒟, Delta, Gamma |-
    subst({beta_i -> alpha'^?_i, a_j -> tau'_j}, T_d.constructors[0].fields[k])
    <=^& upsilon_k
  ------
  𝒟, Delta, Gamma |-
    T<alpha^?_i, tau_j> <=^&
    T.constructors[0]<alpha'^?_i, tau'_j> upsilon_k

Subtype-Adt
  𝒟[T] = T_d
  forall i, lifetime_comp(Gamma, T_d.lifetimes[i].variance, alpha^?_i, alpha'^?_i)
  forall j, subtype(𝒟, Delta, Gamma, T_d.typeVars[j].variance, tau_j, tau'_j)
  ------
  𝒟, Delta, Gamma |- T<alpha^?_i, tau_j> <= T<alpha'^?_i, tau'_j>
  
Subtype-Cons
  𝒟[T] = T_d
  forall i, lifetime_comp(Gamma, T_d.lifetimes[i].variance, alpha^?_i, alpha'^?_i)
  forall j, subtype(𝒟, Delta, Gamma, T_d.typeVars[j].variance, tau_j, tau'_j)
  forall k, 𝒟, Delta, Gamma |- upsilon_k <= upsilon'_k
  ------
  𝒟, Delta, Gamma |- T.constructors[n]<alpha^?_i, tau_j> upsilon_k <=
    T.constructors[n]<alpha'^?_i, tau'_j> upsilon'_k

Subtype-ConsAdt
  𝒟[T] = T_d<beta_i, a_j>
  forall i, lifetime_comp(Gamma, T_d.lifetimes[i].variance, alpha^?_i, alpha'^?_i)
  forall j, subtype(𝒟, Delta, Gamma, T_d.typeVars[j].variance, tau_j, tau'_j)
  forall k, 𝒟, Delta, Gamma |- upsilon_k <=
    subst({beta_l -> alpha'^?_i, a_j -> tau'_j}, T_d.constructors[n].fields[k])
  ------
  𝒟, Delta, Gamma |- T.constructors[n]<alpha^?_i, tau_j> upsilon_k <=
    T<alpha'^?_i, tau'_j>

Subtype-AdtStruct
  𝒟[T] = T_d<beta_i, a_j>
  T_d.constructors.length = 1
  forall i, lifetime_comp(Gamma, T_d.lifetimes[i].variance, alpha^?_i, alpha'^?_i)
  forall j, subtype(𝒟, Delta, Gamma, T_d.typeVars[j].variance, tau_j, tau'_j)
  forall k, 𝒟, Delta, Gamma |-
    subst({beta_i -> alpha'^?_i, a_j -> tau'_j}, T_d.constructors[0].fields[k])
    <= upsilon_k
  ------
  𝒟, Delta, Gamma |-
    T<alpha^?_i, tau_j> <=
    T.constructors[0]<alpha'^?_i, tau'_j> upsilon_k

Forgettable-Adt
  𝒟[T] = T_d
  T_d.forget = some C_forget
  forall j delta^? inside', C_forget[j].forget =>
    ((C_forget[j].lifetime = emptyset => (delta^? = beta^? /\ inside' = true)
     /\ (C_forget[j].lifetime = gamma =>
         delta^? = subst({T_d.lifetimes[i] -> alpha^?_i}, gamma) /\
         inside' = inside))
    𝒟, Delta, Gamma, delta^? |-_inside' tau_j <= bot
  ----
  𝒟, Delta, Gamma, beta^? |-_inside T<alpha^?_i, tau_j> <= bot
    
Forgettable-Cons
  forall k, 𝒟, Delta, Gamma, beta^? |-_inside upsilon_k <= bot
  ----
  𝒟, Delta, Gamma, beta^? |-_inside T.constructors[n]<alpha^?_i, tau_j> upsilon_k <= bot

Read, Write rules: leave unchanged
PlaceProj rule: leave unchanged

// Moveability
moveable(𝒟, Delta, T<alpha^?_i, tau_j>) :=
  exists T_d C_moveable, 𝒟[T] = T_d /\ T_d.moveable = some C_moveable /\
  forall j, C_moveable[j] => moveable(𝒟, Delta, tau_j)

moveable(𝒟, Delta, T.constructors[n]<alpha^?_i, tau_j> tau'_k) :=
  forall k, moveable(𝒟, Delta, tau'_k)
  
// Endability
endable(𝒟, Delta, Gamma, Alpha, T<alpha^?_i, tau_j>) :=
  // Lifetimes: if we decide to end a lifetime, then all lifetimes shorter
  // than this lifetime accordingly to the lifetime constraints of T
  // should be shorter than it according to Gamma (which implies that this
  // lifetime, if not empty, is in Alpha, if Alpha is an endable lifetime
  // group).
  (exists T_d, 𝒟[T] = T_d /\
   forall i,
    (alpha^?_i = emptyset \/ alpha^?_i in Alpha) =>
    let sigma := subst({T_d.lifetimes[i] -> alpha^?_i}, .) in
    let Gamma' := sigma(T_d.lifetimes) U sigma(T_d.lifetimeConstraints) in
    forall beta,
      Gamma' |- beta <= alpha^? =>
      Gamma |- beta <= alpha) /\
  // Types
  forall j, endable(𝒟, Delta, Gamma, Alpha, T<tau_j>)

endable(𝒟, Delta, Gamma, Alpha, T<alpha^?_i, tau_j> upsilon_k) :=
  endable(𝒟, Delta, Gamma, Alpha, T<alpha^?_i, tau_j>) /\
  forall k, endable(𝒟, Delta, Gamma, Alpha, upsilon_k)

End-Adt: recursively end the type parameters
End-Cons: recursively end the type parameters and the fields
StrongEnd-Adt, StrongEnd-Cons: similar

strong reorganization: strong_endable: similar to endable, but using
strong-endability recursively.
strong reorganization: well_formed: just explore the types recursively.
```

Add a note saying that some of the rules are a bit coarse:
- for endability, we may ignore the type parameters that are used inside
  shared borrows or promised types
- for shared subtyping: we may relax the rules if the types
  appear inside shared borrows (we can relax the constraints about lifetimes appearing
  inside shared loans that are themselves inside shared borrows).
For now we decided to make pragmatic choices as we want to keep things simple while there
is no evidence that being more precise would unlock interesting use cases: we leave such
improvements to future work.

## Reference: LLBCA

For LLBCA, we will define the following:

`Adt T n^? cons alpha^?_i tau^?_j beta^?_i upsilon^?_j v_k`:
  - `n^?` is the constructor identifier (might be `emptyset` if the ADT has no constructor)
  - `cons` is a boolean indicating whether in BC we should see this as an ADT or as a
    constructor (influences ToBC)
  - `T` is a type (identifier)
  - `alpha^?_i` and `tau^?_j` are the initial lifetimes and type parameters (we use
    them for the shared view)
  - `beta^?_i` and `upsilon^?_j` are the current lifetimes and type parameters
  - `v_k` is the list of fields

```
ToBC-Adt
  ---
  |- Adt T n^? false alpha^?_i tau^?_j beta^?_i upsilon^?_j v_k ~>
    T<beta^?_j, upsilon^?_j>

ToBC-Cons
  forall k, |- v_k ~> mu_k
  ---
  |- Adt T n true alpha^?_i tau^?_j beta^?_i upsilon^?_j v_k ~>
     T.constructors[n]<beta^?_i, upsilon^?_j> mu_k

SharedSubtype-ADT
  𝒟, Delta, Gamma |- T<alpha^?_i, tau^?_j> <=^& T<alpha'^?_i, tau'^?_j>
  ---
  𝒟, Delta, Gamma |- Adt T n^? cons alpha^?_i tau^?_j beta^?_i upsilon^?_j v_k
    <=^& T<alpha'^?_i, tau'^?_j>

SharedSubtype-Cons
  𝒟, Delta, Gamma |- T<alpha^?_i, tau^?_j> <=^& T<alpha'^?_i, tau'^?_j>
  forall k,
    𝒟, Delta, Gamma |- v_k <=^& mu_k
  ---
  𝒟, Delta, Gamma |- Adt T n cons alpha^?_i tau^?_j beta^?_i upsilon^?_j v_k
    <=^& T.constructors[n]<alpha'^?_i, tau'^?_j> mu_k

Subtype-ADT
  𝒟[T] = T_d
  𝒟, Delta, Gamma |- T<beta^?_i, upsilon^?_j> <= T<beta'^?_i, upsilon'^?_j>

  forall k, 
    𝒟, Delta, Gamma, Lambda
      U loans_of({v_j | j < vec(v_j).length /\ j <> i })
      U loans_of({v'_j | j < i}) |- v_k <= v'_k

  forall m,
    n^? = some m =>
    forall k,
    𝒟, Delta, Gamma |- v'_k <=
      subst({T.lifetimes[i] -> beta'^?_i, T.typeVars[j] -> upsilon'^?_j}, T_d.constructors[m].fields[k])
  ---
  𝒟, Delta, Gamma, Lambda |- Adt T n^? cons alpha^?_i tau^?_j beta^?_i upsilon^?_j v_k
    <= Adt T n^? cons' alpha^?_i tau^?_j beta'^?_i upsilon'^?_j v'_k

Forgettable-ADT
  forall k,
    𝒟, Delta, Gamma, gamma^? |-_inside v_k <= bot
  ---
  𝒟, Delta, Gamma, gamma^? |-_inside
    Adt T n^? cons alpha^?_i tau^?_j beta^?_i upsilon^?_j v_k <= bot

Read, Write, Place-Proj: they allow diving into field of index `i`

moveable: an ADT is moveable if all the field values are moveable

no_lifetime_for:
  - explore the lifetime and type parameters of the Adt
  - recursively explore the values

endable: an ADT is endable if all the field values are endable

End-Adt: end the field values
```

## Mechanization

- define the declarations and declaration context 𝒟︀ but only define types for now
  (ignore functions)

- in the mechanization, in the BC types, a constructor will be identified by a type name
  and a constructor index

- a field projection will simply be an index (use the same path element/place projection
  as for tuple)

- `Value.WellFormed`: add the ADT case:
  `Adt T n^? cons alpha^?_i tau^?_j beta^?_i upsilon^?_j v_k`:
```
𝒟[T] = T_d

𝒟, Delta, Gamma |- T<alpha^?_i, tau^?_j> <= T<beta^?_i, upsilon^?_j>

match n^? with
| none => T.constructors.length = 0
| some n =>
  n < T_d.constructors.length /\
  forall k, 𝒟, Delta, Gamma, Lambda |- v_k <=
    subst({T.lifetimes[i] -> beta^?_i, T_d.typeVars[j] -> upsilon^?_j}, T_d.constructors[n].field[k])
```

- `Env.WellFormed`: add the assumption that all ADT declarations in 𝒟 are
   well formed type declaration (see above).

- Before fixing all the proofs, you will state and prove the following theorems
  (you will need them, or variants of them, for the proofs, and they're useful
  sanity checks):

**Moveability**:
If not present, prove a backward transport moveability theorem that states that
if `v.toBC` is moveable, then `v` is moveable (assuming the sim invariant - that is: the
lifetime context is well formed, `v.WellFormed`, etc.).

- after you finished updating the reference and ported the changes to the Lean
  mechanization: fix the proofs. When fixing the proofs, you're not allowed
  to modify the rules or the invariants.

- report any semantic blocker to me (unprovable theorems, for which you will
  give me minimum counter examples).
- you're allowed to update all intermediate theorems/helpers that are introduced
  only for the purpose of doing the proofs. Do not modify the top level theorems
  (the assignment and reorganization simulation theorems) by, for instance,
  adding assumptions.
- ask me if there is anything unclear or ambiguous.
- Don't forget to dispatch a reviewer after you've updated the reference, then after
  you've ported the reference to Lean (and before you start fixing the proofs).


**Update**:
The forget clauses will be of the shape:
`forget_clause ::= dead(alpha^?) |- a : Forget | |- a : emptyset`

`dead(alpha^?) |- a : Forget` means `a` is forgettable under the assumption
`alpha^?` is dead.

Of course, all the `alpha^?` used in such clauses must be bound.

You will update the well-formed forgettability conditions to check that these
assumptions are enough to assume all the fields in all the constructors
are forgettable. You will essentially need to define `WfForget` that follows
`Forgettable` but has a different premise for the variable case (if we want to prve
`alpha^? |-_inside a <= bot` then we need to have clause `beta^? |-_inside a : Forget`
such that `alpha^? <= beta^?`).

**Update**:

It seems `Forgettable` does not need to thread the lifetime:
you will update `Forgettable` to not thread the lifetime. And we will keep the well-formed
forgettability conditions as they are (no need for `WfForget`), simply we will update the
type variable context `Delta` to not simply have clauses `a: Forget` but
`a : Forget_inside` (forgettability is conditional on whether we are behind an indirection
- and we will use the same clauses in the ADT top-level declaration), and you will
correspondingly update the `Forgettable-Var` rule:
```
Forgettable-Var
  delta |- a : Forget_inside'
  inside' => inside
  ----
  Delta, Gamma |-_inside a <= bot
```

You will need to update the type variable context well-formedness in `Env.WellFormed`
to take this boolean into account (in the `tyVarsForget` clause).

In your plan, you will put that: after updating the reference, you will first update
`Forgettable` and the `a : Forget` clauses in the Lean mechanization, then update the
proofs, and ping me.
Then, after I validate you will propagate the changes related to ADTs from
the reference to Lean and update the proofs.
