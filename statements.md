# Statements

## BC
### Grammar
Add below Rvalues and above Declarations:
```
s ::= // statement
  p = rv // assignment
  abort // stop execution
  free p // free a box
  p = f<vec<alpha>, vec<tau>>(vec<op>) // function call
  return // return
  break n
  continue n
  nop
  switch op { | lit_i -> block_i (| _ -> block)^? } // switch with default branch (includes if then else)
  match p { | Cons_i -> block_i  } // match
  loop { block }

block ::= // block (a list of statements)
  [] // empty
  s :: block // sequence
```

Update the function declaration to the following:
```
fn f<vec(alpha), vec(a)>(vec(x_args): vec(tau)) -> tau { let (vec(x_local) : vec(tau)); block } where
  vec(move_clause) // similar to type declarations
  vec(forget_clause) // similar to type declarations
  vec(lifetime_constraints) // similar to type declarations
```
Once we update the mechanization: we will need to add function declarations to the
declaration context.

The move and forget clauses

```
inductive Statement where
| Assign (Place, Rvalue)
| Abort
| Free(Place)
| Call(dest:Place, FunId, generics: GenericArgs, args: List Operand)
| Return
| Break(Nat)
| Continue(Nat)
| Nop
| Switch(Operand, branches: List (Val, Block), fallback: Option Block)
| Match(Place, branches: List (Nat, Block), fallback: Option Block)
| Loop(Block)

def Block := List Statement

structure FunDecl where
  id : Name -- like for the ADTs
  types : List TypeVar
  inputs : List (Name, Type)
  output : Type
  locals : List (Name, Type) -- does not include the special output var
  body : Block
```

Remark: it's ok to replace the uses of Block by `List Statement` in the definition
of `Statement`, so as to avoid mutually recursive definitions, then define
`abbrev Block := List Statement` afterwards.

### Function Declarations
We'll add a section "Functions Declarations" just after "Type Declarations".

Similarly to type declarations, we equip function declarations `f_d` with the following helpers:
- `f_d.lifetimes`
- `f_d.typeVars`
- `f_d.inputs` (list of pairs (input name, type))
- `f_d.output`: a type
- `f_d.locals`: list of local variables (name, type)
- `f_d.body`: the function body (a block)
- `f_d.move`: moveability clauses
- `f_d.forget`: forgettability clauses
- `f_d.lifetimeConstraints`

A function is well-formed under the following conditions:
- all lifetime variables have names that are pairwise distinct
- all type variables have names that are pairwise distinct
- all input and local variables have names that are pairwise distinct and that
  are distinct from the name "@out" (reserved for the output variable)
- all lifetimes and type variables refered by the input/output/local variable
  types are bound in the function declaration

Similarly to type declarations, we will only manipulate well-formed declaration
contexts (in which the type declarations and function declarations are well-formed).

### Semantics

Statement evaluation will have the following outcomes
(noted `r` for `result`):
- unit, noted `()` (successful evaluation)
- abort (abort program)
- return
- continue n
- break n

It will evaluate to a set of pairs `(result, (Gamma, environment)^?)` that we note `Out`.
The lifetime context and the environment are optional: they must always be present, but when the result is `abort`.

Statement/block evaluation looks like this:
```
D, Delta, Gamma, Omega |- s downarrow Out
D, Delta, Gamma, Omega |- block downarrow Out
```

`Eval-Assign`: already defined, but will need to be lifted to proper statement evaluation:
the output result is always unit.

```
Eval-Abort
  D, Delta, Gamma, Omega |- abort downarrow abort, emptyset

Eval-Return
  D, Delta, Gamma, Omega |- return downarrow return, Gamma, Omega

Eval-Break
  D, Delta, Gamma, Omega |- break n downarrow break n, Gamma, Omega

Eval-Continue
  D, Delta, Gamma, Omega |- continue n downarrow continue n, Gamma, Omega

Eval-Nop
  D, Delta, Gamma, Omega |- nop downarrow (), Gamma, Omega
  
Eval-Free
  D, Delta, Gamma, Omega |- p =>^mut box tau, pi
  D, Delta, Gamma, emptyset |-_false tau <= bot
  D |- tau_b ~ box tau
  |- Omega_1[pi] <- bot(tau_b) = Omega_2
  ----
  D, Delta, Gamma, Omega |- free p downarrow (), Gamma, Omega_2

Eval-Switch
  D, Delta, Gamma, Omega |- op downarrow tau_lit, Omega'
  -- Check exhaustiveness of branches
  block_other^? = emptyset => forall v_lit : tau_lit, exists i, v_lit = lit_i
  forall i, D, Delta, Gamma, Omega' |- block_i downarrow Out_i /\ Out_i included in Out
  forall block_other, block_other^? = block_other =>
    forall i, D, Delta, Gamma, Omega' |- block_other downarrow Out_other /\ Out_other included in Out
  ---
  D, Delta, Gamma, Omega |- switch op { | lit_i -> block_i (| _ -> block_other)^? } downarrow Out

Eval-Match
  Gamma, Omega |- p =>^immut tau_p, pi
  D, Delta, Gamma |- tau_p <= T<vec(alpha_i), vec(tau_i)>
  D[T] = T_d
  -- Check exhaustiveness of branches
  block_other^? = emptyset => forall Cons in T_d.constructor, exists i, Cons_i = Cons
  -- Branch evaluation (we start from an environment in which we substitute the
  -- value at p with the proper constructor)
  sigma = { T_d.lifetimes[i] -> alpha_i, T_d.typeVars[i] -> tau_i }
  forall i,
    Omega[pi] <- T.Cons_i<vec(alpha), vec(tau)> (sigma(T_d.fields[Cons_i])) = Omega_i /\
    D, Delta, Gamma, Omega_i |- block_i downarrow Out_i /\ Out_i included in Out
  forall block_other, block_other^? = block_other =>
    forall i, D, Delta, Gamma, Omega |- block_other downarrow Out_other /\ Out_other included in Out
  ---
  D, Delta, Gamma, Omega |- match p { | Cons_i -> block_i (| _ -> block)^?  } downarrow Out

Eval-Loop
  -- (Gamma_f, Omega_f) is a fixed-point
  -- Condition on entry
  Gamma <= Gamma_f
  D, Delta, Gamma |- Omega <= Omega_f
  -- Exit condition
  D, Delta, Gamma_f, Omega_f |- body downarrow Out
  forall (r', Gamma', Omega') in Out,
    r' <> () /\
    (r' = continue 0 =>
     Gamma' <= Gamma_f /\
     D, Delta, Gamma' |- Omega' <= Omega_f)
  -- Filter the environments and lift the results
  Out' = { (r', Omega^?) | (r, Omega^?) in Out /\ lift r = r' }
  -------
  D, Delta, Gamma, Omega |- loop body downarrow Out'

where:
  lift (break 0) = unit
  lift (continue (n + 1)) = continue n
  lift (break (n + 1)) = break n
  lift abort = abort
  lift return = return

where:
  Gamma <= Gamma' ::= // define this in the lifetimes section
    (forall alpha, Gamma |- alpha => Gamma' |- alpha) /\
    (forall alpha, Gamma |- frozen(alpha) => Gamma' |- frozen(alpha)) /\
    (forall alpha beta, Gamma |- alpha <= beta => Gamma' |- alpha <= beta)

We leave `lift (continue 0)` and `lift ()` undefined on purpose.

Eval-Call
    D[f] = f_d // lookup the function declaration
    length(alpha_i) = f_d.lifetimes.length
    length(tau_j) = f_d.typeVars.length
    length(op_k) = f_d.inputs.length
        
    // We satisfy the declared constraints
    sigma = { f_d.lifetimes[i] -> alpha_i, f_d.typeVars[j] -> tau_j }
    forall i < length(alpha_i), Gamma |- alpha_i
    forall j < length(tau_j), Gamma |- tau_j
    forall C in sigma(f_d.lifetimeConstraints), Gamma |- C
    forall (a : Move) in f_d.move, Delta |- moveable sigma(a)
    forall (a : Forget_inside) in f_d.move, D, Delta, Gamma |-_inside sigma(a) <= bot
    
    // Evaluate the inputs
    forall 0 < k <= length(op_k), D, Delta, Gamma, Omega_(k-1) |- op_k downarrow v_k, Omega_k
    forall 0 < k <= length(op_k), D, Delta, Gamma |- v_k <= f_d.inputs[k]
    
    // Write to the destination
    tau_out = sigma(f_d.output)
    n = length(op_k)
    Gamma, Omega_n |- p =>^mut tau_dest, pi_dest
    D, Delta, Gamma, emptyset |-_false tau_dest <= bot
    D |- tau_out ~ tau_dest
    |- Omega_n[pi_dest] <- tau_out = Omega'
    
    // The output set contains the output environment with () but also
    // abort (the function is allowed to abort).
    Out = { (abort, emptyset), ((), Omega') }
    ---------
    D, Delta, Gamma, Omega_0 |- p = f<alpha_i, tau_j>(op_k) downarrow Out

Eval-Block-Empty
  // We are always allowed to reorganize
  D, Delta |- Gamma, Omega ⇛ Gamma', Omega'
  ------
  D, Delta, Gamma, Omega |- [] downarrow (), Gamma', Omega'

Eval-Block-Seq
  // We are always allowed to reorganize
  D, Delta |- Gamma, Omega ⇛ Gamma', Omega'
  // Evaluate the first statement
  D, Delta, Gamma', Omega' |- s downarrow Out
  // Continue evaluation of the block
  forall (r_i, state^?) in Out,
    (r_i = () =>
     exists Gamma_i Omega_i, state^? = (Gamma_i, Omega_i) /\
     D, Delta, Gamma_i, Omega_i |- block downarrow Out_i) /\
    (r_i <> () -> Out_i = {(r_i, state^?)})
  Out' = U_i Out_i
  -----
  D, Delta, Gamma, Omega |- s; block downarrow Out'
```

### Borrow-checking
**Borrow-checking** (put this in the same section as "Function Declarations"):
We define what it means for a function to borrow-check. In the simulation proof,
in addition to well-formedness, we will assume that all functions in the declaration
context successfully borrow-check.

We define successful borrow-checking as follows:
```
Delta = { f_d.typeVars, 
Gamma = { live = f_d.lifetimes; frozen = f_d.lifetimes; constraints = f_d.lifetimeConstraints}
// We assume the input values are in the environment and the locals are non-initialized
// Note that we should put the variables in reverse order: the beginning of the
// environment is the bindings on the right, while the end is the bindings on the left.
// That is we want to have something like this: Omega = x_n -> ..., x_(n-1) -> ...
Omega = vec(f_d.locals.name) -> vec(bot(f_d.locals.type)), vec(f_d.inputs.name) -> f_d.inputs.type, @out -> bot(f_d.output)

D, Delta, Gamma, Omega |- f_d.body downarrow Out

forall (r, state^?) in Out,
  // Either we aborted
  r = abort \/
  // Or we successfully reached a return
  (r = return /\
   exists Gamma' Omega', state^? = (Gamma', Omega') /\
   // all local variables are
   (forall x in f_d.locals U f_d.inputs, Omega'[x].isBottom bottom) /\
   // but the output variable
   exists tau_out, Omega'[@out] = tau_out /\
   // The output type has the expected type
   D, Delta, Gamma' |- tau_out <= f_d.output /\
   // The lifetime constraints are preserved
   Gamma' <= Gamma
```

**DONE**:

Function declarations:
- all types in inputs/locals/output are well-formed
- no empty lifetime in the inputs/output types

## LLBCA

I now want to add the statement/block evaluation rules to LLBCA and extend the
simulation proofs accordingly.

The statement/block evaluation will be parameterized by a fuel index: we need this because
functions might diverge (either because of infinite or because of infinite recursion).
Statement evaluation will have the same outcomes as in BC *and additionally*
`out_of_fuel` (when the fuel index is exhausted).

As LLBCA evaluation is concrete, statement/block evaluation will evaluate to a single
outcome rather than a set of outcomes.

Statement/block evaluation looks like this (note the fuel index):
```
D, Delta, Gamma, Omega |-_n s downarrow o
D, Delta, Gamma, Omega |-_n block downarrow o
```

We define forward simulation for statement evaluation as follows (this one
is for statements, and forward simulation for blocks is similar):
```
Simulation D Delta Gamma n Omega_l s Omega_r :=
  SimInvariant D Delta Gamma Omega_l ->
  Omega_l.toBC Omega_r ->
  D, Delta, Gamma, Omega_r |- s downarrow Out ->
  exists out,
  D, Delta, Gamma, Omega_l |-_n s downarrow out ->
  match out with
  | out_of_fuel -> True
  | abort -> abort in Out
  | (r, Gamma', Omega'_l) ->
    SimInvariant D Delta Gamma' Omega'_l /\
    exists Omega'_r,
    Omega'_l.toBC Omega'_r /\
    (r, Gamma', Omega'_r) in Out
```

You will prove a fuel monotonicity theorem:
```
n <= m ->
r <> out_of_fuel ->
D, Delta, Gamma, Omega_l |-_n s downarrow r state^? ->
D, Delta, Gamma, Omega_l |-_m s downarrow r state^?
```

`Eval-Assign`: already defined, but will need to be lifted to proper statement evaluation:
like in BC the output result is always unit.

```
Eval-Assign
  ...

Eval-Abort
  D, Delta, Gamma, Omega |-_n abort downarrow abort

Eval-Return
  D, Delta, Gamma, Omega |-_n return downarrow return, Gamma, Omega

Eval-Break
  D, Delta, Gamma, Omega |-_n break n downarrow break n, Gamma, Omega

Eval-Continue
  D, Delta, Gamma, Omega |-_n continue n downarrow continue n, Gamma, Omega

Eval-Nop
  D, Delta, Gamma, Omega |-_n nop downarrow (), Gamma, Omega
  
Eval-Free
  D, Delta, Gamma, Omega |- p =>^mut box tau, pi
  D, Delta, Gamma, emptyset |-_false tau <= bot
  D |- tau_b ~ box tau
  |- Omega_1[pi] <- bot(tau_b) = Omega_2
  ----
  D, Delta, Gamma, Omega |-_n free p downarrow (), Gamma, Omega_2

Eval-Switch-Branch
  D, Delta, Gamma, Omega |- op downarrow lit_i, Omega'
  D, Delta, Gamma, Omega' |-_n block_i downarrow out
  ---
  D, Delta, Gamma, Omega |-_n switch op { | lit_i -> block_i (| _ -> block_other)^? } downarrow out

Eval-Switch-Fallback
  D, Delta, Gamma, Omega |- op downarrow lit, Omega'
  forall i, lit_i <> lit
  D, Delta, Gamma, Omega' |-_n block_other downarrow out
  ---
  D, Delta, Gamma, Omega |-_n switch op { | lit_i -> block_i | _ -> block_other } downarrow out

// For the simulation theorem, we will have to prove that the LLBCA environment
// is in relation with the BC environment after we updated the view we have over
// the ADT (should be straightforward).
Eval-Match-Branch
  Gamma, Omega |- p =>^immut Adt T n_l cons alpha^?_i tau_j v_k
  D, Delta, Gamma, Omega_i |- block_i downarrow out
  ---
  D, Delta, Gamma, Omega |-_n match p { | Cons_n_l -> block_l (| _ -> block_other)^?  } downarrow out

Eval-Match-Fallback
  Gamma, Omega |- p =>^immut Adt T n cons alpha^?_i tau_j v_k
  forall l, n <> n_l
  D, Delta, Gamma, Omega_i |- block_other downarrow out
  ---
  D, Delta, Gamma, Omega |-_n match p { | Cons_n_l -> block_l | _ -> block_other  } downarrow out

// Loop evaluation decreases fuel
Eval-Loop-OutOfFuel
  ---
  D, Delta, Gamma, Omega |-_0 loop body downarrow out_of_fuel

Eval-Loop-Continue
  D, Delta, Gamma, Omega |-_n body downarrow continue 0, Gamma', Omega'
  D, Delta, Gamma', Omega' |-_n loop body downarrow out
  ---
  D, Delta, Gamma, Omega |-_(n+1) loop body downarrow out

Eval-Loop-Exit
  D, Delta, Gamma, Omega |-_n body downarrow out
  lift out = out'
  ---
  D, Delta, Gamma, Omega |-_0 loop body downarrow out'
  
where:
  lift out_of_fuel ::= out_of_fuel
  lift abort ::= abort
  lift (continue n+1, Gamma, Omega) ::= continue n, Gamma, Omega
  lift (break 0, Gamma, Omega) ::= (), Gamma, Omega
  lift (break n+1, Gamma, Omega) ::= break n, Gamma, Omega
  lift (return, Gamma, Omega) ::= return, Gamma, Omega

We leave `lift (continue 0)` and `lift ()` undefined on purpose.

// Function call evaluation decreases the fuel.
// Note that we do not fully define sigma: it should just be injective, and satisfy
// some constraints. This is important, because this allows us to substitute the
// lifetime variables that appear inside the function body (the lifetime parameters
// of the inner function calls) - we will likely need to pick sigma so that these
// lifetimes do not collide with the lifetimes already in the environment.
Eval-Call-OutOfFuel
  D, Delta, Gamma, Omega |-_0 p = f<alpha_i, tau_j>(op_k) downarrow out_of_fuel

Eval-Call-Body-Return
  D[f] = f_d // lookup the function declaration
  length(alpha_i) = f_d.lifetimes.length
  length(tau_j) = f_d.typeVars.length
  length(op_k) = f_d.inputs.length

  // The substitution
  sigma injective
  forall i < f_d.lifetimes.length, sigma(f_d.lifetimes[i]) = alpha_i
  forall j < f_d.typeVars.length, sigma(f_d.typeVars[j]) = tau_j

  // Evaluate the inputs
  forall 0 < k <= length(op_k), D, Delta, Gamma, Omega_(k-1) |- op_k downarrow v_k, Omega_k
  forall 0 < k <= length(op_k), D, Delta, Gamma |- v_k <= f_d.inputs[k]

  // Evaluate the body
  D, Delta, Gamma, Omega_n |- sigma(body) downarrow return, Gamma', Omega'
  forall x -> v in Omega'.currentFrame, D, Delta, Gamma |-_false v <= bot
  
  // Pop the frame
  Omega'' = Omega.popFrame
  
  // Write to the destination
  n = length(op_k)
  Gamma, Omega'' |- p =>^mut tau_dest, pi_dest
  D, Delta, Gamma', emptyset |-_false tau_dest <= bot
  D |- tau_out ~ tau_dest
  |- Omega''[pi_dest] <- tau_out = Omega'''
  ---------
  D, Delta, Gamma, Omega_0 |-(n+1) p = f<alpha_i, tau_j>(op_k) downarrow (), Gamma', Omega''

where:
  Omega.popFrame recurses into Omega, turning every binding into an anonymous
  binding, until we reach the first Frame element, that we pop (stopping there)

Eval-Call-Body-Stop
  D[f] = f_d // lookup the function declaration
  length(alpha_i) = f_d.lifetimes.length
  length(tau_j) = f_d.typeVars.length
  length(op_k) = f_d.inputs.length

  // The substitution
  sigma injective
  forall i < f_d.lifetimes.length, sigma(f_d.lifetimes[i]) = alpha_i
  forall j < f_d.typeVars.length, sigma(f_d.typeVars[j]) = tau_j

  // Evaluate the inputs
  forall 0 < k <= length(op_k), D, Delta, Gamma, Omega_(k-1) |- op_k downarrow v_k, Omega_k
  forall 0 < k <= length(op_k), D, Delta, Gamma |- v_k <= f_d.inputs[k]

  // Evaluate the body
  D, Delta, Gamma, Omega_n |- sigma(body) downarrow out
  out.isAbort \/ out.isOutOfFuel
  ---------
  D, Delta, Gamma, Omega_0 |-(n+1) p = f<alpha_i, tau_j>(op_k) downarrow out

Eval-Block-Empty
  // We are always allowed to reorganize
  D, Delta |- Gamma, Omega ⇛ Gamma', Omega'
  ------
  D, Delta, Gamma, Omega |- [] downarrow (), Gamma', Omega'

Eval-Block-Seq-Continue
  // We are always allowed to reorganize
  D, Delta |- Gamma, Omega ⇛ Gamma', Omega'
  // Evaluate the first statement
  D, Delta, Gamma', Omega' |-_n s downarrow (), Gamma'', Omega''
  // Continue evaluating the block
  D, Delta, Gamma'', Omega'' |-_n s downarrow out
  -----
  D, Delta, Gamma, Omega |- s; block downarrow out

Eval-Block-Seq-Exit
  // We are always allowed to reorganize
  D, Delta |- Gamma, Omega ⇛ Gamma', Omega'
  // Evaluate the first statement
  D, Delta, Gamma', Omega' |- s downarrow out
  not out.isUnit
  -----
  D, Delta, Gamma, Omega |- s; block downarrow out
```

You will update the reference then the Lean rules, then dispatch a reviewer
to make sure they are aligned. Ask me about any ambiguity/anything that is unclear.

Once you've done all this you will ask for my validation.
Then we will update the proofs.
The goal is to prove simulation theorems (see definition of `Simulation` above)
for statements and blocks (the proof will be mutually recursive).

The hard proof should be about function calls: you will plan this carefully,
but the `Eval-Call` rule should match the property given by borrow-checking,
while the way we freeze lifetimes before entering a function should give us
the framing rules we need. Note that you will have to pick the substitution
carefully when substituting the lifetimes inside the function body (we will
likely want them not to collide with any of the existing lifetimes).

As before: after you start updating the proofs, you are not allowed to modify
the rules, invariants, or top-level theorem statements. Report any blocker.
You will do the proofs by dispatching agents (Opus 5 1M as before).
During the proofs: if you encounter a blocker (something that you can genuinely
not prove - typically a theorem that admits a counter-example), leave a documented
sorry then move on.

**Update**:
c: `Gamma_body` should be `Gamma` with all lifetimes frozen.
Then, after we pop the frame: we unfreeze the lifetimes (we set the frozen
lifetimes to `Gamma.frozen`).
d: yes, we should move the value contained by `@out`. Also, we should update BC's
borrow-checking to require that the output type is moveable (otherwise we can't move the
value!).
e:

**Update**:
For borrow-checking:
- remove the moveability condition about `f_d.output`, that you will put in the
  well-formedness conditions
- in particular don't require `tau_out` moveable (we can always apply the subtyping
  step to `tau_out` to get exactly `f_d.output` so it's fine).

In LLBCA:
- update Eval-Free to push an anonymous value containing the value *inside* the box
  (as if we did `*p := bot`): the box disappears, but we may still need to track
  the borrows inside the box.

Remove the fallback branch from `match` (and the corresponding evaluation cases),
both for BC and LLBCA. Only keep it in `switch`.

Eval-Call-Body-Return: I think you should swap the premises
`Omega_e = Omega_c, Frame, Omega_m` and `... <= Omega_e` (would be easier to understand).

**Update**:
- For LLBCA Eval-Free: remove the premise tau <= bot (this is redundant with v <= bot).
