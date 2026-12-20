module

public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Moveable
public import BorrowCheck.LLBCA.Reorganization


@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

mutual
/-- Recursive local consistency obligations for LLBCα values.

    Besides the LLBCα-specific obligations, every BC type an LLBCα value carries
    (loan and borrow annotations, the type arguments of an ADT, the
    type recorded by a bottom, the visible type of a function pointer, the type a
    type variable stands for, the type arguments of a function pointer) is
    required to be well formed in BC (`BC.Ty.WellFormed`, which only admits
    free lifetimes outside function-pointer binders). -/
@[typst "plocalwf" [true, true, true, true, true, true] false]
def Value.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v : Value) (allowDead : Bool := false) : Prop :=
  match v with
  | .lit _ _ => True
  | .var name v =>
      ∃ τ, Δ.types name = some τ ∧
        v.WellFormed D Δ Γ Α true ∧ HasType D Δ Γ Α v τ ∧ v.Frozen Γ ∧
        BC.Ty.WellFormed D Δ.toBC τ ∧
        /- BC only ever sees the opaque `a`, so the forget constraints declared for
           the type variable are the sole link to the concrete value it stands for:
           record here that the concrete value satisfies them. -/
        (TyVarForget Δ name → Forgettable D Δ Γ ∅ false v) ∧
        (TyVarCopy Δ name → BC.Copyable D Δ.toBC τ)
  | .tuple vs => Values.WellFormed D Δ Γ Α vs allowDead
  | .mutLoan vis _ α₀ α τ_f τs =>
      BC.LftLe Γ (some α₀) (some α) ∧
      /- A hidden loan is invisible to BC, so it may only exist while its current
         lifetime is dead; outside reorganization every lifetime a value mentions
         is live, hence every loan is visible. -/
      (vis = false → BC.LftDead Γ (some α)) ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .mutBorrow _ α₀ α τ_p_0 τ_p v =>
      BC.LftLe Γ α (some α₀) ∧
      CompatType D v τ_p ∧
      -- the current promise stays below the pinned initial one
      BC.Subtype D Δ.toBC Γ ∅ τ_p τ_p_0 ∧
      /- The borrowed value sits behind a borrow indirection, so `Α` is
         filtered, exactly as in `Subtype-MutableBorrow`. -/
      v.WellFormed D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) allowDead ∧
      BC.Ty.WellFormed D Δ.toBC τ_p
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
      BC.Compat D τ_p τ_c ∧ BC.LftDead Γ α ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      /- The current promise stays below the pinned initial one, and the pinned
         initial current view stays below the current one: `Subtype-DeadMutableBorrow`
         moves `τ_p` contravariantly and `τ_c` covariantly. -/
      BC.Subtype D Δ.toBC Γ ∅ τ_p τ_p_0 ∧
      BC.SharedSubtype D Δ.toBC Γ τ_c_0 τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_c_0 ∧
      /- A retained value is constrained as the value of a bottom. -/
      (match v? with
       | none => True
       | some v =>
          Forgettable D Δ Γ Α false v ∧ CompatType D v (.mutBorrow α τ_p τ_c) ∧
          v.WellFormed D Δ Γ Α allowDead)
  | .cyclicMutLoan vis _ Α_c α τ_f τs =>
      /- The cyclic loan has no initial lifetime: the borrow it belongs to has
         already ended. As for an ordinary mutable loan, hiding it from BC is
         only allowed while its current lifetime is dead. -/
      (vis = false → BC.LftDead Γ α) ∧
      /- Coverage of the stored set: the cycle's content is checked under `Α_c`
         and is written back at this loan's place when the cycle is dissolved, so
         every member of `Α_c` must be covered here, exactly as the lifetime of a
         hidden shared loan would be. -/
      (∀ γ, some γ ∈ Α_c →
        (allowDead ∧ BC.LftDead Γ (some γ)) ∨
        ∃ x ∈ Α, BC.LftLe Γ (some γ) x ∧ ¬ BC.LftDead Γ x) ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .cyclicMutBorrow _ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      /- Only compatibility: `Subtype-CyclicMutableBorrow` moves `τ_p` and `τ_c`
         to arbitrary *compatible* types, so no subtyping relation between them
         is preserved. The typing link is cross-value and lives in
         `Env.WellFormed.cmbToCml`: `v` is typed at the matching cyclic mutable
         loan's base future type. -/
      BC.Compat D τ_p τ_c ∧
      BC.LftDead Γ β ∧
      /- Subtyping, not mere compatibility: `Subtype-CyclicMutableBorrow` moves
         `τ_c` covariantly and leaves `v` alone, so `v.toBC ≤ τ_c ≤ τ'_c`
         survives the step. Note this subsumes the `CompatType` conjunct that
         the mutable-borrow clause above carries. -/
      HasType D Δ Γ ∅ v τ_c ∧
      /- `v` is the *borrowed* value the cyclic pair retains in place, and
         `Subtype-CyclicMutableBorrow` leaves it untouched, so the enclosing
         `Α` is dropped: the content is checked under the set `Α_c` stored in
         the cyclic pair. -/
      v.WellFormed D Δ Γ Α_c true ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      -- the pinned initial views bound the current ones, as for `DMB`
      BC.Subtype D Δ.toBC Γ ∅ τ_p τ_p_0 ∧
      BC.SharedSubtype D Δ.toBC Γ τ_c_0 τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_c_0
  | .pinnedMutBorrow _ α₀ β τ_p_0 τ_p τ_c v =>
      BC.Subtype D Δ.toBC Γ ∅ τ_p τ_p_0 ∧
      BC.Compat D τ_p τ_c ∧
      HasType D Δ Γ ∅ v τ_c ∧
      /- As for the cyclic mutable borrow, `Subtype-PinnedMutableBorrow`
         leaves the content fixed, so it is checked permissively. -/
      v.WellFormed D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) true ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      BC.LftDead Γ β
  | .virtualMutLoan α₀ α v τ_f τs =>
      v.WellFormed D Δ Γ Α allowDead ∧
      BC.LftLe Γ (some α₀) (some α) ∧
      HasType D Δ (Γ.killOpt (some α₀)) Α v τ_f ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      Forgettable D Δ Γ ∅ true v ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .fakeMutLoan _ v => v.WellFormed D Δ Γ Α allowDead
  | .shrLoan vis _ α v =>
      /- If the loan is hidden, then either: it is dead (and `allowDead` is true),
         or it is subsumed. -/
      (vis = false →
        (allowDead ∧ BC.LftDead Γ α) ∨
        ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ) ∧
      v.WellFormed D Δ Γ (if vis then insert α Α else Α) allowDead
  | .shrBorrow _ α₀ τ₀ α τ =>
      BC.LftLe Γ α (some α₀) ∧ BC.SharedSubtype D Δ.toBC Γ τ₀ τ ∧
      BC.Ty.WellFormed D Δ.toBC τ₀ ∧ BC.Ty.WellFormed D Δ.toBC τ
  | .deadShrBorrow α τ₀ τ v? =>
      BC.LftDead Γ α ∧ BC.Ty.WellFormed D Δ.toBC τ ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ ∧ BC.Ty.WellFormed D Δ.toBC τ₀ ∧
      /- A retained value is constrained as the value of a bottom. -/
      (match v? with
       | none => True
       | some v =>
          Forgettable D Δ Γ Α false v ∧ CompatType D v (.shrBorrow α τ) ∧
          v.WellFormed D Δ Γ Α allowDead)
  | .resBorrow res _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      BC.LftLe Γ (some α₀) (some α) ∧
      BC.LftLe Γ β (some β₀) ∧
      BC.LftLe Γ (some α₀) (some β₀) ∧
      (res = false → BC.LftDead Γ (some α)) ∧
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) τ_p τs ∧
      BC.Compat D (latestFuture τ_p τs) τ_f ∧
      -- the current future type stays below the pinned initial one
      BC.Subtype D Δ.toBC Γ ∅ τ_f τ_f_0 ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.Ty.WellFormed D Δ.toBC (.resBorrow α τ_p β τ_f) ∧
      v_b.WellFormed D Δ Γ Α allowDead ∧
      HasType D Δ Γ Α v_b (.mutBorrow β τ_f τ_p)
  | .cyclicResBorrow _ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      BC.LftLe Γ β (some β₀) ∧
      /- Coverage of the stored set, as for the cyclic mutable loan; the CRL
         content is entered by dereferencing this borrow, which requires the
         capability to be below `β₀`, hence the filter. In particular every live
         member of `Α_c` is below `β₀`. -/
      (∀ γ, some γ ∈ Α_c →
        (allowDead ∧ BC.LftDead Γ (some γ)) ∨
        ∃ x ∈ BC.LftSet.filterLe Γ (some β₀) Α,
          BC.LftLe Γ (some γ) x ∧ ¬ BC.LftDead Γ x) ∧
      BC.Compat D τ_f (latestFuture τ_p τs) ∧
      -- the current future type stays below the pinned initial one
      BC.Subtype D Δ.toBC Γ ∅ τ_f τ_f_0 ∧
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) τ_p τs ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .resLoan res _ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      BC.LftLe Γ α (some α₀) ∧
      BC.LftLe Γ (some β₀) β ∧
      BC.LftLe Γ (some α₀) (some β₀) ∧
      v_c.WellFormed D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) allowDead ∧
      CompatType D v_c τ_p ∧ BC.Compat D τ_p τ_f ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      (res = false →
        BC.LftDead Γ α ∧ HasType D Δ Γ ∅ v_c τ_p ∧
          Forgettable D Δ Γ ∅ true v_c) ∧
      (vis = false → BC.LftDead Γ β) ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.LftDead Γ α ∧
      BC.Ty.WellFormed D Δ.toBC (.resLoan α τ_p τ_c β τ_f) ∧
      v_l.WellFormed D Δ Γ Α allowDead ∧
      HasType D Δ Γ Α v_l (.mutLoan β τ_f)
  | .cyclicResLoan vis _ Α_c β₀ β τ_f τs v_c =>
      BC.LftLe Γ (some β₀) (some β) ∧
      (vis = false → BC.LftDead Γ (some β)) ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      -- the retained content is checked under the set `Α_c` stored in the cyclic pair
      v_c.WellFormed D Δ Γ Α_c true ∧
      Forgettable D Δ Γ ∅ true v_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .box v => v.WellFormed D Δ Γ Α allowDead
  /- `doc/Proofs/llbca.typ`, § Self-referential values, *Well-formed ADT values*. -/
  | .adt T n cons αs? τs vs ηs ζ φ =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        (cons = true ↔ αs? = none) ∧
        (∀ αs' θ'₀, αs? = some (αs', θ'₀) → αs'.length = T_d.lifetimes.length ∧
          (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
            θ'₀ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
            αs₀.length = T_d.lifetimes.length ∧ τs₀.length = T_d.typeVars.length) ∧
          BC.Ty.WellFormed D Δ.toBC θ'₀ ∧
          BC.SharedSubtype D Δ.toBC Γ θ'₀ (.adt T (αs'.map BC.LftVar.ofOpt) τs)) ∧
        τs.length = T_d.typeVars.length ∧
        n < T_d.constructors.length ∧
        (cons = true → ηs = [] ∧ ζ = none ∧ φ = false) ∧
        (cons = false → ηs.length = (T_d.ctorExists n).length ∧ ηs.Nodup ∧
          (ζ ≠ none → ηs ≠ [])) ∧
        let αs := if cons then List.replicate T_d.lifetimes.length none
          else (αs?.map Prod.fst).getD []
        let γs := if cons then List.replicate (T_d.ctorExists n).length none
          else ηs.map some
        let τf := T_d.fieldTypesExists n αs τs γs
        vs.length = τf.length ∧
        -- the field values always have the declared layout
        (∀ k (hk : k < vs.length) (hk' : k < τf.length),
          CompatType D vs[k] τf[k]) ∧
        /- Unless the value is seen as a constructor application in
           BC, the fields also have the declared type. -/
        (cons = false →
          ∀ k (hk : k < vs.length) (hk' : k < τf.length),
            HasType D Δ (Γ.killOpt ζ) Α vs[k] τf[k]) ∧
        Values.WellFormed D Δ Γ Α vs allowDead ∧
        ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  /- A set of variants: the actual constructor is not among the other variants,
     the set of the other variants completed with the actual constructor at its
     declared field types is a well-formed BC type (which gives the arity and
     layout of the other variants: their types are only constrained by their
     layout, see `Subtype-Variants`), and the fields have the declared layout, as
     for a constructor application. -/
  | .variants T n τs vs V =>
      BC.Variants.lookup V n = none ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        n < T_d.constructors.length ∧
        BC.Ty.WellFormed D Δ.toBC
          (.variants T τs (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs)))) ∧
        ∀ τf, T_d.fieldTypes n T_d.emptyLftArgs τs = τf →
          vs.length = τf.length ∧
          ∀ k (hk : k < vs.length) (hk' : k < τf.length),
            CompatType D vs[k] τf[k]) ∧
      Values.WellFormed D Δ Γ Α vs allowDead
  | .bot none τ => BC.Ty.WellFormed D Δ.toBC τ
  | .bot (some v) τ =>
      Forgettable D Δ Γ Α false v ∧
      CompatType D v τ ∧
      v.WellFormed D Δ Γ Α allowDead ∧
      BC.Ty.WellFormed D Δ.toBC τ
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.WellFormed D Δ Γ Α allowDead ∧
      BC.Ty.WellFormed D Δ.toBC τ ∧ CompatType D v τ ∧
      BC.SharedSubtype D Δ.toBC Γ τ_i_0 τ ∧ BC.Ty.WellFormed D Δ.toBC τ_i_0
  /- Function pointers (`doc/Proofs/llbca.typ`, "Function pointers"): the pinned
     initial visible type `τ_fn,0` (below the visible type `τ_fn`, which
     subtyping may weaken) binds `n` lifetimes under the constraints `C₀` and is
     a shared supertype of the signature of `f` instantiated with some lifetime
     arguments `κs` (free lifetimes, or `∅` for the lifetimes which have ended
     since the creation of the pointer), the fresh lifetimes `βs` being bound by
     `τ_fn,0`, and this signature and the type arguments have valid lifetimes.
     The
     conditions marked with (*) are stated on the instantiations `κs'` and
     `τs'`: in the intermediate states of the lifetime-ending reorganization
     (`allowDead`), they are the instantiations in which the dead lifetimes
     are replaced with `∅` (as computed by `EndValue-FnPtr`); otherwise they
     are `κs` and the stored `τs`.
     The last (*) condition gives the move and forget clauses of `f` for the type
     arguments instantiated as in `Eval-CallPtr-Body-Return` and
     `Eval-CallPtr-Body-Stop` (every dead lifetime, in particular `∅`, replaced
     with a fresh `γ`: `replace_dead`), as BC `Eval-Call` checks them. The forget
     clauses are checked assuming the constraints `C₀` (opened with fresh
     lifetimes), which are checked when calling the pointer; in the last (*)
     condition, the dead lifetimes are those of this extension
     (`replaceDead (Γ.extend βs' …) γ`), and `γ` is added after the extension
     (`(Γ.extend βs' …).freshBelow γ`), so that `C₀` cannot kill it. The
     shared views of the pointer are anchored on `τ_fn,0`. The lifetime
     arguments `κs` are optional free lifetimes, one per lifetime parameter
     of `f` (`κs.length = f_d.lifetimes.length`, the reference's vector notation). The constraints
     `C₀` are opened as constraints between optional free lifetimes
     (`BC.LftVarConstraint.openFree`), which is exact as `τ_fn,0` is well
     formed (its opened constraints are closed). -/
  | .fnPtr f τs τ_fn τ_fn_0 =>
      let τs' := if allowDead then τs.map (BC.Ty.endDeadLifetimes Γ) else τs
      ∃ f_d, D.HasFunDecl f f_d ∧
        -- the type instantiation has the proper length
        τs.length = f_d.typeVars.length ∧
        -- the pinned initial visible type is a function pointer type binding `n`
        -- lifetimes under the constraints `C₀` …
        ∃ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' ∧
          -- … and a shared supertype of the signature at some arguments `κs`,
          -- the fresh lifetimes `βs` being bound by `τ_fn,0`
          (∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
            BC.Fresh n βs (Γ.lifetimes ∪ BC.Tys.lifetimes τs) ∧
            -- the vector `κs` instantiates every lifetime parameter of `f`
            κs.length = f_d.lifetimes.length ∧
            BC.SharedSubtype D Δ.toBC Γ (f_d.sig βs κs τs) τ_fn_0 ∧
            -- (*) the signature has valid lifetimes
            (f_d.sig βs (if allowDead then κs.map Γ.endLft else κs) τs').ValidLifetimes
              Γ) ∧
          BC.Ty.WellFormed D Δ.toBC τ_fn ∧
          -- the conditions of `Rv-FnPtr` (BC) on the type arguments that survive
          -- the end of lifetimes
          (∀ τ_j ∈ τs, BC.Ty.WellFormed D Δ.toBC τ_j) ∧
          -- the type arguments do not contain symbolic identifiers
          (∀ τ_j ∈ τs, τ_j.symbolicIds = ∅) ∧
          -- (*) the type arguments have valid lifetimes
          (∀ τ_j ∈ τs', τ_j.ValidLifetimes Γ) ∧
          (∀ j τ_j, τs[j]? = some τ_j → f_d.varIsMove j = true →
            τ_j.Moveable D Δ.toBC) ∧
          (∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
            ∃ βs' : List BC.Lifetime,
              BC.Fresh n βs' (Γ.lifetimes ∪ τ_fn_0.lifetimes ∪ BC.Tys.lifetimes τs) ∧
              BC.Forgettable D Δ.toBC
                (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀)) ∅ false τ_j) ∧
          /- (*) for every fresh lifetime `γ` and every type argument `τ_j`, there are
             fresh lifetimes `βs'` such that `τ'_j = replace_dead(Γ', γ, τ_j)`, with
             `Γ' = Γ ∪ {βs', open(βs', C₀)}`, is well formed, satisfies the move and copy
             clauses of `f_d` and, if `f_d` has the forget clause for `j`, is forgettable in `Γ'_γ`:
             `γ` is added below every live lifetime of `Γ'`, after the extension -/
          (∀ γ, γ ∉ Γ → ∀ j τ_j, τs'[j]? = some τ_j →
            ∃ (βs' : List BC.Lifetime) (τ'_j : BC.Ty),
              BC.Fresh n βs'
                (Γ.lifetimes ∪ {γ} ∪ τ_fn_0.lifetimes ∪ τ'_j.lifetimes) ∧
              τ'_j = BC.Ty.replaceDead
                (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀)) γ τ_j ∧
              BC.Ty.WellFormed D Δ.toBC τ'_j ∧
              (f_d.varIsMove j = true → τ'_j.Moveable D Δ.toBC) ∧
              (f_d.varIsCopy j = true → BC.Copyable D Δ.toBC τ'_j) ∧
              (f_d.varIsForget j = true →
                BC.Forgettable D Δ.toBC
                  ((Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀)).freshBelow γ)
                  ∅ false τ'_j)) ∧
          -- the visible type is a function-pointer type above the (well-formed)
          -- pinned initial visible type
          BC.SharedSubtype D Δ.toBC Γ τ_fn_0 τ_fn ∧ BC.Ty.WellFormed D Δ.toBC τ_fn_0 ∧
            ∃ n C τs' τ', τ_fn = .fnPtr n C τs' τ'

def Values.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (vs : List Value) (allowDead : Bool := false) : Prop :=
  match vs with
  | [] => True
  | v :: tl => v.WellFormed D Δ Γ Α allowDead ∧ Values.WellFormed D Δ Γ Α tl allowDead
end

mutual
/-- `anchors_hidden(v)`: the ADT values of `v` with a fold anchor lie below a bottom,
    invisible to BC (`doc/Proofs/llbca.typ`, § Self-referential values). -/
@[typst "panchorshidden" [true] false]
def Value.AnchorsHidden : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.AnchorsHidden
  | .tuple vs => Values.AnchorsHidden vs
  | .mutLoan .. => True
  | .mutBorrow _ _ _ _ _ v_cur => v_cur.AnchorsHidden
  | .deadMutBorrow .. => True
  | .cyclicMutLoan .. => True
  | .cyclicMutBorrow _ _ _ _ _ _ _ v_cur => v_cur.AnchorsHidden
  | .pinnedMutBorrow _ _ _ _ _ _ v_cur => v_cur.AnchorsHidden
  | .virtualMutLoan _ _ v _ _ => v.AnchorsHidden
  | .fakeMutLoan _ v => v.AnchorsHidden
  | .shrLoan _ _ _ v => v.AnchorsHidden
  | .shrBorrow .. => True
  | .deadShrBorrow .. => True
  | .resBorrow .. => True
  | .activatedResBorrow _ _ _ _ v => v.AnchorsHidden
  | .cyclicResBorrow .. => True
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.AnchorsHidden
  | .activatedResLoan _ _ _ _ _ v => v.AnchorsHidden
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.AnchorsHidden
  | .box v => v.AnchorsHidden
  | .adt _ _ _ _ _ vs _ ζ _ => ζ = none ∧ Values.AnchorsHidden vs
  | .variants _ _ _ vs _ => Values.AnchorsHidden vs
  | .bot _ _ => True
  | .fnPtr .. => True
  | .ifThenElse _ _ v _ _ => v.AnchorsHidden

def Values.AnchorsHidden : List Value → Prop
  | [] => True
  | v :: vs => v.AnchorsHidden ∧ Values.AnchorsHidden vs
end

/-- `hidden_wf(Γ, Ω)`: the hidden lifetimes are pairwise distinct, are not lifetimes of
    `Γ`, and occur in no BC view of a named binding outside its layout annotations; the
    fold anchors of every binding are hidden (`doc/Proofs/llbca.typ`, § Self-referential
    values). -/
@[typst "phiddenwf" [true, true] false]
def Env.HiddenWf (Γ : LftCtx) (Ω : Env) : Prop :=
  Ω.hidden.Nodup ∧ Ω.hidden.toFinset ∩ Γ.lifetimes = ∅ ∧
  (∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅) ∧
  ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsHidden

/-- `up_wf(Γ, Ω)`: well-formedness of the upward hidden constraints `Ω.up`
    (`doc/Proofs/llbca.typ`, § Self-referential values). -/
@[typst "pupwf" [true, true] false]
def Env.UpWf (Γ : LftCtx) (Ω : Env) : Prop :=
  (∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden.toFinset ∧ c.longer ∈ Γ.live) ∧
  (∀ c ∈ Ω.upConstraints, ∀ β : Lifetime, BC.LftLe Γ (some c.longer) (some β) →
    ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes) ∧
  (∀ β ∈ Γ.live, ∀ c ∈ Ω.upConstraints,
    c.shorter ∈ Env.reach Ω {β} → BC.LftLe Γ (some β) (some c.longer))

/-- The third conjunct of `hidden_wf(Γ, Ω_H)` for the held values `H`: the hidden lifetimes of
    `Ω_H` occur in no BC view of a held value outside its layout annotations
    (`doc/Proofs/llbca.typ`, § Simulation of BC). -/
def Env.HeldHiddenWf (held : List Value) (Ω : Env) : Prop :=
  ∀ v ∈ held, (Env.consAnonList held Ω).hidden.toFinset ∩ v.toBC.lifetimes = ∅

/-- `hidden_pinned(Γ, Ω)`: every hidden initial lifetime that BC sees in a named binding is
    protected, `Env.prot Γ Ω` (`doc/Proofs/llbca.typ`, § Self-referential values, *Pinned
    dependents*). -/
@[typst "phiddenpinned" [true, true] false]
def Env.HiddenPinned (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → Ω.hidden.toFinset ∩ v.initLfts ⊆ Env.prot Γ Ω

mutual
/-- `anchors_dead(Γ, v)`: the ADT values of `v` outside bottoms have a fold anchor dead in `Γ`
    (`doc/Proofs/llbca.typ`, § Self-referential values, *During lifetime ending*). -/
@[typst "panchorsdead" [true, true] false]
def Value.AnchorsDead (Γ : LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.AnchorsDead Γ
  | .tuple vs => Values.AnchorsDead Γ vs
  | .mutLoan .. => True
  | .mutBorrow _ _ _ _ _ v_cur => v_cur.AnchorsDead Γ
  | .deadMutBorrow .. => True
  | .cyclicMutLoan .. => True
  | .cyclicMutBorrow _ _ _ _ _ _ _ v_cur => v_cur.AnchorsDead Γ
  | .pinnedMutBorrow _ _ _ _ _ _ v_cur => v_cur.AnchorsDead Γ
  | .virtualMutLoan _ _ v _ _ => v.AnchorsDead Γ
  | .fakeMutLoan _ v => v.AnchorsDead Γ
  | .shrLoan _ _ _ v => v.AnchorsDead Γ
  | .shrBorrow .. => True
  | .deadShrBorrow .. => True
  | .resBorrow .. => True
  | .activatedResBorrow _ _ _ _ v => v.AnchorsDead Γ
  | .cyclicResBorrow .. => True
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => v.AnchorsDead Γ
  | .activatedResLoan _ _ _ _ _ v => v.AnchorsDead Γ
  | .cyclicResLoan _ _ _ _ _ _ _ v => v.AnchorsDead Γ
  | .box v => v.AnchorsDead Γ
  | .adt _ _ _ _ _ vs _ ζ _ => BC.LftDead Γ ζ ∧ Values.AnchorsDead Γ vs
  | .variants _ _ _ vs _ => Values.AnchorsDead Γ vs
  | .bot _ _ => True
  | .fnPtr .. => True
  | .ifThenElse _ _ v _ _ => v.AnchorsDead Γ

def Values.AnchorsDead (Γ : LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.AnchorsDead Γ ∧ Values.AnchorsDead Γ vs
end

mutual
/-- `anchors_contained(Γ, v)`: the fold anchors in the content of an MB, PMB, RL or VML are dead in
    `kill(Γ, α₀)`, and those in the content of a CMB or CRL are dead in `Γ`, recursively,
    including below bottoms and in ADT fields (`doc/Proofs/llbca.typ`, § Self-referential
    values, *Contained fold anchors*). -/
@[typst "panchorscontained" [true, true] false]
def Value.AnchorsContained (Γ : LftCtx) : Value → Prop
  | .lit _ _ => True
  | .var _ v => v.AnchorsContained Γ
  | .tuple vs => Values.AnchorsContained Γ vs
  | .mutLoan .. => True
  | .mutBorrow _ α₀ _ _ _ v_c => v_c.AnchorsDead (Γ.killOpt (some α₀)) ∧ v_c.AnchorsContained Γ
  | .deadMutBorrow _ _ _ _ _ none => True
  | .deadMutBorrow _ _ _ _ _ (some v) => v.AnchorsContained Γ
  | .cyclicMutLoan .. => True
  | .cyclicMutBorrow _ _ _ _ _ _ _ v_c => v_c.AnchorsDead Γ ∧ v_c.AnchorsContained Γ
  | .pinnedMutBorrow _ α₀ _ _ _ _ v_c => v_c.AnchorsDead (Γ.killOpt (some α₀)) ∧ v_c.AnchorsContained Γ
  | .virtualMutLoan α₀ _ v _ _ => v.AnchorsDead (Γ.killOpt (some α₀)) ∧ v.AnchorsContained Γ
  | .fakeMutLoan _ v => v.AnchorsContained Γ
  | .shrLoan _ _ _ v => v.AnchorsContained Γ
  | .shrBorrow .. => True
  | .deadShrBorrow _ _ _ none => True
  | .deadShrBorrow _ _ _ (some v) => v.AnchorsContained Γ
  | .resBorrow .. => True
  | .activatedResBorrow _ _ _ _ v => v.AnchorsContained Γ
  | .cyclicResBorrow .. => True
  | .resLoan _ _ α₀ _ _ v_c _ _ _ _ _ =>
      v_c.AnchorsDead (Γ.killOpt (some α₀)) ∧ v_c.AnchorsContained Γ
  | .activatedResLoan _ _ _ _ _ v => v.AnchorsContained Γ
  | .cyclicResLoan _ _ _ _ _ _ _ v_c => v_c.AnchorsDead Γ ∧ v_c.AnchorsContained Γ
  | .box v => v.AnchorsContained Γ
  | .adt _ _ _ _ _ vs _ _ _ => Values.AnchorsContained Γ vs
  | .variants _ _ _ vs _ => Values.AnchorsContained Γ vs
  | .bot none _ => True
  | .bot (some v) _ => v.AnchorsContained Γ
  | .fnPtr .. => True
  | .ifThenElse _ _ v _ _ => v.AnchorsContained Γ

def Values.AnchorsContained (Γ : LftCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.AnchorsContained Γ ∧ Values.AnchorsContained Γ vs
end

/-- `hidden_wf_end(Γ, Α, Ω)`: `hidden_wf(Γ, Ω)` during Reorg-EndLifetimes, the fold anchors
    being only dead in `kill(Γ, Α)^Ω`, and the fold anchors of the container
    contents contained (`doc/Proofs/llbca.typ`, § Self-referential values, *During lifetime
    ending*, *Contained fold anchors*). -/
@[typst "phiddenwfend" [true, true, true] false]
def Env.HiddenWfEnd (Γ : LftCtx) (Α : Finset Lifetime) (Ω : Env) : Prop :=
  Ω.hidden.Nodup ∧ Ω.hidden.toFinset ∩ Γ.lifetimes = ∅ ∧
  (∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅) ∧
  (∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead (Env.hctx (Γ.kill Α) Ω)) ∧
  ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained (Env.hctx (Γ.kill Α) Ω)

end BorrowCheck.LLBCA

end
