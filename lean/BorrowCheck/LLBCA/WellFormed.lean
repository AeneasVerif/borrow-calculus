module

public import BorrowCheck.LLBCA.Frozen
public import BorrowCheck.BC.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

mutual
/-- Recursive local consistency obligations for LLBCα values.

    Besides the LLBCα-specific obligations, every BC type an LLBCα value carries
    (loan and borrow annotations, the type arguments of an ADT, the
    type recorded by a bottom, and the type a type variable stands for) is
    required to be well formed in BC (`BC.Value.WellFormed`). -/
@[typst "plocalwf" [true, true, true, true, true, true] false]
def Value.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v : Value) (allowDead : Bool := false) : Prop :=
  match v with
  | .lit _ _ => True
  | .var name v =>
      ∃ τ, Δ.types name = some τ ∧
        v.WellFormed D Δ Γ Α true ∧ HasType D Δ Γ Α v τ ∧ v.Frozen Γ ∧
        BC.Value.WellFormed D Δ.toBC τ ∧
        /- BC only ever sees the opaque `a`, so the forget constraints declared for
           the type variable are the sole link to the concrete value it stands for:
           record here that the concrete value satisfies them. -/
        (TyVarForget Δ name → Forgettable D Δ Γ ∅ false v)
  | .tuple vs => Values.WellFormed D Δ Γ Α vs allowDead
  | .mutLoan vis _ α₀ α τ_f τs =>
      BC.LftLe Γ (some α₀) (some α) ∧
      /- A hidden loan is invisible to BC, so it may only exist while its current
         lifetime is dead; outside reorganization every lifetime a value mentions
         is live, hence every loan is visible. -/
      (vis = false → BC.LftDead Γ (some α)) ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .mutBorrow _ α₀ α τ_p_0 τ_p v =>
      BC.LftLe Γ α (some α₀) ∧
      CompatType D v τ_p ∧
      -- the current promise stays below the pinned initial one
      BC.Subtype D Δ.toBC Γ ∅ τ_p τ_p_0 ∧
      /- The borrowed value sits behind a borrow indirection, so `Α` is
         filtered, exactly as in `Subtype-MutableBorrow`. -/
      v.WellFormed D Δ Γ (BC.LftSet.filterLe Γ (some α₀) Α) allowDead ∧
      BC.Value.WellFormed D Δ.toBC τ_p
  | .deadMutBorrow α τ_p τ_c none =>
      BC.Compat D τ_p τ_c ∧ BC.LftDead Γ α ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c
  | .deadMutBorrow α τ_p τ_c (some v) =>
      BC.Compat D τ_p τ_c ∧
      BC.LftDead Γ α ∧
      /- Subtyping, not mere compatibility: `Subtype-DeadMutableBorrow` moves
         `τ_p` contravariantly and `τ_c` covariantly, so the whole borrow type
         only ever goes *up* and `v.toBC ≤ …` survives the step. -/
      HasType D Δ Γ Α v (.mutBorrow α τ_p τ_c) ∧
      Forgettable D Δ Γ Α false v ∧
      v.WellFormed D Δ Γ Α true ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c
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
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .cyclicMutBorrow _ Α_c β τ_p τ_c v =>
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
      /- `v` is the *borrowed* value the cyclic pair retains in place — not a
         wrapped source value as in `DMB`/`DSB` — and
         `Subtype-CyclicMutableBorrow` leaves it untouched, so the enclosing
         `Α` is dropped: the content is checked under the set `Α_c` stored in
         the cyclic pair. -/
      v.WellFormed D Δ Γ Α_c true ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c
  | .virtualMutLoan α₀ α v τ_f τs =>
      v.WellFormed D Δ Γ Α allowDead ∧
      BC.LftLe Γ (some α₀) (some α) ∧
      HasType D Δ (Γ.kill (some α₀)) Α v τ_f ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      Forgettable D Δ Γ ∅ true v ∧
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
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
      BC.Value.WellFormed D Δ.toBC τ₀ ∧ BC.Value.WellFormed D Δ.toBC τ
  | .deadShrBorrow α τ none =>
      BC.LftDead Γ α ∧ BC.Value.WellFormed D Δ.toBC τ
  | .deadShrBorrow α τ (some v) =>
      BC.LftDead Γ α ∧
      CompatType D v (.shrBorrow α τ) ∧
      Forgettable D Δ Γ Α false v ∧
      v.WellFormed D Δ Γ Α true ∧
      BC.Value.WellFormed D Δ.toBC τ
  | .resBorrow res _ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      BC.LftLe Γ (some α₀) (some α) ∧
      BC.LftLe Γ β (some β₀) ∧
      BC.LftLe Γ (some α₀) (some β₀) ∧
      (res = false → BC.LftDead Γ (some α)) ∧
      subtypeSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α) τ_p τs ∧
      BC.Compat D (latestFuture τ_p τs) τ_f ∧
      -- the current future type stays below the pinned initial one
      BC.Subtype D Δ.toBC Γ ∅ τ_f τ_f_0 ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .activatedResBorrow α τ_p β τ_f v_b =>
      BC.Value.WellFormed D Δ.toBC (.resBorrow α τ_p β τ_f) ∧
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
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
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
      BC.Value.WellFormed D Δ.toBC τ_p ∧
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .activatedResLoan α τ_p τ_c β τ_f v_l =>
      BC.LftDead Γ α ∧
      BC.Value.WellFormed D Δ.toBC (.resLoan α τ_p τ_c β τ_f) ∧
      v_l.WellFormed D Δ Γ Α allowDead ∧
      HasType D Δ Γ Α v_l (.mutLoan β τ_f)
  | .cyclicResLoan vis _ Α_c β₀ β τ_f τs v_c =>
      BC.LftLe Γ (some β₀) (some β) ∧
      (vis = false → BC.LftDead Γ (some β)) ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      -- the retained content is checked under the set `Α_c` stored in the cyclic pair
      v_c.WellFormed D Δ Γ Α_c true ∧
      Forgettable D Δ Γ ∅ true v_c ∧
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .box v => v.WellFormed D Δ Γ Α allowDead
  | .adt T n cons αs? τs vs =>
      (∃ T_d, D.HasTypeDecl T T_d ∧
        (cons = true ↔ αs? = none) ∧
        (∀ αs, αs? = some αs → αs.length = T_d.lifetimes.length) ∧
        τs.length = T_d.typeVars.length ∧
        n < T_d.constructors.length ∧
        let αs := αs?.getD (List.replicate T_d.lifetimes.length none)
        ∀ τf, T_d.fieldTypes n αs τs = τf →
          vs.length = τf.length ∧
          -- the field values always have the declared layout
          (∀ k (hk : k < vs.length) (hk' : k < τf.length),
            CompatType D vs[k] τf[k]) ∧
          /- Unless the value is seen as a constructor application in
             BC, the fields also have the declared type. -/
          (cons = false →
            ∀ k (hk : k < vs.length) (hk' : k < τf.length),
              HasType D Δ Γ Α vs[k] τf[k])) ∧
      Values.WellFormed D Δ Γ Α vs allowDead ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .bot none τ => BC.Value.WellFormed D Δ.toBC τ
  | .bot (some v) τ =>
      Forgettable D Δ Γ Α false v ∧
      CompatType D v τ ∧
      v.WellFormed D Δ Γ Α allowDead ∧
      BC.Value.WellFormed D Δ.toBC τ
  | .ifThenElse _ _ v τ =>
      v.WellFormed D Δ Γ Α allowDead ∧
      BC.Value.WellFormed D Δ.toBC τ ∧ CompatType D v τ

def Values.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (vs : List Value) (allowDead : Bool := false) : Prop :=
  match vs with
  | [] => True
  | v :: tl => v.WellFormed D Δ Γ Α allowDead ∧ Values.WellFormed D Δ Γ Α tl allowDead
end

end BorrowCheck.LLBCA

end
