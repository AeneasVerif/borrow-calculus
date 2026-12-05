module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.OutDR440

/-!
# OUT-DR off the outer level: VIS-DEAD at the failing crossing (round m465A)

`reports/bc3-wA-m465.md`, item (2) (R-NS of row `Env.ProgressOpen.deadRightUngated`,
`reports/bc3-wB-m440.md`).

An ungated DEAD-RIGHT-F whose dead borrow is NOT typed by its field type's own node (a tied level
below Subtype-Cons-Adt, ESC-WRAP's forgetting stop: residue R-NS of round m440B) still has its
failing crossing `Y` in its own field (`Env.drCrossFail_m440B`), strictly above the written node.
VIS-DEAD is run at `Y` itself instead of at the written node (`Value.visDeadNS_m465A`): along a
structural path to `Y`, the field's typing either crosses a Dead-Right at or above `Y` — then the
outer-level DEAD-RIGHT-F at the first one (`Env.FoldDeadRightAt.of_deadRightAlongN_m440B`) is a
strictly shorter outer-level step, handled by `Env.progress_drOuter_m440B` — or `Y`'s position has
one of the shapes of `Env.OutDRNSShape_m465A`.

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m465A): **the shapes of the field type at a failing crossing `Y` when its
    field's typing crosses no Dead-Right at or above `Y`** (`Y = MB(…, α, …, τ_p, w)` read at the
    structural path `P₁`, new content `w'`, field type `F`, typed at the empty index):
    * (NH) a prefix of `Y`'s path reaches a non-structural node of `F` (a type variable, a folded
      ADT type at a constructed value — a tied level below Subtype-Cons-Adt —, …);
    * (NB) `Y`'s node in `F` is not a mutable-borrow type (`⊥`: a forgetting stop at `Y`, a loan
      layer), typed trans-free from `Y`'s view;
    * (LIVE) `Y`'s node is a mutable-borrow type `&b mut (p | c)` with `b` live, `b ≤ view(Y)`;
    * (DC) `Y`'s node is a DEAD congruence node `&b mut (p | c)` (`p ≤ τ_p`, `w ≤ c`) whose current
      the new content does not reach (`w' ≰ c`).
    Round m497B: the index `Ι` at which (NB) is typed is a parameter (the field's index tracked to
    `Y`, `BC.Ty.alphaS`; `∅` when the field is typed at the empty index). -/
def Env.OutDRNSShape_m465A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ι : BC.LftSet)
    (F : BC.Ty) (P₁ : PathElems) (α : Option Lifetime) (τ_p : BC.Ty) (w w' : Value) : Prop :=
  (∃ (Q₁ : BC.PathElems) (e : BC.PathElem) (Q₂ : BC.PathElems) (τ₁ : BC.Ty),
    PathElems.toBCS P₁ = Q₁ ++ e :: Q₂ ∧ BC.Ty.StructAt F Q₁ τ₁ ∧ ¬ τ₁.StructHead) ∨
  (∃ m : BC.Ty, BC.Ty.StructAt F (PathElems.toBCS P₁) m ∧
    (¬ ∃ (x : Option BC.LftVar) (p c : BC.Ty), m = .mutBorrow x p c) ∧
    BC.SubtypeTF D Δ.toBC Γh Ι (.mutBorrow α τ_p w.toBC) m) ∨
  (∃ (b : Option Lifetime) (p c : BC.Ty),
    BC.Ty.StructAt F (PathElems.toBCS P₁) (.mutBorrow b p c) ∧ ¬ BC.LftDead Γh b ∧
    BC.LftGe Γh α b) ∨
  (∃ (b : Option Lifetime) (p c : BC.Ty),
    BC.Ty.StructAt F (PathElems.toBCS P₁) (.mutBorrow b p c) ∧ BC.LftDead Γh b ∧
    BC.SubtypeTF D Δ.toBC Γh ∅ p τ_p ∧ BC.SubtypeTF D Δ.toBC Γh ∅ w.toBC c ∧
    ¬ BC.SubtypeTF D Δ.toBC Γh ∅ w'.toBC c)

/-- **VIS-DEAD at a failing crossing** (round m465A): if the mutable borrow `Y` read at the
    structural path `P₁` of the field `fv` (typed `fv ≤ F` at the empty index, `F` with the dead
    clause at `Y`'s node, `hgY` — round m491A: was `F` dead-good, which gives it) loses
    the typing of its content at its promise (`hnt`: the new content `w'`), then the field's typing
    crosses a Dead-Right at or above `Y` (`BC.SubtypeTF.DeadRightAlong` along `P₁ ++ [deref]`), or
    `Y`'s position has a shape of `Env.OutDRNSShape_m465A`. A dead congruence node is good
    (DEAD-GOOD: `c ≤ p`), so if the new content reached its current the crossing fact would hold
    (`w' ≤ c ≤ p ≤ τ_p`). -/
theorem Value.visDeadNS_m465A {Δ : TyVarCtx} {Γh : BC.LftCtx} {fv : Value} {F : BC.Ty}
    {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value}
    (hfw : fv.toBC.WellFormed D Δ.toBC) (hFw : F.WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC Γh ∅ fv.toBC F)
    (hgY : ∀ (b : Option Lifetime) (p c : BC.Ty),
      BC.Ty.StructAt F (PathElems.toBCS P₁) (.mutBorrow (BC.LftVar.ofOpt b) p c) →
      BC.LftDead Γh b → BC.Subtype D Δ.toBC Γh ∅ c p)
    (hP₁ : fv.StructAlong P₁)
    (hrY : Read fv P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnt : ¬ HasType D Δ Γh ∅ w' τ_p) :
    BC.SubtypeTF.DeadRightAlong D Δ.toBC Γh ∅ fv.toBC F (PathElems.toBCS (P₁ ++ [.deref])) ∨
    Env.OutDRNSShape_m465A D Δ Γh ∅ F P₁ α τ_p w w' := by
  have htoP : PathElems.toBCS (P₁ ++ [.deref]) = PathElems.toBCS P₁ ++ [.deref] := by
    rw [PathElems.toBCS_append_m409B]
    rfl
  rw [htoP]
  have hσY : BC.Ty.StructAt fv.toBC (PathElems.toBCS P₁) (.mutBorrow α τ_p w.toBC) := by
    have h := Read.structAt_toBC hrY hP₁
    simp only [Value.toBC] at h
    exact h
  rcases BC.SubtypeTF.structPath_inv hσY hfw hsub with ⟨m, hm, hsubY, -⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQe, hst₁, hnh⟩ | ⟨Q₁, Q₂, a₁, b₁, t₁, t₂, t₃, t₄, hQ, hσ₁, hτ₁, hdr⟩
  · rw [BC.Ty.alphaS_empty] at hsubY
    by_cases hmb : ∃ (x : Option BC.LftVar) (p c : BC.Ty), m = .mutBorrow x p c
    · obtain ⟨x, p, c, rfl⟩ := hmb
      have hwm := hm.wellFormed hFw
      obtain ⟨-, hwp, -, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwm
      obtain ⟨b, rfl, ⟨hge, hp, hc, -⟩ | hodr⟩ :=
        BC.SubtypeTF.mutBorrow_cong_or_dr_m440B hsubY hwp
      · rw [BC.LftSet.filterLe_empty] at hc
        by_cases hb : BC.LftDead Γh b
        · -- a dead congruence node: good, so the new content misses its current
          have hgood : BC.Subtype D Δ.toBC Γh ∅ c p := by
            refine hgY b p c ?_ hb
            rw [← BC.LftVar.monadLift_eq_ofOpt]
            exact hm
          exact .inr (.inr (.inr (.inr ⟨b, p, c, hm, hb, hp, hc, fun h' =>
            hnt (BC.Subtype.trans (BC.Subtype.trans h'.toSubtype hgood) hp.toSubtype)⟩)))
        · exact .inr (.inr (.inr (.inl ⟨b, p, c, hm, hb, hge⟩)))
      · left
        refine ⟨PathElems.toBCS P₁, [], α, b, τ_p, w.toBC, p, c, rfl, hσY, hm, ?_⟩
        rw [BC.Ty.alphaS_empty]
        exact hodr
    · exact .inr (.inr (.inl ⟨m, hm, hmb, hsubY⟩))
  · exact .inr (.inl ⟨Q₁, e, Q₂, τ₁, hQe, hst₁, hnh⟩)
  · left
    exact ⟨Q₁, Q₂ ++ [.deref], a₁, b₁, t₁, t₂, t₃, t₄, by rw [hQ]; simp, hσ₁, hτ₁, hdr⟩

/-- Proof-only (round m465A): **the residue of row `deadRightUngated`** (`Env.OutDRRes_m440B` with
    its R-NS disjunct refined): at the DEAD-RIGHT-F `Ω₁ ⟶ Ω₂` of the binding `i` (written at the
    loan spine `P` of the field `k` of the fold at `Q` of the binding `x`, the dead borrow of BC type
    `&β mut (τ'_p | τ'_c)`), either
    * (R-NS) the step is not at the outer level of its field's typing, the fold's field is typed
      at the empty index at an endable entry root, and a selected crossed borrow `Y` of the step's
      own field (at `P₁`, `P = P₁ ++ deref :: P₂`) loses the typing of its content at its promise in
      `Γ^Ω`, where `Y`'s path is not structural or `Y`'s position has a shape of
      `Env.OutDRNSShape_m465A` (no Dead-Right is crossed at or above `Y`: otherwise the outer-level
      DEAD-RIGHT-F there makes progress, `Env.progress_drNS_m465A`), or
    * (R-IDX), (R-CR), (R-LIVE) as in `Env.OutDRRes_m440B`. -/
def Env.OutDRRes_m465A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Alpha : Finset Lifetime) (Ω₀ Ω₁ : Env) (i : Nat)
    (Ω₂ : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (_ : k < vs.length) (P : PathElems) (f' C : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω₁.bindings[i]? = some (.named x, root) ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    Ω₂ = Ω₁.update i out ∧ Read vs[k] P C ∧
    Write vs[k] P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) f' ∧
    ((¬ (vs[k].StructAlong P ∧ ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
            (.mutBorrow β τ'_p τ'_c)) ∧
        Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q = ∅ ∧
        Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∧
        ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w w' : Value) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
          (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          P = P₁ ++ .deref :: P₂ ∧ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
          Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
          (Env.WalkGate D (Γ.endLifetimes Alpha) Tr Ω₁ i root Q α₀ α ∨
            Env.DrMemberSel_m294A (Γ.endLifetimes Alpha) Ω₁ i α₀ α) ∧
          ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w' τ_p ∧
          (¬ vs[k].StructAlong P₁ ∨
            Env.OutDRNSShape_m465A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ α τ_p w w')) ∨
      Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q ≠ ∅ ∨
      ¬ Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∨
      ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w w' : Value) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
        (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
        (b : Option Lifetime) (p c : BC.Ty),
        P = P₁ ++ .deref :: P₂ ∧ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
        (Env.WalkGate D (Γ.endLifetimes Alpha) Tr Ω₁ i root Q α₀ α ∨
          Env.DrMemberSel_m294A (Γ.endLifetimes Alpha) Ω₁ i α₀ α) ∧
        ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w' τ_p ∧
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
          (.mutBorrow b p c) ∧
        ¬ BC.LftDead (Env.hctx (Γ.endLifetimes Alpha) Ω₁) b ∧
        BC.LftGe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α b ∧
        ∃ b', b = some b' ∧ b' ∈ Ω₁.hidden ∧ b' ∉ ηs ∧
          b' ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ∧
          (b' = α₀ ∨ b' ∈ Env.chain Ω₁ α₀))

end BorrowCheck.LLBCA

end
