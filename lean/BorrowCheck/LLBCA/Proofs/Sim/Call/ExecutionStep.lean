module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.LayoutBoundary
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.ArgumentsFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.OutputFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ReturnFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ReturnAnchorsR262
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedNotExposedSubst252
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterUnexposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeCall315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MbSynEntry443
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.NfSynKit537
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19ViewEntry395
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19LiveEntry401
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EntryFresh
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.RestoreFresh
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Destination
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.InputTyping
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.AnchProt
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RReturn342
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynCall372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterUnexposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeCall315

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **P3 at depth `0` of a call body's entry** (round m39, w3): a lifetime that no hard head and
    no mutable borrow view of the frames below the current one carries is tracked by no borrow
    there, so P3 holds vacuously for it. -/
theorem Env.TrackedUncrossable.depth0_avoids_m39w3 {D : BC.DeclCtx} {L₀ : Finset Lifetime}
    {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ a ∈ L₀, a ∉ Φ 0 → Ω.outFrames.AvoidsHard a ∧ Ω.outFrames.AvoidsViewB a) :
    Env.TrackedUncrossable D (fun k => if k = 0 then L₀ else ∅) Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
  cases k with
  | succ k =>
      simp only [Nat.add_one_ne_zero, if_false, Finset.notMem_empty, false_and, and_false,
        exists_false, or_false] at htr
  | zero =>
      simp only [if_true, Function.iterate_zero, id] at htr hout hb
      rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
      have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
        rw [Env.outFrames_bindings]
        exact List.mem_of_getElem? hb
      rcases htr with ⟨hl, hn⟩ | ⟨a, rfl, hl, hn⟩
      · exact absurd rfl (((h α₀ hl hn).1 _ hmem π.projs _ hr).2 ℓ α τ_p_0 τ_p w)
      · exact absurd rfl ((h a hl hn).2 _ hmem π.projs _ hr ℓ α₀ τ_p_0 τ_p w)

private theorem instantiateValue_id (σ : BC.RenSubst) (τ : BC.Ty) :
    instantiateValueWithSymbolicIds id σ τ = τ.subst σ := by
  revert σ
  apply BC.Ty.rec
    (motive_1 := fun τ => ∀ σ : BC.RenSubst, instantiateValueWithSymbolicIds id σ τ = τ.subst σ)
    (motive_2 := fun τs => ∀ σ : BC.RenSubst,
      τs.map (instantiateValueWithSymbolicIds id σ) = τs.map (BC.Ty.subst σ))
    (motive_3 := fun V => ∀ τs, some τs ∈ V → ∀ σ : BC.RenSubst,
      τs.map (instantiateValueWithSymbolicIds id σ) = τs.map (BC.Ty.subst σ))
    (motive_4 := fun τs? => ∀ τs, τs? = some τs → ∀ σ : BC.RenSubst,
      τs.map (instantiateValueWithSymbolicIds id σ) = τs.map (BC.Ty.subst σ))
    (t := τ)
  case lit | bot | symbolic =>
    intros
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst]
  case var =>
    intro a σ
    simpa only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.toSubst_ty,
      BC.RenSubst.applyTy] using
      BC.Ty.substSymbolicIds_id (σ.applyTy a)
  case tuple =>
    intro τs ih σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, ih σ]
  case fnPtr =>
    intro n C τs τ ihs ih σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
      BC.RenSubst.coe_shift, ihs σ.shift, ih σ.shift]
  case mutBorrow =>
    intro α τp τc ihp ihc σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
      ihp σ, ihc σ]
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
      ih σ]
  case resBorrow =>
    intro α τp β τf ihp ihf σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
      ihp σ, ihf σ]
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, BC.RenSubst.lftVar_subst,
      ihp σ, ihc σ, ihf σ]
  case box =>
    intro τ ih σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, ih σ]
  case adt =>
    intro T αs τs ih σ
    have hmap : αs.map (BC.LftVar.subst (σ : BC.Subst)) =
        αs.map (fun α => α.map (BC.LftVar.rename σ.applyLft)) :=
      List.map_congr_left (fun α _ => BC.RenSubst.lftVar_subst σ α)
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, ih σ, hmap]
  case cons =>
    intro T c τs υs iht ihv σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, ihv σ]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ σ
    simp only [instantiateValueWithSymbolicIds, BC.Ty.subst, ih₀ σ, ih₁ σ]
  case variants =>
    intro T τs V _ ihV σ
    have hinst : instantiateValueWithSymbolicIds id σ (.variants T τs V) =
        .variants T (τs.map (BC.Ty.subst σ))
          (V.map (Option.map (List.map (instantiateValueWithSymbolicIds id σ)))) := by
      simp only [instantiateValueWithSymbolicIds, BC.Ty.variants.injEq, true_and]
      congr 1
      funext υs?
      cases υs? <;> rfl
    rw [hinst, BC.Ty.subst_variants]
    congr 1
    exact BC.Variants.map_optMap_congr (fun υs hυs => ihV υs hυs σ)
  case nil => intro σ; rfl
  case cons =>
    intro τ τs ih ihs σ
    simp only [List.map_cons, ih σ, ihs σ]
  case nil => exact BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BC.Variants.forall_cons h₀ h
  case none => exact BC.OptTys.forall_none
  case some => intro υs h; exact BC.OptTys.forall_some h

private theorem lftVar_LC_map_rename {A : List Nat} {f : Lifetime → Lifetime}
    {a : Option BC.LftVar} (ha : BC.LftVar.ClosedIn A a) : BC.LftVar.ClosedIn A (a.map (BC.LftVar.rename f)) := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · trivial
  · exact ha


/-- Instantiating with locally closed types preserves `LCv` (closedness outside layout positions). -/
private theorem instantiateValue_LCv (ν : SymbolicId → SymbolicId) (τ : BC.Ty) :
    ∀ (A : List Nat) (σ : BC.RenSubst), (∀ a, (σ.applyTy a).ClosedIn A) → τ.LCv A →
      (instantiateValueWithSymbolicIds ν σ τ).LCv A := by
  apply BC.Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (σ : BC.RenSubst), (∀ a, (σ.applyTy a).ClosedIn A) →
      τ.LCv A → (instantiateValueWithSymbolicIds ν σ τ).LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat) (σ : BC.RenSubst), (∀ a, (σ.applyTy a).ClosedIn A) →
      BC.Tys.LCv A τs → BC.Tys.LCv A (τs.map (instantiateValueWithSymbolicIds ν σ)))
    (motive_3 := fun V => ∀ τs, some τs ∈ V → ∀ (A : List Nat) (σ : BC.RenSubst),
      (∀ a, (σ.applyTy a).ClosedIn A) →
      BC.Tys.LCv A τs → BC.Tys.LCv A (τs.map (instantiateValueWithSymbolicIds ν σ)))
    (motive_4 := fun τs? => ∀ τs, τs? = some τs → ∀ (A : List Nat) (σ : BC.RenSubst),
      (∀ a, (σ.applyTy a).ClosedIn A) →
      BC.Tys.LCv A τs → BC.Tys.LCv A (τs.map (instantiateValueWithSymbolicIds ν σ)))
    (t := τ)
  case lit | symbolic =>
    intros
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
  case var =>
    intro a A σ hσ _
    simp only [instantiateValueWithSymbolicIds]
    exact BC.Ty.ClosedIn.toLCvIn _ A ((hσ a).substSymbolicIds ν)
  case tuple =>
    intro τs ih A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ih A σ hσ h
  case mutBorrow =>
    intro α τp τc ihp ihc A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1, ihc A σ hσ h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ih A σ hσ h.2⟩
  case resBorrow =>
    intro α τp β τf ihp ihf A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1,
      lftVar_LC_map_rename h.2.2.1, ihf A σ hσ h.2.2.2⟩
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1, ihc A σ hσ h.2.2.1,
      lftVar_LC_map_rename h.2.2.2.1, ihf A σ hσ h.2.2.2.2⟩
  case box =>
    intro τ ih A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ih A σ hσ h
  case bot =>
    intros
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
  case adt =>
    intro T αs τs ih A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv, List.mem_map]
    refine ⟨?_, ih A σ hσ h.2⟩
    rintro _ ⟨b, hb, rfl⟩
    exact lftVar_LC_map_rename (h.1 b hb)
  case cons =>
    intro T c τs υs _ ihv A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ihv A σ hσ h
  case fnPtr =>
    intro n C τs τ ihs ih A σ hσ h
    have hσ' : ∀ a, (σ.shift.applyTy a).ClosedIn (n :: A) := fun a =>
      BC.Ty.LC_shiftLft (σ.applyTy a) A 0 n (hσ a)
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv, List.mem_map]
    refine ⟨?_, ihs (n :: A) σ.shift hσ' h.2.1, ih (n :: A) σ.shift hσ' h.2.2⟩
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨lftVar_LC_map_rename (h.1 c hc).1, lftVar_LC_map_rename (h.1 c hc).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A σ hσ h
    simp only [instantiateValueWithSymbolicIds, BC.Ty.LCv]
    exact ⟨ih₀ A σ hσ h.1, ih₁ A σ hσ h.2⟩
  case variants =>
    intro T τs V _ ihV A σ hσ h
    have hinst : instantiateValueWithSymbolicIds ν σ (.variants T τs V) =
        .variants T (τs.map (BC.Ty.subst σ))
          (V.map (Option.map (List.map (instantiateValueWithSymbolicIds ν σ)))) := by
      simp only [instantiateValueWithSymbolicIds, BC.Ty.variants.injEq, true_and]
      congr 1
      funext υs?
      cases υs? <;> rfl
    rw [hinst]
    simp only [BC.Ty.LCv, BC.Variants.LCv_iff] at h ⊢
    intro υs hυs υ hυ
    obtain ⟨υs?, hmem, hυs?⟩ := List.mem_map.mp hυs
    obtain ⟨υs₀, rfl, rfl⟩ := Option.map_eq_some_iff.mp hυs?
    have h₀ := ihV υs₀ hmem A σ hσ (BC.Tys.LCv_iff.mpr (h υs₀ hmem))
    exact BC.Tys.LCv_iff.mp h₀ υ hυ
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A σ hσ h
    simp only [List.map_cons, BC.Tys.LCv]
    exact ⟨ih A σ hσ h.1, ihs A σ hσ h.2⟩
  case nil => exact BC.Variants.forall_nil
  case cons => intro υs? V h₀ h; exact BC.Variants.forall_cons h₀ h
  case none => exact BC.OptTys.forall_none
  case some => intro υs h; exact BC.OptTys.forall_some h

private theorem instantiateEnv_id (σ : BC.RenSubst) (Ω : BC.Env) :
    instantiateEnvWithSymbolicIds id σ Ω = substEnv σ Ω := by
  unfold instantiateEnvWithSymbolicIds substEnv
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateValue_id σ p.2)

private theorem operandWithSymbolicIds_identity (op : BC.Operand) :
    operandWithSymbolicIds id op = op := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandWithSymbolicIds id op = op)
    (motive_2 := fun ops => ops.map (operandWithSymbolicIds id) = ops)
    (t := op)
  case move | copy | lit => intros; simp only [operandWithSymbolicIds]
  case tuple =>
    intro ops ih
    simp only [operandWithSymbolicIds, ih]
  case cons =>
    intro T c τs ops ih
    simp only [operandWithSymbolicIds, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

private theorem rvalueWithSymbolicIds_identity (rv : BC.Rvalue) :
    rvalueWithSymbolicIds id rv = rv := by
  cases rv with
  | op op | new op | unOp op a | cast a τ | binOp op a b | fnPtr op =>
      simp only [rvalueWithSymbolicIds, operandWithSymbolicIds_identity]
  | mutBorrow | shrBorrow | resBorrow => rfl

mutual
private theorem statementWithSymbolicIds_identity (s : BC.Statement) :
    statementWithSymbolicIds id s = s := by
  cases s with
  | assign p rv => simp only [statementWithSymbolicIds, rvalueWithSymbolicIds_identity]
  | abort | free | «return» | «break» | «continue» | nop => rfl
  | call p f αs τs ops =>
      have htypes : BC.Ty.substSymbolicIds id = id := funext BC.Ty.substSymbolicIds_id
      have hops : operandWithSymbolicIds id = id := funext operandWithSymbolicIds_identity
      simp only [statementWithSymbolicIds, htypes, hops, List.map_id]
  | callPtr p op ops =>
      have hops : operandWithSymbolicIds id = id := funext operandWithSymbolicIds_identity
      simp only [statementWithSymbolicIds, hops, List.map_id, id_eq]
  | switch p bs fallback =>
      rw [statementWithSymbolicIds, literalBranchesWithSymbolicIds_identity bs,
        fallbackWithSymbolicIds_identity fallback]
  | «match» p bs => rw [statementWithSymbolicIds, constructorBranchesWithSymbolicIds_identity bs]
  | loop b => rw [statementWithSymbolicIds, blockWithSymbolicIds_identity b]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

private theorem blockWithSymbolicIds_identity (b : BC.Block) :
    blockWithSymbolicIds id b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [blockWithSymbolicIds, statementWithSymbolicIds_identity s, blockWithSymbolicIds_identity b]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem literalBranchesWithSymbolicIds_identity (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    literalBranchesWithSymbolicIds id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchesWithSymbolicIds]
      congr
      funext k h
      exact blockWithSymbolicIds_identity (get k h)
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem constructorBranchesWithSymbolicIds_identity (bs : BC.PartialMap Nat BC.Block) :
    constructorBranchesWithSymbolicIds id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchesWithSymbolicIds]
      congr
      funext k h
      exact blockWithSymbolicIds_identity (get k h)
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallbackWithSymbolicIds_identity (fallback : Option BC.Block) :
    fallbackWithSymbolicIds id fallback = fallback := by
  cases fallback with
  | none => rfl
  | some b => rw [fallbackWithSymbolicIds, blockWithSymbolicIds_identity b]
termination_by BC.Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

/-- Live lifetimes do not depend on symbol names. -/
private theorem allLiveLifetimes_of_substSymbolicIds (ρ : SymbolicId → SymbolicId) :
    ∀ (τ : BC.Ty) {Γ : BC.LftCtx}, (τ.substSymbolicIds ρ).LiveLifetimes Γ →
      τ.LiveLifetimes Γ :=
  fun τ {Γ} => (allLiveLifetimes_substSymbolicIds ρ Γ τ).mp

/-- The return keeps every hidden lifetime of the callee's final environment (the converse of
    `return_hidden_mem`; round m21, w3): the widened output keeps its hidden lifetimes and is held
    after the pop, which keeps every value. -/
private theorem return_hidden_sup_m21w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {Ω Ω_w Ω_r : Env} {i : Nat} {old out : Value}
    {τ : BC.Ty} (hread : EnvRead Ω ⟨i, []⟩ old) (hs : Subtype D Δ Γ Α Λ old out)
    (hw : EnvWrite Ω ⟨i, []⟩ out Ω_w) (hr : Ω_r = Ω_w.update i (.bot none τ)) :
    ∀ a ∈ Ω.hidden, a ∈ (Env.consAnonList [out] Ω_r.popFrame).hidden := by
  have hΩw : Ω_w.hidden = Ω.hidden := hw.hidden_eq hread hs.hidden_eq
  have hlw : Ω_w.lookup i = some out := by
    cases hw with
    | base hl hwv hΩ =>
        subst hΩ
        have he := Read.det hwv.readback (.base rfl rfl)
        subst he
        exact Env.lookup_update_self hl
  intro a ha
  rw [← hΩw] at ha
  rw [Env.hidden_consAnonList, (popFrame_chain Ω_r a).1, hr]
  rcases Env.mem_hidden_update_rev (w := .bot none τ) hlw a ha with h | h
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ (by simpa using h)

private theorem envRead_of_withUp {Ω : Env} {U : Finset BC.LftConstraint} {π : Path} {v : Value}
    (h : EnvRead (Ω.withUp U) π v) : EnvRead Ω π v := by
  cases h with
  | base hl hr => exact .base hl hr

private theorem envRead_to_withUp {Ω : Env} {U : Finset BC.LftConstraint} {π : Path} {v : Value}
    (h : EnvRead Ω π v) : EnvRead (Ω.withUp U) π v := by
  cases h with
  | base hl hr => exact .base hl hr

private theorem hidden_consAnonList_withUp (held : List Value) (Ω : Env) (U : Finset BC.LftConstraint) :
    (Env.consAnonList held (Ω.withUp U)).hidden = (Env.consAnonList held Ω).hidden := by
  rw [Env.hidden_consAnonList, Env.hidden_consAnonList]
  rfl

private theorem anchors_consAnonList_withUp (held : List Value) (Ω : Env) (U : Finset BC.LftConstraint) :
    (Env.consAnonList held (Ω.withUp U)).anchors = (Env.consAnonList held Ω).anchors := by
  simp only [Env.anchors, Env.folds, Env.bindings_consAnonList]
  rfl

private theorem lftLe_unfreezeTo_iff {Γ : BC.LftCtx} {F : Finset Lifetime}
    {a b : Option Lifetime} :
    BC.LftLe (Γ.unfreezeTo F) a b ↔ BC.LftLe Γ a b := by
  have go : ∀ {Γ₁ Γ₂ : BC.LftCtx}, Γ₁.live = Γ₂.live → Γ₁.constraints = Γ₂.constraints →
      ∀ {x y}, BC.LftLe Γ₁ x y → BC.LftLe Γ₂ x y := by
    intro Γ₁ Γ₂ hl hc x y h
    induction h with
    | refl he => exact .reflOld he
    | assum hm => exact .assum (hc ▸ hm)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd =>
        cases hd with
        | emptyDead he => exact .deadLe (.emptyDead he)
        | dead he hn => exact .deadLe (.dead he (hl ▸ hn))
  exact ⟨go (Γ₁ := Γ.unfreezeTo F) (Γ₂ := Γ) rfl rfl,
    go (Γ₁ := Γ) (Γ₂ := Γ.unfreezeTo F) rfl rfl⟩

private theorem tyVarCtx_wf_of_keepsFrozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} (hD : D.WellFormed) (h : TyVarCtx.WellFormed D Δ Γ)
    (hfrz : Γ'.frozen = Γ.frozen)
    (hmono : ∀ α β : Lifetime, BC.LftLive Γ α → BC.LftLive Γ β →
      BC.LftLe Γ (some α) (some β) → BC.LftLe Γ' (some α) (some β)) :
    TyVarCtx.WellFormed D Δ Γ' := by
  refine h.withLifetimes
    (fun ht => BC.Ty.AllFrozen.mono (by rw [hfrz]) (h.frozen ht)) (fun hc => ?_)
  obtain ⟨τ, ht, hf⟩ := h.forget hc
  refine ⟨τ, ht, BorrowCheck.BC.Forgettable.keep (F := Γ.frozen) hD subset_rfl
    (fun c hc => ?_) (fun _ hx hn => absurd hx hn) (fun _ hβ => by simp at hβ)
    (fun a ha => (h.frozen ht).lifetimes_frozen a ha) (h.typesWf ht).toL (h.typesWf ht).closed hf⟩
  obtain ⟨hs, hl, hle⟩ := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
  exact BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
    ⟨by rw [hfrz]; exact hs, by rw [hfrz]; exact hl,
      hmono c.shorter c.longer (Γ.frozenLive hs) (Γ.frozenLive hl) hle⟩

private theorem evalOp_chain_upConstraints {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) :
    ∀ k ≤ ops.length, (Ωs k).upConstraints = Ω.upConstraints := by
  intro k
  induction k with
  | zero => intro _; rw [h0]
  | succ k ih =>
      intro hk
      have hs := EvalOp.upConstraints_eq (hchain k (by omega) ops[k]
        (List.getElem?_eq_getElem (by omega)))
      simp only [Env.upConstraints_consAnonList] at hs
      exact hs.trans (ih (by omega))

theorem call_frozen_induction_step_prot
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks) :
    CallFrozenInductionStepProt D Δ Γ₀ := by
  intro n hLower Γ_bc Γ_l Φ Ω p f αs τs ops ν protectedSymbols Out hinj hτsym hty hf hf_live hc
    hcons_c hiso_c hval_c hout_c hi hold hv hbc hΦ hP3
  cases n with
  | zero =>
      exact ⟨.outOfFuel, .callOutOfFuel rfl rfl rfl, trivial, trivial, trivial⟩
  | succ n =>
      have hopid : operandWithSymbolicIds ν = id := funext (operandWithSymbolicIds_eq_self ν)
      simp only [statementWithSymbolicIds, hopid, List.map_id] at hbc
      cases hbc with
      | call he hdecl hlenα hlenτ hmops hminputs0 hσc hαs0 hτs0 hwargs0 hconstraints0
          hmove0 hcopy0 hforget0 hΩs0 hstart0 hυs0 hops0 hargs0 hout0 hacc0 hdrop hcompat hwrite0
          hOut =>
          injection he with hp hf' hα ht' hop
          subst hp
          subst hf'
          subst hα
          subst ht'
          subst hop
          rename_i f_d m τ_out τ_dest π_dest Ω' σc ΩsL υsL
          subst hσc
          have hout : τ_out =
              BC.Ty.substFunDecl f_d αs (τs.map (BC.Ty.substSymbolicIds ν)) f_d.output := by
            rw [hout0, BC.Ty.subst_funSubstParams]
          have hminputs : m = f_d.inputs.length := hmops.trans hminputs0
          have hαs : ∀ α ∈ αs, BC.LftLive Γ_bc α := by
            intro α hα
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
            exact hαs0 i hi
          have hτs : ∀ τ ∈ τs.map (BC.Ty.substSymbolicIds ν), BC.Ty.LiveLifetimes Γ_bc τ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
            exact hτs0 j hj
          have hwargs : ∀ τ ∈ τs.map (BC.Ty.substSymbolicIds ν), BC.Ty.WellFormed D Δ.toBC τ := by
            intro τ hτ
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
            exact hwargs0 j hj
          have hconstraints : ∀ c ∈ f_d.lifetimeConstraints,
              BC.LftLe Γ_bc (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer) := by
            intro c hc
            have h := hconstraints0 c hc
            rwa [BC.FunDecl.substParams_lft, BC.FunDecl.substParams_lft] at h
          have hmove : ∀ j τ, (τs.map (BC.Ty.substSymbolicIds ν))[j]? = some τ →
              f_d.varIsMove j = true → τ.Moveable D Δ.toBC := by
            intro j τ hj hc
            obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
            exact hmove0 j hj' hc
          have hcopy : ∀ j τ, (τs.map (BC.Ty.substSymbolicIds ν))[j]? = some τ →
              f_d.varIsCopy j = true → BC.Copyable D Δ.toBC τ := by
            intro j τ hj hc
            obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
            exact hcopy0 j hj' hc
          have hforget : ∀ j τ, (τs.map (BC.Ty.substSymbolicIds ν))[j]? = some τ →
              f_d.varIsForget j = true → BC.Forgettable D Δ.toBC Γ_bc ∅ false τ := by
            intro j τ hj hc
            obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
            exact hforget0 j hj' hc
          let Ωs : Nat → BC.Env := fun k => (ΩsL[k]?).getD ⟨[]⟩
          let υs : Nat → BC.Ty := fun k => (υsL[k]?).getD (.var "")
          have hΩs : ∀ k (hk : k < ΩsL.length), Ωs k = ΩsL[k] := by
            intro k hk
            simp [Ωs, List.getElem?_eq_getElem hk]
          have hυs : ∀ k (hk : k < υsL.length), υs k = υsL[k] := by
            intro k hk
            simp [υs, List.getElem?_eq_getElem hk]
          have hstart : Ωs 0 = Ω.toBCWithSymbolicIds ν := by
            rw [hΩs 0 (by omega)]
            exact hstart0
          have hops : ∀ k < m, ∀ op, ops[k]? = some op →
              BC.EvalOp D Δ.toBC Γ_bc (Ωs k) op (υs k) (Ωs (k + 1)) := by
            intro k hk op hget
            obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hget
            rw [hΩs k (by omega), hΩs (k + 1) (by omega), hυs k (by omega)]
            exact hops0 k hk'
          have hargs : ∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
              BC.Subtype D Δ.toBC Γ_bc ∅ (υs k)
                (BC.Ty.substFunDecl f_d αs (τs.map (BC.Ty.substSymbolicIds ν)) τ) := by
            intro k hk x τ hget
            obtain ⟨hk', hkeq⟩ := List.getElem?_eq_some_iff.mp hget
            have h := hargs0 k (by omega)
            rw [BC.Ty.subst_funSubstParams] at h
            rw [hυs k (by omega)]
            simpa only [hkeq] using h
          have hacc : BC.Env.PlaceProj Γ_bc (Ωs m) p BC.Capa.mut τ_dest π_dest := by
            rw [hΩs m (by omega)]
            exact hacc0
          have hwrite : BC.Env.Write (Ωs m) π_dest τ_out Ω' := by
            rw [hΩs m (by omega)]
            exact hwrite0
          clear_value Ωs υs
          have hsteps_bc : ∀ k < ops.length, ∀ op, ops[k]? = some op →
              BC.EvalOp D Δ.toBC Γ_bc (Ωs k) (operandWithSymbolicIds ν op) (υs k) (Ωs (k + 1)) := by
            simpa only [hmops, operandWithSymbolicIds_eq_self] using hops
          have hvalidΩs : ∀ k ≤ ops.length, BC.Env.ValidLifetimes Γ_bc (Ωs k) := by
            intro k
            induction k with
            | zero =>
                intro _
                rw [hstart]
                exact hval_c
            | succ k ih =>
                intro hk
                exact (BC.EvalOp.freshBelow (γ := default)
                  (hsteps_bc k (by omega) ops[k] (List.getElem?_eq_getElem (by omega)))
                  (ih (by omega))).2
          have hsteps : ∀ k < ops.length, ∀ op, ops[k]? = some op →
              BC.EvalOp D Δ.toBC Γ_l (Ωs k) (operandWithSymbolicIds ν op) (υs k) (Ωs (k + 1)) := by
            intro k hk op hget
            refine (hcons_c.evalOp_forward (hsteps_bc k hk op hget) fun z hz hm => ?_).1
            obtain ⟨q, hq, hzq⟩ := BC.Env.mem_lifetimes_iff.mp hm
            exact (Finset.mem_sdiff.mp hz).2
              (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalidΩs k (by omega) q.1 q.2 hq) z hzq)
          obtain ⟨Ωls, values, hlstart, hchain, hstages, htypes, hheldArgs, hkitArgs⟩ :=
            arguments_sim_framed_namespace hinj hf hc hty hstart hsteps hi hv
          have hupArgs : (Ωls ops.length).upConstraints = Ω.upConstraints :=
            evalOp_chain_upConstraints hlstart hchain ops.length le_rfl
          have hwf := hD.funDecl hdecl
          have hlenτraw : τs.length = f_d.typeVars.length := by
            simpa only [List.length_map] using hlenτ
          have hwargsRaw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC := by
            intro τ hτ
            exact wellFormed_of_namespace hinj
              (hwargs _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩))
          obtain ⟨σ, hσlft, hσty, hfresh, hfallback, hfull⟩ :=
            exists_freshSubst_full f_d Γ_l αs τs (Ωls ops.length)
              hwf.1 hwf.2.1 hlenα hlenτraw
          have hfresh_bc : SubstFresh σ.applyLft f_d Γ_bc αs τs (Ωls ops.length) :=
            ⟨hfresh.1, fun α hα => ⟨fun hm => (hfresh.2 α hα).1 (hcons_c.live_sub hm),
              (hfresh.2 α hα).2⟩⟩
          obtain ⟨hresidual, hargInv, hargFrame, hargVars⟩ :=
            hstages ops.length (Nat.le_refl _)
          have hwvalues (k : Nat) (hk : k < ops.length) :
              (values k).WellFormed D Δ (Env.hctx Γ_l (Env.consAnonList
                ((List.range ops.length).map values).reverse (Ωls ops.length))) ∅ := by
            apply held_value_wellFormed hargInv
            exact List.mem_reverse.mpr
              (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
          have hlargsLive : ∀ τ ∈ τs, τ.LiveLifetimes Γ_bc := by
            intro τ hτ
            exact allLiveLifetimes_of_substSymbolicIds ν τ
              (hτs _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩))
          have hlargsRaw : ∀ τ ∈ τs, τ.ValidLifetimes Γ_bc :=
            fun τ hτ => (hlargsLive τ hτ).allValid
          have hinputTypesCaller : ∀ k < ops.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ_l ∅ (values k) (τ.subst σ) := by
            intro k hk x τ hget
            have hmem : (x, τ) ∈ f_d.inputs := List.mem_of_getElem? hget
            have hwτ : τ.WellFormed D f_d.tyVarCtx := by
              apply hwf.typesWf
              exact List.mem_append_left _ (List.mem_map.mpr
                ⟨(x, τ), List.mem_append_left _ hmem, rfl⟩)
            have hsτ : τ.symbolicIds = ∅ := by
              obtain ⟨-, -, -, -, -, -, -, hsymbols, -⟩ := hwf
              exact hsymbols _ (List.mem_append_left _
                (List.mem_map.mpr ⟨(x, τ), hmem, rfl⟩))
            have hsub_bc := hargs k (by simpa only [hmops] using hk) x τ hget
            have hv_k_bc : (υs k).ValidLifetimes Γ_bc :=
              evalOp_value_allValid (hsteps_bc k hk ops[k] (List.getElem?_eq_getElem hk))
                (hvalidΩs k (by omega))
            have hwf_target : (BC.Ty.substFunDecl f_d αs (τs.map (BC.Ty.substSymbolicIds ν)) τ).WellFormed
                D Δ.toBC := substFunDecl_wellFormed hD hlenτ hwargs hwτ
            have hv_target_bc : (BC.Ty.substFunDecl f_d αs (τs.map (BC.Ty.substSymbolicIds ν)) τ).ValidLifetimes
                Γ_bc := by
              have hlay := substFunDecl_substSymbolicIds_layout (αs := αs) ν hD hlenτraw.symm hwargsRaw hwτ hsτ
              have hval_raw : (BC.Ty.substFunDecl f_d αs τs τ).ValidLifetimes Γ_bc := by
                have hlay2 := (subst_layoutEquivalent_substFunDecl_of_signature hD hwf hσlft hσty
                  hlenτraw hwargsRaw (List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ), hmem, rfl⟩))).1
                exact (hlay2.allValidLifetimes Γ_bc).mp
                  (signature_subst_allValid hwf hσlft hσty hαs hlargsRaw
                    (fun τ hτ => (hwargsRaw τ hτ).closed)
                    (List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ), hmem, rfl⟩)))
              exact (hlay.allValidLifetimes Γ_bc).mp
                ((allValidLifetimes_substSymbolicIds ν Γ_bc _).mpr hval_raw)
            have hcw_k : (values k).toBC.Closed := ((hwvalues k hk).weak hD).toBC_closed
            have hw_kL : (υs k).WellFormedL D Δ.toBC := by
              rw [← htypes k hk, Value.toBCWithSymbolicIds]
              exact (hwvalues k hk).toBC.substSymbolicIds hcw_k.toLCv ν
            have hc_k : (υs k).Closed := by
              rw [← htypes k hk, Value.toBCWithSymbolicIds]
              exact BC.Ty.ClosedIn.substSymbolicIds ν hcw_k
            have hsub_l : BC.Subtype D Δ.toBC Γ_l ∅ (υs k)
                (BC.Ty.substFunDecl f_d αs (τs.map (BC.Ty.substSymbolicIds ν)) τ) :=
              hcons_c.subtype_forward hD hw_kL hc_k hwf_target.toL hwf_target.closed hsub_bc
                (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (BC.Ty.lifetimes_allLive hv_k_bc z hm))
                (fun z hz hm => (Finset.mem_sdiff.mp hz).2
                  (BC.Ty.lifetimes_allLive hv_target_bc z hm))
                (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
            apply input_hasType_subst hD hwf hσlft hσty hlenτraw hwargsRaw hget
            apply hasType_of_namespace_layout hD hinj (hwvalues k hk)
              (substFunDecl_wellFormed hD hlenτraw hwargsRaw hwτ)
              (substFunDecl_substSymbolicIds_layout ν hD hlenτraw.symm hwargsRaw hwτ hsτ).symm
            rw [htypes k hk]
            exact hsub_l
          have heargsRaw : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ_bc :=
            BC.Tys.LiveLifetimes.endable hwargsRaw hlargsLive
          have hmoveRaw : ∀ j τ, τs[j]? = some τ → f_d.varIsMove j = true →
              τ.Moveable D Δ.toBC := by
            intro j τ hget hclause
            apply (BC.Ty.isMoveable_substSymbolicIds τ ν).mp
            exact hmove j _ (by rw [List.getElem?_map, hget]; rfl) hclause
          have hcopyRaw : ∀ j τ, τs[j]? = some τ → f_d.varIsCopy j = true →
              BC.Copyable D Δ.toBC τ := by
            intro j τ hget hclause
            have h := hcopy j _ (by rw [List.getElem?_map, hget]; rfl) hclause
            rwa [BC.Ty.substSymbolicIds_eq_self_of_symbolicIds _
              (hτsym τ (List.mem_of_getElem? hget))] at h
          have hforgetRaw : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
              BC.Forgettable D Δ.toBC Γ_bc ∅ false τ := by
            intro j τ hget hclause
            apply forgettable_of_namespace hD hinj (hwargsRaw τ (List.mem_of_getElem? hget))
            exact hforget j _ (by rw [List.getElem?_map, hget]; rfl) hclause
          have hleninputs : ops.length = f_d.inputs.length := hmops.symm.trans hminputs
          have hcontext := callee_context_morphism hwf hσlft hconstraints hfresh_bc
          have hcontextEq := callee_liftContext_equiv hwf hσlft hαs hcontext
          have hdeclared := declared_types_subst_wellFormed hD hwf hlenτraw hσty hwargsRaw
          have hentrySource : Env.SimInvariant D Δ Γ_l
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length) := by
            simpa only [hleninputs] using hargInv
          have hentryVars : ∀ b ∈ (Env.consAnonList
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).bindings,
              ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ := by
            simpa only [hleninputs] using hargVars
          have hargsBC_bc : ∀ k < f_d.inputs.length, (values k).toBC.ValidLifetimes Γ_bc := by
            intro k hk
            have hk' : k < ops.length := by omega
            have hv := evalOp_value_allValid
              (hsteps_bc k hk' ops[k] (List.getElem?_eq_getElem hk')) (hvalidΩs k (by omega))
            rw [← htypes k hk', Value.toBCWithSymbolicIds] at hv
            exact (allValidLifetimes_substSymbolicIds ν Γ_bc _).mp hv
          have hargsBC : ∀ k < f_d.inputs.length, (values k).toBC.ValidLifetimes Γ_l := fun k hk =>
            BC.Ty.ValidLifetimes.monoLive (fun _ h => hcons_c.live_sub h) (hargsBC_bc k hk)
          have hargsUp : ∀ c ∈ (Ωls ops.length).upConstraints, ∀ β : Lifetime,
              BC.LftLe Γ_l (some c.longer) (some β) →
              ∀ k < f_d.inputs.length, β ∉ (values k).toBC.lifetimes := by
            intro c hc β hle k hk hβ
            have hβ_bc : β ∈ Γ_bc.live := BC.Ty.lifetimes_allLive (hargsBC_bc k hk) β hβ
            exact hiso_c.target_isolated c (hupArgs ▸ hc) β hβ_bc hle
          /- The caller's old landing kits at the post-operand state (round m106I, plan item C):
             from the realized pre-state (`hold`) through the argument chain. -/
          have hkitEntry : Env.OldKits_m106I D Γ_l
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length) := by
            simpa only [hleninputs] using
              hkitArgs (Env.OldKits_m106I.of_named hold.1 hold.2.1
                (Env.CallReady.toSyn_m411A hold.2.2.1 hold.1) hold.2.2.2) ops.length (Nat.le_refl _)
          have hentry := callee_entry (f_d := f_d) (σ := σ) hentrySource
            hkitEntry.1.loansLanded hkitEntry.2.1.promiseLanded hkitEntry.2.2.1 hkitEntry.2.2.2
            hdeclared hargsBC hargsUp
            (by simpa only [hleninputs] using (hheldArgs ops.length (Nat.le_refl _)).1)
            (by simpa only [hleninputs] using (hheldArgs ops.length (Nat.le_refl _)).2)
          have hinputDeclared : ∀ k < f_d.inputs.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ_l.freeze ∅ (values k) (τ.subst σ) := by
            intro k hk x τ hget
            have hk' : k < ops.length := by omega
            exact (hinputTypesCaller k hk' x τ hget).mono
              (show BC.Ctx.Le Γ_l Γ_l.freeze from ⟨fun _ hc => .assum hc, fun _ hn => .dead rfl hn⟩)
          have hsignatureLive_bc : ∀ τ ∈ f_d.inputs.map Prod.snd,
              (τ.subst σ).ValidLifetimes Γ_bc := fun τ hτ =>
            signature_subst_allValid hwf hσlft hσty hαs hlargsRaw
              (fun τ hτ => (hwargsRaw τ hτ).closed) (List.mem_append_left _ hτ)
          have hsignatureLive : ∀ τ ∈ f_d.inputs.map Prod.snd,
              (τ.subst σ).ValidLifetimes Γ_l.freeze := fun τ hτ =>
            BC.Ty.ValidLifetimes.monoLive (fun _ hα => hcons_c.live_sub hα)
              (hsignatureLive_bc τ hτ)
          have hupSig : ∀ c ∈ (Ωls ops.length).upConstraints, ∀ β : Lifetime,
              BC.LftLe Γ_l.freeze (some c.longer) (some β) →
              ∀ τ ∈ f_d.inputs.map Prod.snd, β ∉ (τ.subst σ).lifetimes := by
            intro c hc β hle τ hτ hβ
            have hβ_bc : β ∈ Γ_bc.live := BC.Ty.lifetimes_allLive (hsignatureLive_bc τ hτ) β hβ
            exact hiso_c.target_isolated c (hupArgs ▸ hc) β hβ_bc
              (lftLe_freeze_iff.mp hle)
          obtain ⟨Ω_c, Ω_e, hentrySubtype, hentryFrame, hi_e, hb_e, hf_e, hv_e⟩ :=
            declared_entry_framed hentry (callee_entry_held_var_frozen hentryVars)
              hinputDeclared hsignatureLive hupSig
          have hup_e : Ω_e.upConstraints = Ω.upConstraints := by
            rw [hentrySubtype.2]
            simpa [Env.pushCallFrame, FunDecl.envCall] using hupArgs
          have hentryImage : Ω_e.toBC = substEnv σ f_d.env :=
            hb_e.trans (declaredEnv_eq_substEnv f_d σ)
          have hΓ₀ : Γ₀.frozen ⊆ Γ_l.live := fun α hα => Γ_l.frozenLive (hf hα)
          have hsavedValid : ∀ x v, (BC.Binder.named x, v) ∈ (Ωls ops.length).bindings →
              ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live := by
            intro x v hm a ha
            rw [Env.bindings_eq_curFrame_append] at hm
            rcases List.mem_append.mp hm with hm_cur | hm_out
            · have hmem_bc : (x, v.toBC.substSymbolicIds ν) ∈
                  ((Ωls ops.length).toBCWithSymbolicIds ν).bindings := by
                simp only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds, Env.toBC,
                  bindingsToBC, List.mem_map, List.mem_filterMap]
                exact ⟨(x, v.toBC), ⟨(.named x, v), hm_cur, rfl⟩, rfl⟩
              rw [hresidual] at hmem_bc
              have hval_v := hvalidΩs ops.length le_rfl x _ hmem_bc
              exact BC.Ty.lifetimes_allLive
                ((allValidLifetimes_substSymbolicIds ν Γ_bc v.toBC).mp hval_v) a ha
            · rw [← Env.outFrames_bindings, hargFrame] at hm_out
              exact hout_c x v hm_out a ha
          have htransport := callee_sourceTransport hD hwf hcons_c hlenτraw.symm hσlft hσty
            hfallback hfresh hfull hwargsRaw hτsym hlargsLive heargsRaw hmoveRaw hcopyRaw
            hforgetRaw hsavedValid hΓ₀
          have hsig : ∀ α ∈ f_d.lifetimes,
              α ∈ (f_d.lftCtx hwf.validLftCtx).frozen :=
            fun α hα => List.mem_toFinset.mpr hα
          have hcons_e : BC.LftCtx.ConservativeExt
              (liftContext Γ_bc (f_d.lftCtx hwf.validLftCtx) σ.applyLft) Γ_l.freeze :=
            hcons_c.freeze.equiv hcontextEq.1 hcontextEq.2
          have hfrz_e : Γ_l.freeze.frozen =
              Γ_l.live ∪ (liftContext Γ_bc (f_d.lftCtx hwf.validLftCtx) σ.applyLft).frozen := by
            have h1 : Γ_l.freeze.frozen = Γ_l.live :=
              Finset.union_eq_left.mpr Γ_l.frozenLive
            rw [h1]
            exact (Finset.union_eq_left.mpr fun a ha =>
              hcons_c.live_sub (hcontextEq.2.1 a
                ((liftContext Γ_bc (f_d.lftCtx hwf.validLftCtx) σ.applyLft).frozenLive ha))).symm
          have hAe : ∀ p, p ∈ Ω_e.anchors ↔ p ∈ Ω.anchors := by
            have hfoldsA : ∀ f ∈ Ω.folds, f ∈ (Env.consAnonList
                ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).folds :=
              fun f hf => by
                simpa only [hleninputs] using
                  EvalOp.chain_folds_mem hlstart hchain ops.length le_rfl f hf
            have hidA : ∀ a ∈ (Env.consAnonList
                ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).hidden,
                a ∈ Ω.hidden := fun a ha =>
              EvalOp.chain_hidden_mem hlstart hchain ops.length le_rfl a
                (by simpa only [hleninputs] using ha)
            intro p
            refine ⟨fun hp => ?_, fun hp => entry_anchors_mem hentrySubtype p
              (Env.anchors_mem_of_folds hfoldsA p hp)⟩
            rw [EnvSubtype.anchors_eq hentrySubtype] at hp
            refine Env.anchors_sub_of_folds_m262B ?_ (fun f hf => entry_folds_mem _ (hfoldsA f hf))
              (fun a ha => hidA a (entry_hidden_mem hentrySubtype a ?_)) p hp
            · rw [← EnvSubtype.hidden_eq hentrySubtype]
              simpa only [Env.consAnonList_nil] using hi_e.hiddenWf.1
            · rwa [EnvSubtype.hidden_eq hentrySubtype]
          have hhid_e_sub : ∀ a ∈ Ω_e.hidden, a ∈ Ω.hidden := fun a ha =>
            EvalOp.chain_hidden_mem hlstart hchain ops.length le_rfl a
              (by simpa only [hleninputs] using entry_hidden_mem hentrySubtype a ha)
          have hiso_e : Env.UpIsolated
              (liftContext Γ_bc (f_d.lftCtx hwf.validLftCtx) σ.applyLft) Γ_l.freeze Ω_e :=
            (hiso_c.freeze.equiv hcontextEq.2 ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩
              ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩).of_anchors_hidden hup_e hhid_e_sub
              (fun p hp => (hAe p).mp hp)
          have hsaved : FrameTransportOn Γ_l.live (Ωls ops.length) Ω_e.outFrames := by
            rw [hf_e]
            exact ⟨rfl, id, MovesOutside.id Γ_l.live,
              List.forall₂_same.mpr fun p _ => ⟨rfl, fun _ => ⟨.refl _, by simp⟩⟩⟩
          have hbchk_f : f_d.BorrowChecks D hwf := hbchk.2 f f_d hdecl
          obtain ⟨Out_b, hbodyBC, hbodyOut⟩ := hbchk_f
          have hprepared := htransport.entry ν Ω_e protectedSymbols
          have himported : sourceCallerSymbolicIds f_d σ (Ωls ops.length) ⊆
              sourceEntryImportedSymbolicIds f_d σ (Ωls ops.length) Ω_e protectedSymbols := by
            intro symbol hs
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
          have hentryPrepared : Ω_e.toBCWithSymbolicIds ν =
              instantiateEnvWithSymbolicIds ν σ f_d.env := by
            rw [Env.toBCWithSymbolicIds, hentryImage, callee_env_namespace hwf]
          have hval_e : BC.Env.ValidLifetimes
              (liftContext Γ_bc (f_d.lftCtx hwf.validLftCtx) σ.applyLft)
              (Ω_e.toBCWithSymbolicIds ν) := by
            rw [hentryPrepared]
            refine htransport.valid ν (f_d.lftCtx hwf.validLftCtx) f_d.env hinj fun x τ hp => ?_
            simp only [BC.FunDecl.env, List.mem_append, List.mem_map, List.mem_reverse,
              List.mem_singleton] at hp
            rcases hp with (⟨q, -, hq⟩ | hp) | hp
            · obtain ⟨-, rfl⟩ := Prod.mk.inj hq; simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes]
            · rw [BC.Ty.allValidLifetimes_iff_lifetimes]
              obtain ⟨-, -, -, -, hbound, -⟩ := hwf
              exact (hbound τ (List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ), hp, rfl⟩))).1
            · obtain ⟨-, rfl⟩ := Prod.mk.inj hp; simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes]
          have hbodyFixed : blockWithSymbolicIds ν f_d.body = f_d.body := by
            apply checking_block_fixed
            intro s hs
            have he := callee_source_symbolicIds_empty hwf
            have hm : s ∈ blockSymbolicIds f_d.body ∪ f_d.output.symbolicIds :=
              Finset.mem_union_left _ hs
            rw [he] at hm
            exact (Finset.notMem_empty s hm).elim
          have hbodyPrepared : BC.EvalBlock D f_d.tyVarCtx
              (f_d.lftCtx hwf.validLftCtx) f_d.env (blockWithSymbolicIds ν f_d.body) Out_b := by
            rw [hbodyFixed]
            exact hbodyBC
          classical
          obtain ⟨Φ_b, hΦ_b0, hΦ_bs⟩ : ∃ Φ_b : Nat → Finset Lifetime,
              Φ_b 0 = Γ_l.live.filter (fun a => a ∈ Γ_l.frozen ∨ ¬ Env.FreshAtCall_m304A a Ω) ∧
                ∀ k, Φ_b (k + 1) = Φ k ∩ Γ_l.frozen ∪ Γ₀.frozen :=
            ⟨fun k => Nat.casesOn k (Γ_l.live.filter fun a => a ∈ Γ_l.frozen ∨ ¬ Env.FreshAtCall_m304A a Ω)
              fun k => Φ k ∩ Γ_l.frozen ∪ Γ₀.frozen, rfl, fun _ => rfl⟩
          have hΦ_b1 : Φ_b 1 ⊆ Γ_l.frozen := by
            rw [hΦ_bs]
            exact Finset.union_subset Finset.inter_subset_right hf
          have hP3e : Env.TrackedUnexposed D (fun _ => Γ_l.live) Φ_b Ω_e := by
            have h₁ : Env.TrackedUnexposed D (fun k => if k = 0 then ∅ else Γ_l.frozen) Φ_b Ω_e :=
              Env.TrackedUnexposed.callEntry (Ω_args := (Ωls ops.length).withUp ∅) hP3 hargFrame hf_e
                (fun k a ha hn => by
                  refine ⟨ha, fun hΦk => hn ?_⟩
                  rw [hΦ_bs]
                  exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hΦk, ha⟩))
                fun _ _ _ _ _ _ _ _ _ _ _ _ htr => by
                  rcases htr with ⟨h, -⟩ | ⟨_, -, h, -⟩
                  · simp at h
                  · simp at h
            have h₀ : Env.TrackedUnexposed D (fun k => if k = 0 then Γ_l.live else ∅) Φ_b Ω_e :=
              Env.TrackedUnexposed.depth0_avoids fun a ha hn => by
                rw [hΦ_b0, Finset.mem_filter] at hn
                obtain ⟨hav, havV, -⟩ : Env.FreshAtCall_m304A a Ω :=
                  Classical.byContradiction fun h' => hn ⟨ha, .inr h'⟩
                rw [hf_e]
                exact ⟨(Env.AvoidsHard.consAnonList.mp (EvalOp.chain_avoidsHard hlstart hchain
                    hav ops.length le_rfl)).2,
                  (Env.AvoidsViewB.consAnonList.mp (EvalOp.chain_avoidsView hlstart hchain
                    havV ops.length le_rfl)).2⟩
            have h₂ : Env.TrackedUnexposed D (fun k => if k = 0 then ∅ else Γ_l.live \ Γ_l.frozen) Φ_b
                Ω_e := by
              have hM₀ : Env.MembersUnexposed_m210C D Γ_l Ω := by
                simpa only [Env.consAnonList_nil] using hi.outerUnexposed
              have hhw₀ : Env.HiddenWf Γ_l Ω := by
                simpa only [Env.consAnonList_nil] using hi.hiddenWf
              exact Env.TrackedUnexposed.callEntry (Ω_args := (Ωls ops.length).withUp ∅)
                (hM₀.toLive_m238I hhw₀) hargFrame hf_e
                (fun k a ha _ => by
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false] at ha
                  exact Finset.mem_sdiff.mp ha)
                fun _ _ _ _ _ _ _ _ _ _ _ _ htr => by
                  rcases htr with ⟨h, -⟩ | ⟨_, -, h, -⟩
                  · simp at h
                  · simp at h
            refine ((h₁.union h₀).union h₂).mono (fun k a ha => ?_)
              fun _ => subset_rfl
            by_cases hk : k = 0
            · simp only [hk, if_true]
              exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
            · simp only [hk, if_false]
              by_cases hfa : a ∈ Γ_l.frozen
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hfa)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, hfa⟩)
          have hΦ_b : ∀ k, Γ₀.frozen ⊆ Φ_b k := by
            intro k a ha
            cases k with
            | zero =>
                rw [hΦ_b0, Finset.mem_filter]
                exact ⟨Γ_l.frozenLive (hf ha), .inl (hf ha)⟩
            | succ k =>
                rw [hΦ_bs]
                exact Finset.mem_union_right _ ha
          obtain ⟨o_b, hbodyExec, hbodyResult⟩ :=
            hLower n (Nat.lt_succ_self _) (Φ := Φ_b) hinj hinj
              (fun _ _ => rfl) himported Finset.subset_union_left
              (callee_source_symbolicIds_empty hwf) hprepared hcons_c
              htransport hty hΓ₀ hf_live
              (fun c hc' => lftLe_freeze_iff.mpr (hc c hc')) hsig
              (fun p hp => (funDecl_env_wellFormed hwf p hp).toV)
              hcons_e hfrz_e hiso_e hval_e hi_e hentryPrepared hv_e hsaved
              hbodyPrepared hΦ_b hP3e
          cases o_b with
          | outOfFuel =>
              exact ⟨.outOfFuel,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs rfl
                  hσlft hσty hlstart hchain hinputTypesCaller hfresh rfl
                  hentrySubtype hentryFrame hbodyExec
                  (Or.inr (by simp only [Outcome.isOutOfFuel]))
                  (Env.VariantsValid.of_hidden hi_e.core.wellFormedAndLive.allLive
                    hi_e.hiddenWf.2.2.1), trivial, trivial, trivial⟩
          | abort =>
              exact ⟨.abort,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs rfl
                  hσlft hσty hlstart hchain hinputTypesCaller hfresh rfl
                  hentrySubtype hentryFrame hbodyExec
                  (Or.inl (by simp only [Outcome.isAbort]))
                  (Env.VariantsValid.of_hidden hi_e.core.wellFormedAndLive.allLive
                    hi_e.hiddenWf.2.2.1), trivial, trivial, trivial⟩
          | state r Γ_l_b Ω_b₀ =>
              classical
              obtain ⟨ρ, hρ, hsim_b, hf_b, hv_b₀, hkc_b⟩ := hbodyResult
              obtain ⟨hi_b₀, Γ_bc_b, ν_b, hcons_b, hfep_b₀, hfrz_b_eq, -, hiso_b₀, hval_b₀,
                hinj_b, hagree_b, hsource_b⟩ := hsim_b
              have hN_b : Env.NCarryR_m262B D Γ_l.live Ω_e Ω_b₀ := hkc_b.2.1
              have hR_b := hkc_b.2.2.1
              have hSy_b : Env.SynCarry_m372B Γ_l.live Ω_e Ω_b₀ := hkc_b.2.2.2
              obtain ⟨hkc_b, hP3_b⟩ := hkc_b.1 hΦ_b hP3e
              obtain ⟨Ω_b, hreorg_b, hcur_b, hi_b, hframe_b, hexact_b, hhid_b, hanc_b, hup_b,
                hlen_b, haf_b, hkept_b, hvars_b⟩ :=
                Env.restoreCallerLayout hD hi_b₀ (hsaved.trans hf_b)
              have hK_b : ∀ X, Env.hctx X Ω_b₀ = Env.hctx X Ω_b := fun X =>
                Env.hctx_congr (fun x => by rw [hhid_b]) (fun q => by rw [hanc_b]) hup_b.symm
              have hv_b := hvars_b hv_b₀
              have hto_b : ∀ ν', Ω_b.toBCWithSymbolicIds ν' = Ω_b₀.toBCWithSymbolicIds ν' := fun ν' => by
                simp only [Env.toBCWithSymbolicIds, Env.toBC, hcur_b]
              replace hbodyExec := hbodyExec.reorg_exit hreorg_b
              rw [← hto_b] at hsource_b
              obtain ⟨Ξ_b, Ω_s, hmem_b, hcontext_b, hlayout_b, hsig_b, hw_s, hprepared_b⟩ :=
                SourceOutcomeWithSymbolicIds.preimage hsource_b fun Ξ Ω hm hu => by
                  obtain ⟨_, _, he, -⟩ := hbodyOut _ hm
                  subst hu
                  cases he
              obtain ⟨Ξ, Ω', he, hbottoms, houtput, hle⟩ := hbodyOut _ hmem_b
              cases he
              obtain ⟨τ_s, hlookup_s, hsub_s⟩ := houtput
              have hwτ_s := lookupVar_wellFormed hw_s hlookup_s
              have houtputSymbols : f_d.output.symbolicIds = ∅ := by
                obtain ⟨-, -, -, -, -, -, -, hsymbols, -⟩ := hwf
                exact hsymbols _ (List.mem_append_right _ (List.mem_singleton_self _))
              have houtputFixed : f_d.output.substSymbolicIds ρ = f_d.output := by
                calc
                  f_d.output.substSymbolicIds ρ = f_d.output.substSymbolicIds id :=
                    BC.Ty.substSymbolicIds_congr _ (by simp [houtputSymbols])
                  _ = f_d.output := BC.Ty.substSymbolicIds_id _
              have hwout_s : f_d.output.WellFormed D f_d.tyVarCtx := by
                exact hwf.typesWf _ (List.mem_append_right _ (List.mem_singleton_self _))
              have hsub_ρ := hsub_s.substSymbolicIds_of_compatRec hD
                (fun hw hl => hw.compat_substSymbolicIds hl ρ) hwτ_s.toL hwτ_s.1
                (BC.Ty.WellFormed.closed _ hwout_s)
              rw [houtputFixed] at hsub_ρ
              have houtputNS : instantiateValueWithSymbolicIds ν σ f_d.output =
                  (f_d.output.subst σ).substSymbolicIds ν :=
                instantiate_source_value_namespace σ ν ν (fun _ _ => rfl)
                  f_d.output hwout_s.toL houtputSymbols
              have hsub_inst : BC.Subtype D Δ.toBC Γ_bc_b ∅
                  (instantiateValueWithSymbolicIds ν σ (τ_s.substSymbolicIds ρ))
                  ((f_d.output.subst σ).substSymbolicIds ν) := by
                rw [hcontext_b, ← houtputNS]
                exact callee_subtype_namespace ν hinj hD hwf hlenτraw hσlft hσty hfresh_bc
                  (fun α ha => Ξ_b.frozenLive (hsig_b α ha))
                  hwargsRaw hlargsRaw hforgetRaw
                  (hwτ_s.substSymbolicIds ρ) hwout_s hsub_ρ
              have hlookup_inst :
                  (instantiateEnvWithSymbolicIds ν σ (Ω_s.substSymbolicIds ρ)).lookupVar BC.outVar =
                    some (instantiateValueWithSymbolicIds ν σ (τ_s.substSymbolicIds ρ)) := by
                rw [instantiate_lookupVar, lookupVar_substSymbolicIds, hlookup_s]
                rfl
              obtain ⟨τ_actual, hlookup_actual, hlayout_out⟩ :=
                layout_lookupVar hlayout_b hlookup_inst
              have hw_actual := lookupVar_wellFormed
                (actual_source_wellFormed hi_b ν_b) hlookup_actual
              have hσLC : ∀ a, (σ.applyTy a).ClosedIn [] := by
                intro a
                by_cases ha : a ∈ f_d.typeVars
                · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
                  exact BC.Ty.WellFormed.closed _
                    (hwargsRaw _ (List.mem_of_getElem? (hσty j a hj)))
                · rw [hfallback a ha]
                  simp [BC.Ty.ClosedIn]
              have hsub_actual : BC.Subtype D Δ.toBC Γ_bc_b ∅ τ_actual
                  ((f_d.output.subst σ).substSymbolicIds ν) :=
                .trans (hlayout_out.symm.subtypeV hD Δ.toBC Γ_bc_b ∅
                  (callee_instantiate_wellFormedV ν hinj hD hwf hlenτraw hσty hwargsRaw
                    (hwτ_s.substSymbolicIds ρ))
                  hw_actual).2 hsub_inst
              have hsupport : (f_d.output.subst σ).symbolicIds ⊆
                  sourceEntryImportedSymbolicIds f_d σ (Ωls ops.length) Ω_e protectedSymbols ∪
                    (blockSymbolicIds f_d.body ∪ f_d.output.symbolicIds) := by
                intro symbol hs
                exact Finset.mem_union_left _
                  (himported (declared_subst_symbolicIds (Ωls ops.length) hfallback houtputSymbols hs))
              have hvalid_actual_bc : τ_actual.ValidLifetimes Γ_bc_b := by
                have hval_b : BC.Env.ValidLifetimes Γ_bc_b (Ω_b.toBCWithSymbolicIds ν_b) := by
                  rw [hto_b]
                  exact hval_b₀
                obtain ⟨⟨y, τ'⟩, hfind, hτ'⟩ := Option.map_eq_some_iff.mp hlookup_actual
                have hmem := List.mem_of_find?_eq_some hfind
                have hy : BC.outVar = y := of_decide_eq_true (by simpa using List.find?_some hfind)
                subst hy; subst hτ'
                exact hval_b _ _ hmem
              have hvalid_out_bc : (f_d.output.subst σ).ValidLifetimes Γ_bc_b := by
                rw [hcontext_b]
                exact BC.Ty.ValidLifetimes.monoLive
                  (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inl ha))
                  (signature_subst_allValid hwf hσlft hσty hαs hlargsRaw
                    (fun τ hτ => (hwargsRaw τ hτ).closed)
                    (List.mem_append_right _ (List.mem_singleton_self _)))
              have hsub_actual_l : BC.Subtype D Δ.toBC Γ_l_b ∅ τ_actual
                  ((f_d.output.subst σ).substSymbolicIds ν) := by
                have hw_out_ν := (callee_wellFormed_subst hD hwf.2.1 hlenτraw hσty hwargsRaw
                  hwout_s).substSymbolicIds ν
                exact hcons_b.subtype_forward hD hw_actual.toL hw_actual.1 hw_out_ν.toL
                  hw_out_ν.closed hsub_actual
                  (fun z hz hm => (Finset.mem_sdiff.mp hz).2
                    (BC.Ty.lifetimes_allLive hvalid_actual_bc z hm))
                  (fun z hz hm => (Finset.mem_sdiff.mp hz).2
                    (BC.Ty.lifetimes_allLive ((allValidLifetimes_substSymbolicIds ν Γ_bc_b _).mpr
                      hvalid_out_bc) z hm))
                  (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
              obtain ⟨τ_raw, hlookup_raw, hsub_raw⟩ :=
                return_bound_pullback_namespace hD hi_b hinj_b hagree_b hsupport
                  (BC.Ty.WellFormed.closed _
                    (callee_wellFormed_subst hD hwf.2.1 hlenτraw hσty hwargsRaw hwout_s))
                  hlookup_actual hsub_actual_l
              obtain ⟨χ, hχ⟩ := hinj.hasLeftInverse
              have hid : χ ∘ ν = id := funext hχ
              have houtputLayout : BC.Ty.LayoutEquivalent D
                  ((f_d.output.subst σ).substSymbolicIds ν) τ_out := by
                rw [hout]
                exact ((subst_layoutEquivalent_substFunDecl_of_signature hD hwf hσlft hσty
                  hlenτraw hwargsRaw (List.mem_append_right _
                    (List.mem_singleton_self _))).1.substSymbolicIds ν).trans
                  (substFunDecl_substSymbolicIds_layout ν hD hlenτraw.symm hwargsRaw
                    hwout_s houtputSymbols)
              have hrawLayout := houtputLayout.substSymbolicIds χ
              simp only [BC.Ty.substSymbolicIds_comp, hid, BC.Ty.substSymbolicIds_id] at hrawLayout
              have hwraw := callee_wellFormed_subst hD hwf.2.1 hlenτraw hσty hwargsRaw
                hwout_s
              have hwdesired := layout_wellFormed hD hrawLayout hwraw.toL
                (BC.Ty.WellFormed.closed _ hwraw)
              have hsub_desired : BC.Subtype D Δ.toBC Γ_l_b ∅ τ_raw (τ_out.substSymbolicIds χ) :=
                .trans hsub_raw (hrawLayout.subtypeRecCS hD .regular Δ.toBC Γ_l_b ∅
                  (BC.Ty.WellFormed.closed _ hwraw)
                  ((hrawLayout.closed_iff hD).mp (BC.Ty.WellFormed.closed _ hwraw)) hwraw.toL
                  hwdesired).1
              have hvalid_desired_bc : (τ_out.substSymbolicIds χ).ValidLifetimes Γ_bc_b :=
                (hrawLayout.allValidLifetimes Γ_bc_b).mp hvalid_out_bc
              have hvalid_desired : (τ_out.substSymbolicIds χ).ValidLifetimes Γ_l_b :=
                BC.Ty.ValidLifetimes.monoLive (fun _ h => hcons_b.live_sub h) hvalid_desired_bc
              have hmove_out : (f_d.output.subst σ).Moveable D Δ.toBC := by
                obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmove_s⟩ := hwf
                exact callee_moveable_subst hσty hmoveRaw hmove_s
              have hmove_desired := (hrawLayout.isMoveable Δ.toBC).mp hmove_out
              have hup_desired : ∀ c ∈ Ω_b.upConstraints, ∀ β,
                  BC.LftLe Γ_l_b (some c.longer) (some β) →
                  β ∉ (τ_out.substSymbolicIds χ).lifetimes := by
                intro c hc β hle hβ
                exact hiso_b₀.target_isolated c (hup_b ▸ hc) β
                  (BC.Ty.lifetimes_allLive hvalid_desired_bc β hβ) hle
              obtain ⟨i_o, j_o, old_out, v_out, Ω_w, Ω_r,
                hget_out, hplace_out, hwiden_out, htype_out, hwrite_out,
                hmove_out_rt, hi_r, himage_r, hframes_r, hv_r, hi_w, hlook_w, hΩ_r, hheld_r, hheld2_r⟩ :=
                widen_move_named_root_framed hi_b hv_b hlookup_raw hsub_desired
                  hvalid_desired hmove_desired hup_desired
              have hup_w : Ω_w.upConstraints = Ω_b₀.upConstraints := by
                cases hwrite_out with | base _ _ hΩw => subst hΩw; exact (Env.upConstraints_update ..).trans hup_b
              have hup_r : Ω_r.upConstraints = Ω_b₀.upConstraints := by
                rw [hΩ_r]
                exact (Env.upConstraints_update ..).trans hup_w
              have hreturned : v_out.toBCWithSymbolicIds ν = τ_out := by
                rw [Value.toBCWithSymbolicIds, htype_out]
                exact namespace_image_of_layout hχ houtputLayout
              have hbottoms_raw : ∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
                  ∃ τ', Ω_b.toBC.lookupVar x = some (.bot τ') := by
                intro x τ hmem
                obtain ⟨τ', hl⟩ := hbottoms x τ hmem
                exact return_bottom_lookup_namespace hlayout_b hl
              obtain ⟨hd_r, hi_pop, hpop_image, hpop_values, hpop_scope⟩ :=
                return_frame_cleanup_held hwf hentrySubtype hbodyExec hwrite_out
                  hmove_out_rt hi_r hbottoms_raw hget_out himage_r
              have hover_frame : ∀ bv ∈ Ω_w.curFrame.bindings, Overwritable Ω_w bv.2 :=
                hi_w.curFrame_overwritable_of_move hlook_w hmove_out_rt.moveable_of_move
                  (by
                    simp only [Env.hctx_congr (Env.mem_hidden_moveHeld hlook_w
                      (w := .bot none (BC.Ty.substSymbolicIds χ τ_out)) rfl)
                      (Env.mem_anchors_moveHeld hlook_w
                      (w := .bot none (BC.Ty.substSymbolicIds χ τ_out)) rfl)
                      (by simp [Env.upConstraints_consAnon, Env.upConstraints_update])]
                    rw [← hΩ_r]
                    exact hd_r)
              have hle_bc_b : Γ_bc_b.Le Γ_bc.freeze := by
                rw [hcontext_b]
                have hlift := liftContext_le hσlft hfresh_bc
                  (fun α ha => (f_d.lftCtx hwf.validLftCtx).frozenLive (hsig α ha)) hle
                exact ⟨fun α ha => hcontextEq.2.1 α (hlift.1 α ha),
                  fun α ha => hcontextEq.2.2.1 α (hlift.2.1 α ha),
                  fun α β hab => hcontextEq.2.2.2 α β (hlift.2.2 α β hab)⟩
              have hkeeps := EvalBlock.keepsFrozen hbodyExec
              set Γ_out : BC.LftCtx := Γ_l_b.unfreezeTo Γ_l.frozen with hΓ_out_def
              have hΓ_l_b_frz : Γ_l_b.frozen = Γ_l.live := by
                rw [hfrz_b_eq]
                exact Finset.union_eq_left.mpr fun a ha =>
                  hcons_c.live_sub (hle_bc_b.1 a (Γ_bc_b.frozenLive ha))
              have hΓ_out_frz : Γ_out.frozen = Γ_l.frozen := by
                change Γ_l_b.frozen ∩ Γ_l.frozen = Γ_l.frozen
                rw [hΓ_l_b_frz]
                exact Finset.inter_eq_right.mpr Γ_l.frozenLive
              have hΓ_out_live_sub : Γ_l.live ⊆ Γ_out.live := fun a ha =>
                Γ_l_b.frozenLive (hΓ_l_b_frz ▸ ha)
              have hΓ_l_b_le_out : Γ_l_b.Le Γ_out.freeze :=
                ⟨fun _ h => h, fun _ h => Finset.mem_union_left _ (Γ_l_b.frozenLive h),
                  fun _ _ h => lftLe_freeze_iff.mpr (lftLe_unfreezeTo_iff.mpr h)⟩
              have hcon_out : ∀ c ∈ Γ_out.constraints,
                  BC.LftLe Γ_l_b (some c.shorter) (some c.longer) :=
                fun _ hc => .assum hc
              have hty_out : TyVarCtx.WellFormed D Δ Γ_out :=
                tyVarCtx_wf_of_keepsFrozen hD hi.core.wellFormedAndLive.tyVarsWf hΓ_out_frz
                  fun α β hα hβ hle => lftLe_unfreezeTo_iff.mpr
                    (hkeeps.2 α β (Finset.mem_union_left _ hα) (Finset.mem_union_left _ hβ)
                      (lftLe_freeze_iff.mpr hle))
              have hfep_b_frz : BC.LftCtx.FrozenElimPreserved Γ_bc.freeze Γ_l.freeze Γ_bc_b Γ_l_b := by
                have hlive_e : (liftContext Γ_bc (f_d.lftCtx hwf.validLftCtx) σ.applyLft).live =
                    Γ_bc.freeze.live :=
                  BC.LftCtx.ConservativeExt.le_live_eq hcontextEq.2
                intro F G hF hG h0 α hα β hβ hle
                have hF' : F ⊆ Γ_l.freeze.frozen \
                    (liftContext Γ_bc (f_d.lftCtx hwf.validLftCtx) σ.applyLft).live := by
                  rwa [hlive_e]
                have hG' : G ⊆ (liftContext Γ_bc (f_d.lftCtx hwf.validLftCtx) σ.applyLft).frozen :=
                  fun x hx => hcontextEq.1.2.1 x (hG hx)
                have h0' : ∀ a ∈ F, ∀ b ∈ (liftContext Γ_bc (f_d.lftCtx hwf.validLftCtx) σ.applyLft).live,
                    BC.LftLe Γ_l.freeze (some a) (some b) →
                    ∃ δ ∈ G, BC.LftLe (liftContext Γ_bc (f_d.lftCtx hwf.validLftCtx) σ.applyLft)
                      (some δ) (some b) := by
                  intro a ha b hb hlab
                  obtain ⟨δ, hδ, hδb⟩ := h0 a ha b (hlive_e ▸ hb) hlab
                  exact ⟨δ, hδ, hcontextEq.1.2.2 δ b hδb⟩
                exact hfep_b₀ F G hF' hG' h0' α hα β hβ hle
              have hcons_out : BC.LftCtx.ConservativeExt Γ_bc Γ_out :=
                hcons_c.unfreezeTo hcons_b hle_bc_b hfep_b_frz hkeeps.1
                  (fun a b ha hb => hkeeps.2 a b (Finset.mem_union_left _ ha)
                    (Finset.mem_union_left _ hb))
              have hfep_out_frz : BC.LftCtx.FrozenElimPreserved Γ_bc.freeze Γ_l.freeze Γ_bc Γ_out := by
                have hlive_end : Γ_bc_b.live = Γ_bc.live :=
                  BC.LftCtx.ConservativeExt.le_live_eq (Γ' := Γ_bc.freeze) hle_bc_b
                intro F G hF hG h0 α hα β hβ hle
                obtain ⟨δ, hδ, hδβ⟩ := hfep_b_frz F G hF hG h0 α hα β
                  (hlive_end.symm ▸ hβ) (lftLe_unfreezeTo_iff.mp hle)
                exact ⟨δ, hδ, lftLe_freeze_iff.mp (hle_bc_b.2.2 δ β hδβ)⟩
              have hiso_out_b₀ : Env.UpIsolated Γ_bc Γ_out Ω_b₀ :=
                hiso_b₀.unfreezeTo_return hle_bc_b
              /- Hidden/anchor/upConstraints equalities at entry and return. -/
              have hhid_args_iff : ∀ a, a ∈ (Env.consAnonList
                  ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).hidden ↔
                  a ∈ Ω.hidden := by
                intro a
                refine ⟨fun ha => EvalOp.chain_hidden_mem hlstart hchain ops.length le_rfl a
                  (by simpa only [hleninputs] using ha), fun ha => ?_⟩
                rw [Env.hidden_eq_folds] at ha ⊢
                obtain ⟨f, hf, haf⟩ := List.mem_flatMap.mp ha
                exact List.mem_flatMap.mpr ⟨f, by
                  simpa only [hleninputs] using
                    EvalOp.chain_folds_mem hlstart hchain ops.length le_rfl f hf, haf⟩
              have hhid_e_iff : ∀ a, a ∈ Ω_e.hidden ↔ a ∈ Ω.hidden := by
                intro a
                refine ⟨hhid_e_sub a, fun ha => ?_⟩
                rw [EnvSubtype.hidden_eq hentrySubtype]
                exact Env.hidden_mem_of_folds entry_folds_mem a ((hhid_args_iff a).mpr ha)
              have hle_e : BC.Ctx.Le (Env.hctx Γ_l (Env.consAnonList
                  ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)))
                  (Env.hctx Γ_l Ω_e) :=
                Env.hctx_le_of_anchors (entry_hidden_mem hentrySubtype)
                  (entry_anchors_mem hentrySubtype)
                  (Env.hctx_up_of_sub
                    (by rw [Env.upConstraints_consAnonList, hup_e, hupArgs])
                    (fun x hx => .inl ((hhid_e_iff x).mpr ((hhid_args_iff x).mp hx)))
                    (fun c _ hcl hcnh => ⟨hcl, fun hx => hcnh (entry_hidden_mem hentrySubtype _ hx)⟩))
              have hentryLe : BC.Ctx.Le Γ_l Γ_l.freeze :=
                ⟨fun _ hc => .assum hc, fun _ hn => .dead rfl hn⟩
              have hreturnLe : BC.Ctx.Le Γ_l_b Γ_out :=
                ⟨fun _ hc => .assum hc, fun _ hn => .dead rfl hn⟩
              have he_live' : ∀ x ∈ Ω_e.hidden, x ∉ Γ_l.freeze.live := by
                simpa only [Env.consAnonList_nil] using hi_e.hiddenWf.not_live
              have he_live : ∀ x ∈ Ω_e.hidden, x ∉ Γ_l.live := he_live'
              have hle_entry : BC.Ctx.Le (Env.hctx Γ_l Ω_e) (Env.hctx Γ_l.freeze.thaw Ω_e) :=
                Env.hctx_le_thaw Γ_l Ω_e
              have hb_live : ∀ x ∈ Ω_b.hidden, x ∉ Γ_l_b.live := by
                simpa only [Env.consAnonList_nil] using hi_b.hiddenWf.not_live
              have hle_ret : BC.Ctx.Le (Env.hctx Γ_l_b.thaw Ω_b) (Env.hctx Γ_out Ω_b) :=
                Env.hctx_thaw_le Γ_out Ω_b
              have hup_entry_thaw : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden →
                  c.longer ∈ Γ_l.thaw.live → c.longer ∉ Ω.hidden →
                  BC.LftLe (Env.hctx Γ_l.freeze.thaw Ω_e) (some c.shorter) (some c.longer) :=
                Env.hctx_up_of_sub (by rw [hup_e])
                  (fun x hx => .inl ((hhid_e_iff x).mpr hx))
                  (fun _ _ hcl hcnh => ⟨hcl, fun hx => hcnh ((hhid_e_iff _).mp hx)⟩)
              have hhid_ret_iff : ∀ a, a ∈ (Env.consAnonList [v_out] Ω_r.popFrame).hidden ↔
                  a ∈ Ω_b.hidden := fun a =>
                ⟨return_hidden_mem (Place.read_at_output hplace_out) hwiden_out hwrite_out hΩ_r a,
                 return_hidden_sup_m21w3 (Place.read_at_output hplace_out) hwiden_out hwrite_out hΩ_r a⟩
              have hup_pop : (Env.consAnonList [v_out] Ω_r.popFrame).upConstraints = Ω_b₀.upConstraints := by
                simpa [Env.upConstraints_consAnonList, Env.popFrame] using hup_r
              have hE_up_ret : ∀ c ∈ (Env.consAnonList [v_out] Ω_r.popFrame).upConstraints,
                  c.shorter ∈ (Env.consAnonList [v_out] Ω_r.popFrame).hidden →
                  c.longer ∈ Γ_l_b.thaw.live →
                  c.longer ∉ (Env.consAnonList [v_out] Ω_r.popFrame).hidden →
                  BC.LftLe (Env.hctx Γ_out.thaw (Env.consAnonList [v_out] Ω_r.popFrame))
                    (some c.shorter) (some c.longer) :=
                Env.hctx_up_of_sub subset_rfl (fun _ hx => .inl hx) (fun _ _ hcl hcnh => ⟨hcl, hcnh⟩)
              have hfin_up_ret : ∀ c ∈ Ω_b₀.upConstraints, c.shorter ∈ Ω_b₀.hidden →
                  c.longer ∈ Γ_l_b.thaw.live → c.longer ∉ Ω_b₀.hidden →
                  BC.LftLe (Env.hctx Γ_out.thaw (Env.consAnonList [v_out] Ω_r.popFrame))
                    (some c.shorter) (some c.longer) :=
                Env.hctx_up_of_sub (by rw [hup_pop])
                  (fun x hx => .inl ((hhid_ret_iff x).mpr (hhid_b ▸ hx)))
                  (fun _ _ hcl hcnh => ⟨hcl, fun hx => hcnh (hhid_b ▸ (hhid_ret_iff _).mp hx)⟩)
              have hle_pop_ret : BC.Ctx.Le (Env.hctx Γ_out Ω_b)
                  (Env.hctx Γ_out (Env.consAnonList [v_out] Ω_r.popFrame)) :=
                Env.hctx_le_of_anchors
                  (return_hidden_mem (Place.read_at_output hplace_out) hwiden_out hwrite_out hΩ_r)
                  (return_anchors_mem (Place.read_at_output hplace_out) hwiden_out hwrite_out hΩ_r)
                  (Env.hctx_up_of_sub (by rw [hup_pop, hup_b])
                    (fun x hx => .inl ((hhid_ret_iff x).mpr hx))
                    (fun _ _ hcl hcnh => ⟨hcl, fun hx => hcnh ((hhid_ret_iff _).mp hx)⟩))
              /- The kill-steps of the frames below the caller, from the caller's invariant
                 across the body and the restore. -/
              have hk_entry : Env.CallerKillSteps D Δ Γ_out Γ_l_b.frozen (Env.hctx Γ_l Ω_e)
                  Ω_e.outFrames := by
                rw [hf_e]
                have hFh : ∀ a ∈ Γ_l_b.frozen, a ∉ (Env.consAnonList
                    ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).hidden :=
                  fun a ha hh => hentrySource.hiddenWf.not_live a hh (hΓ_l_b_frz ▸ ha)
                have hks := (Env.SimInvariant.callerKillSteps_outer hentrySource Γ_l_b.frozen hFh).mono_ctx
                  hle_e fun _ ha hfr => ⟨ha, hΓ_out_frz ▸ hfr⟩
                intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
                obtain ⟨h1, h2⟩ := hks π_b ℓ α₀ α τ_p_0 τ_p w (envRead_of_withUp hr) hnv hout hF hfr
                  (hfold.imp id fun hni ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hpr, hrf, hm⟩ =>
                    hni ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hpr, envRead_to_withUp hrf, hm⟩)
                exact ⟨fun hc => h1 (hc.imp id fun ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hpr, hvis, hrf, hm⟩ =>
                    ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hpr, hvis, envRead_of_withUp hrf, hm⟩), h2⟩
              have hk_b : Env.CallerKillSteps D Δ Γ_out Γ_l_b.frozen (Env.hctx Γ_out Ω_b)
                  Ω_b.outFrames := by
                have hF_b : Γ_l_b.frozen ⊆ Γ_l.live := by rw [hΓ_l_b_frz]
                have h_b := hkc_b.1 1 (Γ_l_b.frozen \ Γ_l.frozen)
                  (fun a ha => Finset.mem_sdiff.mpr ⟨hF_b (Finset.mem_sdiff.mp ha).1,
                    fun h₀ => (Finset.mem_sdiff.mp ha).2 (hΦ_b1 h₀)⟩)
                  (hk_entry.mono_ctx (Γ' := Γ_l.freeze.thaw) hle_entry fun _ ha _ =>
                    ⟨(Finset.mem_sdiff.mp ha).1, hΓ_out_frz.symm ▸ (Finset.mem_sdiff.mp ha).2⟩)
                simp only [Function.iterate_one] at h_b
                have h_b' := h_b.of_afterCurFrame hlen_b haf_b
                rw [hK_b] at h_b'
                exact h_b'.mono_ctx hle_ret
                  fun a ha hfr => ⟨Finset.mem_sdiff.mpr ⟨ha, hΓ_out_frz ▸ hfr⟩, Finset.notMem_empty _⟩
              have hr_b : Env.RevealPayload D Δ (Env.hctx Γ_out Ω_b) (Γ_l_b.frozen \ Γ_out.frozen)
                  Ω_b.outFrames := by
                have hF_b : Γ_l_b.frozen ⊆ Γ_l.live := by rw [hΓ_l_b_frz]
                have horc : Env.OuterRevealedCovered D Δ Γ_l (Env.consAnonList
                    ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)) :=
                  hentrySource.outerRevealedCovered
                have h_e : Env.RevealPayload D Δ (Env.hctx Γ_l.freeze.thaw Ω_e)
                    (Γ_l_b.frozen \ Γ_out.frozen) (Env.outFrames^[0 + 1] Ω_e) := by
                  simp only [Nat.zero_add, Function.iterate_one]
                  refine ((horc.revealPayload fun a ha => ⟨hΓ_out_frz ▸ (Finset.mem_sdiff.mp ha).2,
                      fun hh => hentrySource.hiddenWf.not_live a hh
                        (hF_b (Finset.mem_sdiff.mp ha).1)⟩).of_outFrames_eq
                    (by rw [hf_e, Env.outFrames_consAnonList]; rfl)).mono ?_ (Finset.Subset.refl _)
                  exact hle_e.trans hle_entry
                have h_b := hkc_b.2 1 _ (fun a ha => Finset.mem_sdiff.mpr
                  ⟨hF_b (Finset.mem_sdiff.mp ha).1,
                    fun h => (Finset.mem_sdiff.mp ha).2 (hΓ_out_frz.symm ▸ hΦ_b1 h)⟩)
                  h_e
                simp only [Function.iterate_one] at h_b
                have h_b' := h_b.of_outFrames_eq (Env.outFrames_eq_of_afterCurFrame haf_b)
                rw [hK_b] at h_b'
                exact h_b'.mono hle_ret (Finset.Subset.refl _)
              have hframe_r : FrameTransportOn Γ_l.live (Ωls ops.length) Ω_r.outFrames := by
                rw [hframes_r]
                exact hframe_b
              have hFΓ : Γ_l.frozen ⊆ Γ_l.live := fun _ h => Γ_l.frozenLive h
              have hfrzCarry : Env.ReturnFrzCarry Γ_out [v_out] Ω_r := by
                have hout_e : Env.OuterFrz Γ_l.frozen 1 Ω_e := fun x v hm => by
                  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hf_e] at hm
                  have h := hentrySource.core.outerFrozen x v
                    (by rwa [Env.outFrames_consAnonList])
                  rw [Env.hctx_frozen] at h
                  exact (Finset.subset_union_right.trans h).trans
                    (Finset.union_subset_union subset_rfl
                      (Env.reach_mono_of_anchors subset_rfl (entry_anchors_mem hentrySubtype)))
                have h_b := hkc_b.frz 1 Γ_l.frozen hFΓ hout_e
                intro x v' hm
                rw [popFrame_outFrames, hframes_r, Env.outFrames_eq_of_afterCurFrame haf_b] at hm
                simp only [Env.frz, hΓ_out_frz]
                refine (h_b x v' (by
                  simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using hm)).trans
                  (Finset.union_subset_union subset_rfl
                    (Env.reach_mono_of_anchors subset_rfl fun p hp => ?_))
                exact return_anchors_mem (Place.read_at_output hplace_out) hwiden_out hwrite_out
                  hΩ_r p (by rw [hanc_b]; exact hp)
              have hanchCarry : Env.ReturnAnchCarryP_m167B Γ_out [v_out] Ω_r := by
                have hmono_e : Γ_l.frozen ∪ Env.frz Γ_l (Env.consAnonList _ _) ⊆
                    Γ_l.frozen ∪ Ω_e.reach Γ_l.frozen :=
                  Finset.union_subset_union subset_rfl
                    (Env.reach_mono_of_anchors subset_rfl (entry_anchors_mem hentrySubtype))
                have hb_e : Env.OuterFrzB_m155I Γ_l.frozen 1 Ω_e := fun x v hm => by
                  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hf_e] at hm
                  have h := hentrySource.core.outerFrozen x v
                    (by rwa [Env.outFrames_consAnonList])
                  rw [Env.hctx_frozen] at h
                  exact h.trans hmono_e
                have ha_e : Env.OuterAnchFrzP_m155I Γ_l.frozen 1 Ω_e := fun x v hm => by
                  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hf_e] at hm
                  have h := hentrySource.core.outerAnch x v
                    (by rwa [Env.outFrames_consAnonList])
                  rw [Env.hctx_frozen] at h
                  exact h.mono hmono_e
                have hret := Env.OuterAnchFrzP_m155I.toReturn_m167B (Γ := Γ_l)
                  (hkc_b.anch 1 Γ_l.frozen hFΓ hb_e ha_e).right
                  (by rw [popFrame_outFrames, hframes_r, Env.outFrames_eq_of_afterCurFrame haf_b]; rfl)
                  (fun p hp => return_anchors_mem (Place.read_at_output hplace_out) hwiden_out
                    hwrite_out hΩ_r p (by rw [hanc_b]; exact hp))
                unfold Env.ReturnAnchCarryP_m167B
                intro x v' hm
                have h := hret x v' hm
                simpa only [Env.frz, hΓ_out_frz] using h
              have hkV_b : Env.CallerKillStepsV D Δ (fun α₀ a =>
                  α₀ ∉ (Env.consAnonList [v_out] Ω_r.popFrame).hidden ∧ a ∈ Γ_l_b.frozen ∧
                    α₀ ∈ Γ_l_b.frozen ∧ (a ∉ Γ_out.frozen ∨ α₀ ∉ Γ_out.frozen))
                  (Env.hctx Γ_out Ω_b) Ω_b.outFrames := by
                have hF_b : Γ_l_b.frozen ⊆ Γ_l.live := by rw [hΓ_l_b_frz]
                have hstep : ∀ Z F : Finset Lifetime, Z ⊆ Γ_l_b.frozen → F ⊆ Γ_l_b.frozen →
                    (∀ α₀ a, α₀ ∈ Z → a ∈ F → α₀ ∉ Γ_l.frozen ∨ a ∉ Γ_l.frozen) →
                    Env.CallerKillStepsV D Δ (fun α₀ a => α₀ ∈ Z ∧ a ∈ F)
                      (Env.hctx Γ_out Ω_b) Ω_b.outFrames := by
                  intro Z F hZ hF hZF
                  have h_e : Env.CallerKillStepsV D Δ
                      (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ_b 1 ∨ a ∉ Φ_b 1))
                      (Env.hctx Γ_l.freeze.thaw Ω_e) (Env.outFrames^[1] Ω_e) := by
                    rw [Function.iterate_one, hf_e]
                    have h2 := hentrySource.frozenKillSteps2.real.1.2
                    have hsrc : Env.CallerKillStepsV D Δ
                        (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ_b 1 ∨ a ∉ Φ_b 1))
                        (Env.hctx Γ_l (Env.consAnonList
                          ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)))
                        (Env.consAnonList
                          ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)) := by
                      intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
                      exact h2 π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, hout, fun hm =>
                        hentrySource.hiddenWf.not_live α₀ (List.mem_toFinset.mp hm)
                          (hF_b (hZ hP.1)),
                        ⟨fun hm => hentrySource.hiddenWf.not_live a (List.mem_toFinset.mp hm)
                          (hF_b (hF hP.2.1)), (hZF α₀ a hP.1 hP.2.1).symm⟩⟩
                    have hshifted := ((Env.CallerKillStepsV.shift_iff
                      (k := ((List.range f_d.inputs.length).map values).reverse.length)
                      (c := (Ωls ops.length).curFrame.bindings.length) (fun i _ => by
                        rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
                        simp only [List.length_map, Nat.add_sub_cancel_left]) rfl
                      (Env.consAnonList_curFrame_length _ _)).mp hsrc).mono (fun _ _ h => h)
                      (hle_e.trans hle_entry)
                    exact fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout =>
                      hshifted π_b ℓ α₀ a τ_p_0 τ_p w (envRead_of_withUp hr) hnv hout
                  have h_b := hkc_b.stepsV.1 1 Z F (hZ.trans hF_b) (hF.trans hF_b) h_e
                  rw [Function.iterate_one] at h_b
                  have h_b' := h_b.congr_outFrames (Ω' := Ω_b.outFrames)
                    (Env.outFrames_eq_of_afterCurFrame haf_b)
                  rw [hK_b] at h_b'
                  exact h_b'.mono (fun α₀ a hP => ⟨hP.1, hP.2, (hZF α₀ a hP.1 hP.2).imp
                    (fun h h₀ => h (hΦ_b1 h₀)) (fun h h₀ => h (hΦ_b1 h₀))⟩) hle_ret
                refine ((hstep (Γ_l_b.frozen \ Γ_l.frozen) Γ_l_b.frozen Finset.sdiff_subset
                    (Finset.Subset.refl _) fun α₀ a h _ => .inl (Finset.mem_sdiff.mp h).2).or
                  (hstep Γ_l_b.frozen (Γ_l_b.frozen \ Γ_l.frozen) (Finset.Subset.refl _)
                    Finset.sdiff_subset fun α₀ a _ h => .inr (Finset.mem_sdiff.mp h).2)).mono
                  (fun α₀ a hP => ?_) (BC.Ctx.Le.refl _)
                rw [hΓ_out_frz] at hP
                rcases hP.2.2.2 with h | h
                · exact .inr ⟨hP.2.2.1, Finset.mem_sdiff.mpr ⟨hP.2.1, h⟩⟩
                · exact .inl ⟨Finset.mem_sdiff.mpr ⟨hP.2.2.1, h⟩, hP.2.1⟩
              have hkT_b : Env.CallerKillStepsV D Δ (fun _ a => a ∈ Γ_l_b.frozen \ Γ_out.frozen)
                  (Env.hctx Γ_out Ω_b) Ω_b.outFrames := by
                have hF_b : Γ_l_b.frozen ⊆ Γ_l.live := by rw [hΓ_l_b_frz]
                have hFs : Γ_l_b.frozen \ Γ_out.frozen ⊆ (fun _ => Γ_l.live) 1 \ Φ_b 1 := fun a ha =>
                  Finset.mem_sdiff.mpr ⟨hF_b (Finset.mem_sdiff.mp ha).1,
                    fun h₀ => (Finset.mem_sdiff.mp ha).2 (hΓ_out_frz.symm ▸ hΦ_b1 h₀)⟩
                have h_e : Env.CallerKillStepsV D Δ (fun _ a => a ∈ Γ_l_b.frozen \ Γ_out.frozen)
                    (Env.hctx Γ_l.freeze.thaw Ω_e) (Env.outFrames^[1] Ω_e) := by
                  rw [Function.iterate_one, hf_e]
                  have h2 := hentrySource.frozenKillSteps2.real.1.2
                  have hW := hentrySource.fksViewKillProt
                  have hsrc : Env.CallerKillStepsV D Δ (fun _ a => a ∈ Γ_l_b.frozen \ Γ_out.frozen)
                      (Env.hctx Γ_l (Env.consAnonList
                        ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)))
                      (Env.consAnonList
                        ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)) := by
                    intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP
                    obtain ⟨haF, haΓ⟩ := Finset.mem_sdiff.mp hP
                    rw [hΓ_out_frz] at haΓ
                    have hah : a ∉ (Env.consAnonList
                        ((List.range f_d.inputs.length).map values).reverse
                        (Ωls ops.length)).hidden := fun hh =>
                      hentrySource.hiddenWf.not_live a hh (hF_b haF)
                    by_cases hh : α₀ ∈ (Env.consAnonList
                        ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).hidden
                    · exact hW π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout (List.mem_toFinset.mpr hh)
                        (fun hm => hah (List.mem_toFinset.mp hm)) haΓ
                    · exact h2 π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, hout,
                        fun hm => hh (List.mem_toFinset.mp hm),
                        ⟨fun hm => hah (List.mem_toFinset.mp hm), .inl haΓ⟩⟩
                  have hshifted := ((Env.CallerKillStepsV.shift_iff
                    (k := ((List.range f_d.inputs.length).map values).reverse.length)
                    (c := (Ωls ops.length).curFrame.bindings.length) (fun i _ => by
                      rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
                      simp only [List.length_map, Nat.add_sub_cancel_left]) rfl
                    (Env.consAnonList_curFrame_length _ _)).mp hsrc).mono (fun _ _ h => h)
                    (hle_e.trans hle_entry)
                  exact fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout =>
                    hshifted π_b ℓ α₀ a τ_p_0 τ_p w (envRead_of_withUp hr) hnv hout
                have h_b := hkc_b.stepsV.2 1 _ hFs h_e
                rw [Function.iterate_one] at h_b
                have h_b' := h_b.congr_outFrames (Ω' := Ω_b.outFrames)
                  (Env.outFrames_eq_of_afterCurFrame haf_b)
                rw [hK_b] at h_b'
                exact h_b'.mono (fun _ _ h => h) hle_ret
              have hdo_b : Env.OuterFormsF D Δ
                  (Env.hctx Γ_out (Env.consAnonList [v_out] Ω_r.popFrame))
                  Γ_out.frozen 1 (Env.consAnonList [v_out] Ω_r.popFrame) := by
                have hsrc : Env.OuterFormsF D Δ (Env.hctx Γ_l (Env.consAnonList
                    ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)))
                    Γ_l.frozen (1 + 0) (Env.consAnonList
                      ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)) :=
                  hentrySource.deadFormsOuter.outerFormsF
                have h_e : Env.OuterFormsF D Δ (Env.hctx Γ_l.freeze.thaw Ω_e)
                    Γ_l.frozen (2 + 0) Ω_e :=
                  Env.OuterFormsF.of_iterate (a := 2) (b := 1) (m := 0)
                    (by simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hf_e,
                      Env.outFrames_consAnonList]; rfl)
                    (entry_anchors_mem hentrySubtype) (entry_hidden_mem hentrySubtype)
                    (hle_e.trans hle_entry) hsrc
                have h_b := hkc_b.outer 1 Γ_l.frozen hFΓ h_e
                rw [hΓ_out_frz]
                refine Env.OuterFormsF.of_iterate (a := 1) (b := 2) (m := 0) ?_
                  (fun p hp => return_anchors_mem (Place.read_at_output hplace_out) hwiden_out
                    hwrite_out hΩ_r p (by rw [hanc_b]; exact hp)) (fun a ha => ?_) ?_ h_b
                · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
                    Env.outFrames_consAnonList, popFrame_outFrames, hframes_r,
                    Env.outFrames_eq_of_afterCurFrame haf_b]
                · have h := return_hidden_mem (Place.read_at_output hplace_out) hwiden_out
                    hwrite_out hΩ_r a ha
                  rw [← hhid_b]
                  exact h
                · rw [hK_b]
                  exact hle_ret.trans hle_pop_ret
              have hMΩ : Env.MembersUnexposed_m210C D Γ_l Ω := by
                simpa only [Env.consAnonList_nil] using hi.outerUnexposed
              have hhwΩ : Env.HiddenWf Γ_l Ω := by
                simpa only [Env.consAnonList_nil] using hi.hiddenWf
              have hndb : Ω_b₀.hidden.Nodup := by
                simpa only [Env.consAnonList_nil] using hi_b₀.hiddenWf.1
              have hrootb : ∀ a ∈ Γ_l.live, a ∉ Ω_b₀.hidden := fun a ha hh =>
                hb_live a (by simpa [hhid_b] using hh) (hΓ_out_live_sub ha)
              have hAr : ∀ p ∈ (Env.consAnonList [v_out] Ω_r.popFrame).anchors,
                  p ∈ Ω_b₀.anchors := fun p hp => by
                have h := return_anchors_sub_m262B (Place.read_at_output hplace_out) hwiden_out
                  hwrite_out hΩ_r p hp
                simpa [hanc_b] using h
              have hfin_r : (Env.consAnonList [v_out] Ω_r.popFrame).outFrames =
                  Ω_b₀.outFrames.outFrames := by
                rw [Env.outFrames_consAnonList, popFrame_outFrames, hframes_r,
                  Env.outFrames_eq_of_afterCurFrame haf_b]
              have hΦsub : ∀ (L' : Finset Lifetime) (Φ' : Nat → Finset Lifetime), L' ⊆ Γ_l.frozen →
                  (∀ k, Φ' k ⊆ L') → ∀ k, ∀ a ∈ (if k + 1 = 0 then Γ_l.live else
                    Φ' (k + 1 - 1) ∪ (Γ_l.frozen \ L')), a ∈ Γ_l.frozen := by
                intro L' Φ' hL' hΦ' k a ha
                simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at ha
                rcases Finset.mem_union.mp ha with ha | ha
                · exact hL' (hΦ' k ha)
                · exact (Finset.mem_sdiff.mp ha).1
              have hNret : ∀ (L' : Finset Lifetime) (Φ' : Nat → Finset Lifetime), L' ⊆ Γ_l.frozen →
                  (∀ k, Φ' k ⊆ L') →
                  Env.TrackedUnexposedR_m210C D (fun _ => L') Φ' Ω →
                  Env.TrackedUnexposedR_m210C D (fun _ => Γ_l.live)
                    (fun k => if k = 0 then Γ_l.live else Φ' (k - 1) ∪ (Γ_l.frozen \ L')) Ω_b₀ := by
                intro L' Φ' hL' hΦ' h
                refine hN_b Γ_l.live subset_rfl _ (fun k => ?_)
                  (Env.TrackedUnexposedR_m210C.callEntry_m262B
                    (Ω_args := (Ωls ops.length).withUp ∅) h hMΩ hhwΩ hargFrame hf_e hAe)
                cases k with
                | zero => simp only [if_true]; exact subset_rfl
                | succ k =>
                    intro a ha
                    exact Γ_l.frozenLive (hΦsub L' Φ' hL' hΦ' k a ha)
              /- TRAP #3B: `outer_unexposed` at `Γ_out` — split on `a ∈ Γ_l.live ∪ E.reach Γ_l.live`
                 (handled by `hou_l` from `hNret`) vs `a ∉ Γ_l.live ∪ E.reach Γ_l.live` (handled
                 by `hi_b₀.outerUnexposed`, since `Γ_l_b.frozen = Γ_l.live`). -/
              have hou_l : Env.MembersUnexposed_m210C D Γ_l
                  (Env.consAnonList [v_out] Ω_r.popFrame) :=
                (Env.TrackedUnexposedR_m210C.callReturn_m262B (L := fun _ => Γ_l.live)
                  (Φ := fun _ => Γ_l.frozen)
                  (hNret Γ_l.frozen (fun _ => Γ_l.frozen) subset_rfl (fun _ => subset_rfl)
                    (Env.TrackedUnexposed.of_untracked fun _ _ ha => ha))
                  hfin_r hAr hndb hrootb
                  (fun k a ha => hrootb a (Γ_l.frozenLive (hΦsub Γ_l.frozen (fun _ => Γ_l.frozen)
                    subset_rfl (fun _ => subset_rfl) k a ha)))
                  (fun _ => subset_rfl)
                  (fun k a _ ha => hΦsub Γ_l.frozen (fun _ => Γ_l.frozen) subset_rfl
                    (fun _ => subset_rfl) k a ha)).members rfl rfl
              have hEanc_iff : ∀ p, p ∈ (Env.consAnonList [v_out] Ω_r.popFrame).anchors ↔
                  p ∈ Ω_b₀.anchors := fun p =>
                ⟨hAr p, fun hp => return_anchors_mem (Place.read_at_output hplace_out) hwiden_out
                  hwrite_out hΩ_r p (by rw [hanc_b]; exact hp)⟩
              have hou_r : Env.MembersUnexposed_m210C D Γ_out
                  (Env.consAnonList [v_out] Ω_r.popFrame) := by
                intro k π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr htr
                cases k with
                | succ k =>
                    rcases htr with ⟨hm, -⟩ | ⟨_, -, hm, -⟩
                    · simp [Env.famAt0_m210C] at hm
                    · simp [Env.famAt0_m210C] at hm
                | zero =>
                    simp only [Function.iterate_zero, id, Env.famAt0_m210C, if_true] at hout hb htr
                    have hcase_a : ∀ a ∈ Env.memLfts_m210C Γ_out (Env.consAnonList [v_out] Ω_r.popFrame),
                        a ∈ Env.memLfts_m210C Γ_l (Env.consAnonList [v_out] Ω_r.popFrame) ∨
                        a ∈ Env.memLfts_m210C Γ_l_b Ω_b₀ := by
                      intro a ha
                      obtain ⟨ha_live, ha_nf⟩ := Finset.mem_sdiff.mp ha
                      simp only [Env.frz, hΓ_out_frz] at ha_nf
                      by_cases hbase : a ∈ Γ_l.live ∪ Env.prot Γ_l (Env.consAnonList [v_out] Ω_r.popFrame)
                      · exact .inl (Finset.mem_sdiff.mpr ⟨hbase, ha_nf⟩)
                      · refine .inr (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
                        · rcases Finset.mem_union.mp ha_live with hl | hr'
                          · exact Finset.mem_union_left _ hl
                          · exact Finset.mem_union_right _
                              (Env.reach_mono_of_anchors subset_rfl (fun p hp => (hEanc_iff p).mp hp) hr')
                        · intro hm
                          apply hbase
                          simp only [Env.frz, hΓ_l_b_frz] at hm
                          rcases Finset.mem_union.mp hm with hl | hr'
                          · exact Finset.mem_union_left _ hl
                          · exact Finset.mem_union_right _
                              (Env.reach_mono_of_anchors subset_rfl (fun p hp => (hEanc_iff p).mpr hp) hr')
                    have hmem_b₀ : (BC.Binder.named x, root) ∈ Ω_b₀.outFrames.bindings := by
                      rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
                      have hm1 : (BC.Binder.named x, root) ∈
                          (Env.consAnonList [v_out] Ω_r.popFrame).outFrames.bindings := by
                        rw [Env.outFrames_bindings]
                        exact List.mem_of_getElem? hb
                      rw [hfin_r] at hm1
                      exact Env.mem_bindings_of_mem_outFrames hm1
                    obtain ⟨i₀, hi₀_out, hget₀⟩ := Env.exists_pos_of_mem_outFrames hmem_b₀
                    have houter_b₀ : Env.MembersUnexposed_m210C D Γ_l_b Ω_b₀ := by
                      simpa only [Env.consAnonList_nil] using hi_b₀.outerUnexposed
                    rcases htr with ⟨hmem, -⟩ | ⟨a, rfl, hmem, -⟩
                    · rcases hcase_a α₀ hmem with h1 | h2
                      · exact hou_l 0 π x root ℓ α₀ α τ_p_0 τ_p w hout hb hr
                          (.inl ⟨h1, Finset.notMem_empty _⟩)
                      · exact houter_b₀ 0 ⟨i₀, π.projs⟩ x root ℓ α₀ α τ_p_0 τ_p w hi₀_out hget₀ hr
                          (.inl ⟨h2, Finset.notMem_empty _⟩)
                    · rcases hcase_a a hmem with h1 | h2
                      · exact hou_l 0 π x root ℓ α₀ (some a) τ_p_0 τ_p w hout hb hr
                          (.inr ⟨a, rfl, h1, Finset.notMem_empty _⟩)
                      · exact houter_b₀ 0 ⟨i₀, π.projs⟩ x root ℓ α₀ (some a) τ_p_0 τ_p w
                          hi₀_out hget₀ hr (.inr ⟨a, rfl, h2, Finset.notMem_empty _⟩)
              have hRS : Env.RFormsS_m297A D Δ
                  ((Env.consAnonList [v_out] Ω_r.popFrame).reach (Γ_l_b.frozen \ Γ_out.frozen))
                  (Env.consAnonList [v_out] Ω_r.popFrame).hidden.toFinset
                  (Env.hctx Γ_out (Env.consAnonList [v_out] Ω_r.popFrame))
                  (Env.consAnonList [v_out] Ω_r.popFrame) := by
                have hFl : Γ_l_b.frozen \ Γ_out.frozen ⊆ Γ_l.live := fun a ha =>
                  hΓ_l_b_frz ▸ (Finset.mem_sdiff.mp ha).1
                have hwfΩ : Env.WellFormed D Δ Γ_l Ω false := by
                  simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive.toWellFormed
                have h₀ : Env.RFormsS_m297A D Δ (Ω.reach (Γ_l_b.frozen \ Γ_out.frozen))
                    Ω.hidden.toFinset (Env.hctx Γ_l Ω) Ω := by
                  simpa only [Env.consAnonList_nil] using
                    hi.rForms_m297A hFl fun z hz => hΓ_out_frz ▸ (Finset.mem_sdiff.mp hz).2
                have hEhid : ∀ a ∈ (Env.consAnonList [v_out] Ω_r.popFrame).hidden,
                    a ∈ Ω_b.hidden :=
                  return_hidden_mem (Place.read_at_output hplace_out) hwiden_out hwrite_out hΩ_r
                refine Env.RCarry_m297A.returnForms_m342 (Ω_args := (Ωls ops.length).withUp ∅)
                  (held := ((List.range f_d.inputs.length).map values).reverse)
                  hargFrame
                  (fun a ha => EvalOp.chain_hidden_mem hlstart hchain ops.length le_rfl a
                    (by rw [hidden_consAnonList_withUp] at ha; simpa only [hleninputs] using ha))
                  hf_e
                  (fun a ha => by
                    rw [hidden_consAnonList_withUp]
                    exact entry_hidden_mem hentrySubtype a ha)
                  hentryLe he_live he_live' hAe
                  (hR_b Γ_l.live subset_rfl) (fun k => ?_)
                  (Env.TrackedUnexposedR_m210C.callEntry_m262B
                    (Ω_args := (Ωls ops.length).withUp ∅) (L := Γ_l.frozen)
                    (Φ := fun _ => Γ_l.frozen) (Env.TrackedUnexposed.of_untracked fun _ _ ha => ha)
                    hMΩ hhwΩ hargFrame hf_e hAe) (fun a ha => ?_)
                  hreturnLe haf_b hhid_b hframes_r (Env.outFrames_consAnonList _ _) hEhid
                  (fun x hx => hb_live x (hEhid x hx))
                  (fun x hx => hb_live x (hEhid x hx))
                  hEanc_iff h₀ (fun hr => hwfΩ.viewLe_m107B hr)
                  (fun hr => hi_pop.core.wellFormedAndLive.toWellFormed.viewLe_m107B hr)
                  hup_entry_thaw hfin_up_ret hE_up_ret
                · cases k with
                  | zero => simp only [if_true]; exact subset_rfl
                  | succ k =>
                      intro a ha
                      exact Γ_l.frozenLive (hΦsub Γ_l.frozen (fun _ => Γ_l.frozen) subset_rfl
                        (fun _ => subset_rfl) k a ha)
                · obtain ⟨haL, haF⟩ := Finset.mem_sdiff.mp ha
                  rw [hΓ_out_frz] at haF
                  refine Finset.mem_sdiff.mpr ⟨hFl ha, fun h => haF ?_⟩
                  simp only [one_ne_zero, if_false, Finset.sdiff_self, Finset.union_empty] at h
                  exact h
              have hcallSyn : ∀ F : Finset Lifetime, F ⊆ Γ_l.frozen → ∀ j : Nat,
                  (Env.MbSynK_m372B F (j + 1) Ω →
                    Env.MbSynK_m372B F (j + 1) (Env.consAnonList [v_out] Ω_r.popFrame)) ∧
                  (Env.NfSynK_m372B F (j + 1) Ω →
                    Env.NfSynK_m372B F (j + 1) (Env.consAnonList [v_out] Ω_r.popFrame)) := by
                intro F hF j
                have hFl : F ⊆ Γ_l.live := fun a ha => Γ_l.frozenLive (hF ha)
                have hoA : (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse
                    (Ωls ops.length)).outFrames = Ω.outFrames := by
                  rw [Env.outFrames_consAnonList, hargFrame]
                have hAA : ∀ p ∈ Ω.anchors, p ∈ (Env.consAnonList
                    ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).anchors :=
                  Env.anchors_mem_of_folds fun f hf => by
                    simpa only [hleninputs] using
                      EvalOp.chain_folds_mem hlstart hchain ops.length le_rfl f hf
                have hoE : Env.outFrames^[2] Ω_e = Env.outFrames^[1] (Env.consAnonList
                    ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)) := by
                  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hf_e,
                    Env.outFrames_consAnonList]
                  rfl
                have hoR : Env.outFrames^[1] (Env.consAnonList [v_out] Ω_r.popFrame) =
                    Env.outFrames^[2] Ω_b₀ := by
                  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
                  exact hfin_r
                have hAR : ∀ p ∈ Ω_b₀.anchors, p ∈ (Env.consAnonList [v_out] Ω_r.popFrame).anchors :=
                  fun p hp => return_anchors_mem (Place.read_at_output hplace_out) hwiden_out
                    hwrite_out hΩ_r p (by rw [hanc_b]; exact hp)
                exact ⟨fun hK => Env.MbSynK_m372B.shift_m372B (a := 2) (b := 1)
                    (hSy_b.1 F hFl (j + 1) (Env.MbSynK_m372B.shift_m372B (a := 1) (b := 2)
                      (hK.of_outFramesAnc_m372B hoA hAA) hoE (entry_anchors_mem hentrySubtype)))
                    hoR hAR,
                  fun hK => Env.NfSynK_m372B.shift_m372B (a := 2) (b := 1)
                    (hSy_b.2 F hFl (j + 1) (Env.NfSynK_m372B.shift_m372B (a := 1) (b := 2)
                      (hK.of_outFramesAnc_m372B hoA hAA) hoE (entry_anchors_mem hentrySubtype)))
                    hoR hAR⟩
              have hnfR : Env.OuterNFSyn_m349I Γ_out (Env.consAnonList [v_out] Ω_r.popFrame) := by
                have h := Env.NfSynK_m372B.toNF1_m372B ((hcallSyn Γ_l.frozen subset_rfl 0).2
                  (Env.OuterNFSyn_m349I.toK1_m372B
                    (by simpa only [Env.consAnonList_nil] using hi.outerNFSyn)))
                intro i x root P a hi_o hb hs
                simp only [Env.frz, hΓ_out_frz] at hs
                exact h i x root P a hi_o hb hs
              have hgap_r : Env.RestoreLandedGap_m21w3 D Γ_out.live Γ_out.frozen
                  (Env.consAnonList [v_out] Ω_r.popFrame) :=
                hnfR.restoreLandedGap_m427I Γ_out.live
              have hmbR : Env.OuterMbSyn_m353I Γ_out (Env.consAnonList [v_out] Ω_r.popFrame) := by
                have h := Env.MbSynK_m372B.toMb1_m372B ((hcallSyn Γ_l.frozen subset_rfl 0).1
                  (Env.OuterMbSyn_m353I.toK1_m372B
                    (by simpa only [Env.consAnonList_nil] using hi.outerMbSyn)))
                intro i x root P ℓ α₀ α τ_p_0 τ_p w hi_o hb hr
                simp only [Env.frz, hΓ_out_frz]
                exact h i x root P ℓ α₀ α τ_p_0 τ_p w hi_o hb hr
              have houter_out : Env.OuterFrozen Γ_out (Env.consAnonList
                  ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)) := by
                intro x v hm
                have h := hargInv.core.outerFrozen x v (by simpa only [hleninputs] using hm)
                simp only [Env.hctx_frozen, hΓ_out_frz, Env.frz] at h ⊢
                simpa only [hleninputs] using h
              obtain ⟨hi_return, hreturn_image, hreturn_frame, hv_return⟩ :=
                restore_call_return_framed hΓ_l_b_le_out hcon_out (hΓ_out_frz.symm ▸ hf)
                  hty_out hv_r hframe_r (by rw [hframes_r]; exact hexact_b) houter_out
                  hentrySource.hiddenWf hfrzCarry hanchCarry
                  (by rw [hframes_r]; exact hk_b) (by rw [hframes_r]; exact hr_b)
                  hle_pop_ret (by rw [hframes_r]; exact hkV_b) (by rw [hframes_r]; exact hkT_b)
                  hRS hdo_b hi_r hd_r hgap_r hou_r hnfR hmbR
              have hcaller_image : Ω_r.popFrame.toBCWithSymbolicIds ν = Ωs m := by
                rw [Env.toBCWithSymbolicIds, hreturn_image]
                simpa only [Env.toBCWithSymbolicIds, hmops] using hresidual
              have hacc_return_bc : BC.Env.PlaceProj Γ_bc (Ω_r.popFrame.toBCWithSymbolicIds ν)
                  p .mut τ_dest π_dest := by
                rw [hcaller_image]
                exact hacc
              have hvalid_caller_bc : BC.Env.ValidLifetimes Γ_bc (Ω_r.popFrame.toBCWithSymbolicIds ν) := by
                rw [hcaller_image, hmops]
                exact hvalidΩs ops.length le_rfl
              have hacc_return_pair := hcons_out.placeProj_env_forward hacc_return_bc
                (fun z hz hm => by
                  obtain ⟨q, hq, hzq⟩ := BC.Env.mem_lifetimes_iff.mp hm
                  exact (Finset.mem_sdiff.mp hz).2
                    (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_caller_bc q.1 q.2 hq) z hzq))
                (fun _ hc => by cases hc)
              have hacc_return : BC.Env.PlaceProj Γ_out (Ω_r.popFrame.toBCWithSymbolicIds ν)
                  p .mut τ_dest π_dest := hacc_return_pair.1
              have hdrop_out : BC.Forgettable D Δ.toBC Γ_out ∅ false τ_dest := by
                have hwd := envAccess_wellFormed (held_namespace_wellFormedV hi_return ν) hacc_return
                exact hcons_out.forgettable_forward hD hwd.toL hwd.1 hdrop
                  (fun z hz hm => by
                    obtain ⟨q, hq, hzq⟩ := BC.Env.mem_lifetimes_iff.mp (hacc_return_pair.2 hm)
                    exact (Finset.mem_sdiff.mp hz).2
                      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_caller_bc q.1 q.2 hq) z hzq))
                  (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
              have hwrite_return : BC.Env.Write (Ω_r.popFrame.toBCWithSymbolicIds ν)
                  π_dest τ_out Ω' := by
                rw [hcaller_image]
                exact hwrite
              have hval_out_bc : v_out.toBC.ValidLifetimes Γ_bc := by
                rw [htype_out]
                exact (hrawLayout.allValidLifetimes Γ_bc).mp
                  (signature_subst_allValid hwf hσlft hσty hαs hlargsRaw
                    (fun τ hτ => (hwargsRaw τ hτ).closed)
                    (List.mem_append_right _ (List.mem_singleton_self _)))
              have hval_out : ∀ a ∈ v_out.toBC.lifetimes, a ∈ Γ_out.lifetimes := fun a ha =>
                Finset.mem_union_left _ (hcons_out.live_sub (BC.Ty.lifetimes_allLive hval_out_bc a ha))
              have hvv_out : v_out.VariantsValid Γ_out := by
                intro P T n τs vs V hvis hrd
                rw [BC.Ty.allValidLifetimes_iff_lifetimes]
                intro a ha
                have ha' := Read.toBC_lifetimes_subset hrd hvis
                  (Value.lifetimes_variants_set_none_subset_toBC ha)
                exact hcons_out.live_sub (BC.Ty.lifetimes_allLive hval_out_bc a ha')
              have hmoved : v_out.toBC.Moveable D Δ.toBC := by
                rw [htype_out]
                exact hmove_desired
              have hup_v_out : ∀ c ∈ Ω_r.popFrame.upConstraints, ∀ β,
                  BC.LftLe Γ_out (some c.longer) (some β) → β ∉ v_out.toBC.lifetimes := by
                intro c hc β hle hβ
                have hc₀ : c ∈ Ω_b₀.upConstraints := by
                  simpa only [Env.upConstraints_consAnonList] using hup_pop ▸ hc
                exact hiso_out_b₀.target_isolated c hc₀ β
                  (BC.Ty.lifetimes_allLive hval_out_bc β hβ) hle
              obtain ⟨v_dest, π_runtime, Ω_dest, hplace_dest, hforget_dest,
                hcompat_dest, hwrite_dest, hvis_dest, hi_final, himage_final, hframes_final,
                hv_final⟩ :=
                store_held_result_namespace hinj hi_return
                  (fun v hv a ha hm => Env.prot_mono (Γ' := Γ_out) _ (fun x hx => hx)
                    (hheld_r.of_values_eq hpop_values v hv a ha hm))
                  (hheld2_r.of_values_eq hpop_values (fun x hx => hx))
                  hv_return hval_out hreturned hmoved
                  hacc_return hdrop_out hcompat hwrite_return hup_v_out
              have hover_dest := hi_return.overwritable_held_place_hctx hplace_dest hforget_dest
              have hmember : BC.Outcome.state .unit Γ_bc
                  ((Ω_dest.pushAnon v_dest).toBCWithSymbolicIds ν) ∈ Out := by
                rw [himage_final, hOut]
                exact Set.mem_singleton _
              have hval_final_bc : BC.Env.ValidLifetimes Γ_bc
                  ((Ω_dest.pushAnon v_dest).toBCWithSymbolicIds ν) := by
                rw [himage_final]
                exact BC.Env.Write.allValid hwrite_return hvalid_caller_bc
                  (by rw [← hreturned, Value.toBCWithSymbolicIds]; exact
                    (allValidLifetimes_substSymbolicIds ν Γ_bc _).mpr hval_out_bc)
              have hup_final : (Ω_dest.pushAnon v_dest).upConstraints = Ω_b₀.upConstraints := by
                cases hwrite_dest with
                | base _ _ hΩd =>
                    subst hΩd
                    simpa only [Env.pushAnon, Env.upConstraints_consAnon, Env.upConstraints_update,
                      Env.upConstraints_consAnonList] using hup_pop
              have hhid_final_iff : ∀ a, a ∈ (Ω_dest.pushAnon v_dest).hidden ↔ a ∈ Ω_b₀.hidden := by
                intro a
                have h1 : a ∈ (Ω_dest.pushAnon v_dest).hidden ↔
                    a ∈ (Env.consAnonList [v_out] Ω_r.popFrame).hidden := by
                  rw [Env.hidden_eq_folds, Env.hidden_eq_folds]
                  exact ((EnvWrite.store_folds_perm (Place.read_at_output hplace_dest)
                    hwrite_dest).flatMap_right (·.1)).mem_iff
                exact h1.trans ((hhid_ret_iff a).trans (by rw [hhid_b]))
              have hanc_final_iff : ∀ q, q ∈ (Ω_dest.pushAnon v_dest).anchors ↔ q ∈ Ω_b₀.anchors := by
                intro q
                have h1 : q ∈ (Ω_dest.pushAnon v_dest).anchors ↔
                    q ∈ (Env.consAnonList [v_out] Ω_r.popFrame).anchors :=
                  ((EnvWrite.store_folds_perm (Place.read_at_output hplace_dest)
                    hwrite_dest).flatMap_right foldAnchors).mem_iff
                exact h1.trans (hEanc_iff q)
              have hiso_final : Env.UpIsolated Γ_bc Γ_out (Ω_dest.pushAnon v_dest) :=
                hiso_out_b₀.of_anchors_hidden hup_final (fun a ha => (hhid_final_iff a).mp ha)
                  (fun q hq => (hanc_final_iff q).mp hq)
              have hst : EvalStmt D Δ Γ_l Ω _ (.call p f αs τs ops)
                  (.state .unit Γ_out (Ω_dest.pushAnon v_dest)) :=
                .callBodyReturn (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs rfl hσlft hσty hlstart
                  hchain hinputTypesCaller hfresh rfl hentrySubtype hentryFrame hbodyExec
                  (fun a ha => Γ_l_b.frozenLive (hkeeps.1 a (Finset.mem_union_left _ ha)))
                  hkeeps.1 (fun a b ha hb => hkeeps.2 a b (Finset.mem_union_left _ ha)
                    (Finset.mem_union_left _ hb)) rfl hplace_out
                  (hwiden_out.mono_live (Env.hctx_le_hctx _ _) fun x hx => by
                    rwa [Env.hctx_live, ← Env.hctx_live])
                  hwrite_out hover_frame
                  hmove_out_rt
                  (fun bv hbv => Forgettable.mono (Γ' := Env.hctx Γ_l_b (Env.consAnon v_out Ω_r))
                    (Env.hctx_le_hctx _ _) (hd_r bv hbv) fun η _ hη => by
                      rwa [Env.hctx_live, ← Env.hctx_live]) rfl
                  hplace_dest hcompat_dest
                  (Forgettable.mono (Γ' := Env.hctx Γ_out (Env.consAnon v_out Ω_r.popFrame))
                    (Env.hctx_le_hctx _ _) hforget_dest fun η _ hη => by
                      rwa [Env.hctx_live, ← Env.hctx_live])
                  hover_dest hwrite_dest rfl rfl
                  (Env.VariantsValid.of_hidden hi_e.core.wellFormedAndLive.allLive
                    hi_e.hiddenWf.2.2.1) hvv_out
              have hfin_anc : ∀ q ∈ Ω_b.anchors, q ∈ (Ω_dest.pushAnon v_dest).anchors :=
                fun q hq => Env.anchors_mem_of_folds
                  (fun f hf => (EnvWrite.store_folds_perm (Place.read_at_output hplace_dest)
                    hwrite_dest).mem_iff.mpr hf) q
                  (return_anchors_mem (Place.read_at_output hplace_out) hwiden_out hwrite_out
                    hΩ_r q hq)
              have hfin_hid : ∀ a ∈ (Ω_dest.pushAnon v_dest).hidden, a ∈ Ω_b.hidden :=
                fun a ha => return_hidden_mem (Place.read_at_output hplace_out) hwiden_out
                  hwrite_out hΩ_r a (EnvWrite.store_hidden_mem (Place.read_at_output hplace_dest)
                    hwrite_dest a ha)
              have hfin_up_thaw : ∀ c ∈ Ω_b₀.upConstraints, c.shorter ∈ Ω_b₀.hidden →
                  c.longer ∈ Γ_l_b.thaw.live → c.longer ∉ Ω_b₀.hidden →
                  BC.LftLe (Env.hctx Γ_out.thaw (Ω_dest.pushAnon v_dest))
                    (some c.shorter) (some c.longer) :=
                Env.hctx_up_of_sub (by rw [hup_final])
                  (fun x hx => .inl ((hhid_final_iff x).mpr hx))
                  (fun _ _ hcl hcnh => ⟨hcl, fun hx => hcnh ((hhid_final_iff _).mp hx)⟩)
              have hfin_up_out : ∀ c ∈ Ω_b.upConstraints, c.shorter ∈ Ω_b.hidden →
                  c.longer ∈ Γ_out.live → c.longer ∉ Ω_b.hidden →
                  BC.LftLe (Env.hctx Γ_out (Ω_dest.pushAnon v_dest))
                    (some c.shorter) (some c.longer) :=
                Env.hctx_up_of_sub (by rw [hup_final, hup_b])
                  (fun x hx => .inl ((hhid_final_iff x).mpr (hhid_b ▸ hx)))
                  (fun _ _ hcl hcnh => ⟨hcl, fun hx => hcnh (hhid_b ▸ (hhid_final_iff _).mp hx)⟩)
              have hle_b_fin : BC.Ctx.Le (Env.hctx Γ_l_b.thaw Ω_b)
                  (Env.hctx Γ_out (Ω_dest.pushAnon v_dest)) :=
                hle_ret.trans (Env.hctx_le_of_anchors hfin_hid hfin_anc hfin_up_out)
              refine ⟨.state .unit Γ_out (Ω_dest.pushAnon v_dest), hst,
                ⟨hi_final, hcons_out, hΓ_out_frz, hfep_out_frz, hiso_final,
                  ν, hval_final_bc, hinj, fun _ _ => rfl, hmember⟩,
                ⟨?_, hv_final, ?_⟩, ?_⟩
              · rw [hframes_final]
                simpa only [hargFrame] using hreturn_frame.mono hFΓ
              · have hshiftΦ : ∀ k, ∀ a ∈ Γ_l.frozen, a ∈ Φ_b (k + 1) ↔ a ∈ Φ k := fun k a ha => by
                  rw [hΦ_bs, Finset.mem_union, Finset.mem_inter]
                  exact ⟨fun h => h.elim And.left fun h₀ => hΦ k h₀, fun h => .inl ⟨h, ha⟩⟩
                have hfin : (Ω_dest.pushAnon v_dest).outFrames = Ω_b₀.outFrames.outFrames := by
                  rw [hframes_final, popFrame_outFrames, hframes_r,
                    Env.outFrames_eq_of_afterCurFrame haf_b]
                have hfinOut : (Ω_dest.pushAnon v_dest).outFrames =
                    (Env.consAnonList [v_out] Ω_r.popFrame).outFrames := by
                  rw [hframes_final, Env.outFrames_consAnonList]
                have hfinA : ∀ q ∈ (Env.consAnonList [v_out] Ω_r.popFrame).anchors,
                    q ∈ (Ω_dest.pushAnon v_dest).anchors := fun q hq =>
                  Env.anchors_mem_of_folds (fun f hf => (EnvWrite.store_folds_perm
                    (Place.read_at_output hplace_dest) hwrite_dest).mem_iff.mpr hf) q hq
                have hSyCall : Env.SynCarry_m372B Γ_l.frozen Ω (Ω_dest.pushAnon v_dest) :=
                  ⟨fun F hF k hK => ((hcallSyn F hF k).1 hK).of_outFramesAnc_m372B
                      hfinOut hfinA,
                    fun F hF k hK => ((hcallSyn F hF k).2 hK).of_outFramesAnc_m372B
                      hfinOut hfinA⟩
                refine ⟨fun _ _ => ⟨?_, Env.TrackedUnexposed.callBodyReturn hP3_b hfin
                  (fun _ _ ha => Γ_l.frozenLive ha) hshiftΦ⟩, fun L' hL' Φ' hΦ' h => ?_,
                  fun L' hL' => ?_, hSyCall⟩
                swap
                · refine Env.TrackedUnexposedR_m210C.callReturn_m262B (hNret L' Φ' hL' hΦ' h)
                    hfin (fun p hp => hAr p (Env.anchors_mem_of_folds (fun f hf =>
                      (EnvWrite.store_folds_perm (Place.read_at_output hplace_dest)
                        hwrite_dest).mem_iff.mp hf) p hp)) hndb hrootb
                    (fun k a ha => hrootb a (Γ_l.frozenLive (hΦsub L' Φ' hL' hΦ' k a ha)))
                    (fun _ => hL'.trans Γ_l.frozenLive) fun k a haL ha => ?_
                  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at ha
                  rcases Finset.mem_union.mp ha with ha | ha
                  · exact ha
                  · exact absurd haL (Finset.mem_sdiff.mp ha).2
                exact Env.KillCarry.callBodyReturn (Ω_args := (Ωls ops.length).withUp ∅)
                  (held := ((List.range f_d.inputs.length).map values).reverse)
                  hargFrame
                  (fun a ha => EvalOp.chain_hidden_mem hlstart hchain ops.length le_rfl a
                    (by rw [hidden_consAnonList_withUp] at ha; simpa only [hleninputs] using ha))
                  hf_e
                  (fun a ha => by
                    rw [hidden_consAnonList_withUp]
                    exact entry_hidden_mem hentrySubtype a ha)
                  hentryLe he_live he_live' hkc_b
                  (fun _ _ ha => Γ_l.frozenLive ha) hshiftΦ
                  hreturnLe
                  haf_b hhid_b hframes_r hframes_final hfin_hid
                  (fun x hx => hb_live x (hfin_hid x hx))
                  (fun x hx => hb_live x (hfin_hid x hx))
                  (fun q hq => by
                    exact entry_anchors_mem hentrySubtype q (Env.anchors_mem_of_folds
                      (fun f hf => by
                        simpa only [hleninputs] using
                          EvalOp.chain_folds_mem hlstart hchain ops.length le_rfl f hf) q hq))
                  (fun q hq => hfin_anc q (by rw [hanc_b]; exact hq))
                  hup_entry_thaw hfin_up_thaw
                refine Env.RCarry_m297A.callBodyReturn_m297A (Ω_args := (Ωls ops.length).withUp ∅)
                  (held := ((List.range f_d.inputs.length).map values).reverse)
                  hargFrame
                  (fun a ha => EvalOp.chain_hidden_mem hlstart hchain ops.length le_rfl a
                    (by rw [hidden_consAnonList_withUp] at ha; simpa only [hleninputs] using ha))
                  hf_e
                  (fun a ha => by
                    rw [hidden_consAnonList_withUp]
                    exact entry_hidden_mem hentrySubtype a ha)
                  hentryLe he_live he_live' hAe
                  (hR_b Γ_l.live subset_rfl)
                  (fun Φ' hΦ' h => ⟨_, fun k => ?_,
                    Env.TrackedUnexposedR_m210C.callEntry_m262B
                      (Ω_args := (Ωls ops.length).withUp ∅) h hMΩ hhwΩ hargFrame hf_e hAe,
                    fun k a haL ha => ⟨Γ_l.frozenLive (hL' haL), ?_⟩⟩)
                  hreturnLe haf_b hhid_b hframes_r hframes_final hfin_hid
                  (fun x hx => hb_live x (hfin_hid x hx))
                  (fun x hx => hb_live x (hfin_hid x hx))
                  hanc_final_iff hup_entry_thaw hfin_up_thaw
                · cases k with
                  | zero => simp only [if_true]; exact subset_rfl
                  | succ k =>
                      intro a ha
                      exact Γ_l.frozenLive (hΦsub L' Φ' hL' hΦ' k a ha)
                · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Finset.mem_union,
                    Finset.mem_sdiff, not_or, not_and, not_not]
                  exact ⟨ha, fun _ => haL⟩
              · have hargsCaller : CallerTransport Ω (Ωls ops.length) := by
                  rw [← hlstart]
                  exact CallerTransport.of_chain (fun k hk =>
                    EvalOp.callerTransport (hchain k hk ops[k] (List.getElem?_eq_getElem hk)))
                have hout_mem : (BC.Binder.anon, v_out) ∈
                    (Env.consAnonList [v_out] Ω_r.popFrame).bindings := by
                  rw [Env.bindings_consAnonList]
                  exact List.mem_append_left _ (by simp)
                have hPv : CallOutputValue D Δ Γ_l ν f αs τs v_out := by
                  refine ⟨⟨Γ_out, Env.consAnonList [v_out] Ω_r.popFrame, hΓ_out_live_sub,
                    hi_return.core.wellFormedAndLive.bindingsWf _ hout_mem,
                    Value.AllValidLifetimes.hctx_iff.mp
                      (hi_return.core.wellFormedAndLive.allLive _ hout_mem)⟩, ?_⟩
                  intro f_d' hdecl'
                  obtain rfl := hdecl.unique hdecl'
                  rw [hreturned, hout]
                have hPbF : ∀ {x : String} {u : Value},
                    (.named x, u) ∈ Ω_r.popFrame.curFrame.bindings →
                      CallerFreshFacts D Δ Γ_l Ω Γ_out (Ω_dest.pushAnon v_dest) u := by
                  intro x u hmem F hF hFfr hfr
                  have hav_e : ∀ a ∈ F, Ω_e.outFrames.AvoidsHard a := by
                    rw [hf_e]
                    intro a ha
                    exact (Env.AvoidsHard.consAnonList.mp (EvalOp.chain_avoidsHard hlstart hchain
                      (hfr a ha).1 ops.length le_rfl)).2
                  have hFΦ : Disjoint F (Φ_b 0) := by
                    rw [hΦ_b0]
                    refine Finset.disjoint_left.mpr fun a ha hm => ?_
                    rcases (Finset.mem_filter.mp hm).2 with h | h
                    · exact Finset.disjoint_left.mp hFfr ha h
                    · exact h (hfr a ha)
                  have hk0 := hkc_b.1 0 F (Finset.subset_sdiff.mpr ⟨hF, hFΦ⟩)
                    (Env.CallerKillSteps.of_avoidsHard (Ω := Ω_e) hav_e)
                  have hr0 := hkc_b.2 0 F (Finset.subset_sdiff.mpr ⟨hF, hFΦ⟩)
                    (Env.RevealPayload.of_avoidsHard (Ω := Ω_e) hav_e)
                  simp only [Function.iterate_zero, id] at hk0 hr0
                  have hFh : ∀ a ∈ F, a ∉ Ω_b₀.hidden := fun a ha hh =>
                    hb_live a (hhid_b ▸ hh) (hΓ_out_live_sub (hF ha))
                  have hfc₀ : ∀ {y : String} {r : Value},
                      (.named y, r) ∈ Ω_b₀.outFrames.bindings →
                        r.FreshCovered D Δ (Env.hctx Γ_l_b.thaw Ω_b₀) F := fun hm =>
                    ⟨hk0.containerKillSteps hFh (fun _ _ => Finset.notMem_empty _) hm,
                      hr0.revealedCoveredF hm⟩
                  have hmb : (.named x, u) ∈ Ω_b.outFrames.bindings := by
                    rw [← hframes_r]
                    exact Env.mem_bindings_of_mem_curFrame (Env.popFrame_named_mem hmem)
                  obtain ⟨r, w, hm, hew, hr'⟩ := hkept_b x u hmb
                  have hfw := (hfc₀ hm).of_eraseTypes hew.symm
                  have hfu : u.FreshCovered D Δ (Env.hctx Γ_l_b.thaw Ω_b₀) F := by
                    rcases hr' with rfl | rfl
                    · exact hfw
                    · exact hfw.strictView
                  rw [hK_b] at hfu
                  exact hfu.mono hle_b_fin
                have hPbI : ∀ {x : String} {u : Value},
                    (.named x, u) ∈ Ω_r.popFrame.curFrame.bindings →
                      CallerInitProt Γ_l Ω (Ω_dest.pushAnon v_dest) u := by
                  intro x u hmem Z hZ hroot
                  have hanc_e : ∀ q ∈ Ω.anchors, q ∈ Ω_e.anchors := fun q hq =>
                    entry_anchors_mem hentrySubtype q (Env.anchors_mem_of_folds (fun f hf => by
                      simpa only [hleninputs] using
                        EvalOp.chain_folds_mem hlstart hchain ops.length le_rfl f hf) q hq)
                  have hout0 : Env.OuterFrz Z 0 Ω_e := by
                    intro y v hm
                    rw [zero_add, Function.iterate_one, hf_e] at hm
                    obtain ⟨u₀, hu₀, hsub⟩ :=
                      EvalOp.chain_namedInitShrink hlstart hchain ops.length le_rfl hm
                    exact (hroot y u₀ hu₀).mono hsub hanc_e
                  have h0 := hkc_b.frz 0 Z hZ hout0
                  have hmb : (.named x, u) ∈ Ω_b.outFrames.bindings := by
                    rw [← hframes_r]
                    exact Env.mem_bindings_of_mem_curFrame (Env.popFrame_named_mem hmem)
                  obtain ⟨r, w, hm, hew, hr'⟩ := hkept_b x u hmb
                  have hin : u.initLfts ⊆ r.initLfts := by
                    rw [← Value.initLfts_eraseTypes r, ← hew, Value.initLfts_eraseTypes]
                    rcases hr' with rfl | rfl
                    · exact subset_rfl
                    · rw [Value.initLfts_strictView]
                  exact Env.InitRootedAt.mono
                    (h0 x r (by simpa only [zero_add, Function.iterate_one] using hm)) hin
                    fun q hq => hfin_anc q (by rw [hanc_b]; exact hq)
                have hPbA : ∀ {x : String} {u : Value},
                    (.named x, u) ∈ Ω_r.popFrame.curFrame.bindings →
                      CallerAnchProt_m201I Γ_l Ω (Ω_dest.pushAnon v_dest) u := by
                  intro x u hmem Z hZ hinit hview hanch
                  have hanc_e : ∀ q ∈ Ω.anchors, q ∈ Ω_e.anchors := fun q hq =>
                    entry_anchors_mem hentrySubtype q (Env.anchors_mem_of_folds (fun f hf => by
                      simpa only [hleninputs] using
                        EvalOp.chain_folds_mem hlstart hchain ops.length le_rfl f hf) q hq)
                  have hshr : NamedAnchShrink_m205B Ω Ω_e.outFrames := by
                    rw [hf_e]
                    exact EvalOp.chain_namedAnchShrink_m205B hlstart hchain ops.length le_rfl
                  obtain ⟨hb0, ha0⟩ := Env.callerAnch_entry_m205B hinit hview hanch hshr hanc_e
                  have h0 := (hkc_b.anch 0 Z hZ hb0 ha0).2
                  have hmb : (.named x, u) ∈ Ω_b.outFrames.bindings := by
                    rw [← hframes_r]
                    exact Env.mem_bindings_of_mem_curFrame (Env.popFrame_named_mem hmem)
                  obtain ⟨r, w, hm, hew, hr'⟩ := hkept_b x u hmb
                  exact (Value.AnchStoredP_m155I.layout_m205B
                    (h0 x r (by simpa only [zero_add, Function.iterate_one] using hm))
                    hew hr').mono (Finset.union_subset_union subset_rfl
                      (Env.reach_mono_of_anchors subset_rfl
                        fun q hq => hfin_anc q (by rw [hanc_b]; exact hq)))
                have hPbV : ∀ {x : String} {u : Value},
                    (.named x, u) ∈ Ω_r.popFrame.curFrame.bindings →
                      CallerViewKS_m395A D Δ Γ_l Ω Γ_out (Ω_dest.pushAnon v_dest) u := by
                  intro x u hmem F hF hFfr hfr hanF
                  have hav_e : ∀ a ∈ F, Ω_e.outFrames.AvoidsHard a := by
                    rw [hf_e]
                    intro a ha
                    exact (Env.AvoidsHard.consAnonList.mp (EvalOp.chain_avoidsHard hlstart hchain
                      (hfr a ha).1 ops.length le_rfl)).2
                  have havV_e : ∀ a ∈ F, Ω_e.outFrames.AvoidsViewB a := by
                    rw [hf_e]
                    intro a ha
                    exact (Env.AvoidsViewB.consAnonList.mp (EvalOp.chain_avoidsView hlstart hchain
                      (hfr a ha).2.1 ops.length le_rfl)).2
                  have hFΦ : Disjoint F (Φ_b 0) := by
                    rw [hΦ_b0]
                    refine Finset.disjoint_left.mpr fun a ha hm => ?_
                    rcases (Finset.mem_filter.mp hm).2 with h | h
                    · exact Finset.disjoint_left.mp hFfr ha h
                    · exact h (hfr a ha)
                  have hreach_e : Ω_e.reach F = ∅ :=
                    Env.reach_eq_empty_m395A fun p hp => hanF p ((hAe p).mp hp)
                  have hT0 := hkc_b.stepsV.2 0 F (Finset.subset_sdiff.mpr ⟨hF, hFΦ⟩)
                    (Env.CallerKillStepsV.of_avoidsView_m395A (Ω := Ω_e) havV_e)
                  have hR0 := hR_b Γ_l.live subset_rfl
                    (fun k => if k = 0 then Γ_l.live \ F else Γ_l.live)
                    (fun k => by
                      cases k with
                      | zero => exact Finset.sdiff_subset
                      | succ k => exact subset_rfl)
                    (Env.trackedUnexposedR_fresh_m395A hreach_e
                      fun a ha => ⟨hav_e a ha, havV_e a ha⟩)
                    0 F (fun a ha => Finset.mem_sdiff.mpr ⟨hF ha, fun h =>
                      (Finset.mem_sdiff.mp (by simpa only [if_true] using h)).2 ha⟩)
                    (by rw [hreach_e]; exact Env.RFormsX_m297A.of_empty_m395A)
                  simp only [Function.iterate_zero, id] at hT0 hR0
                  have hV0 : Env.CallerKillStepsV D Δ (fun _ a => a ∈ F ∨ a ∈ Ω_b₀.reach F)
                      (Env.hctx Γ_l_b.thaw Ω_b₀) Ω_b₀ :=
                    hT0.or (hR0 none)
                  have hmb : (.named x, u) ∈ Ω_b.outFrames.bindings := by
                    rw [← hframes_r]
                    exact Env.mem_bindings_of_mem_curFrame (Env.popFrame_named_mem hmem)
                  obtain ⟨r, w, hm, hew, hr'⟩ := hkept_b x u hmb
                  have hfw := (hV0.containerViewKS_m395A hm).of_eraseTypes hew.symm
                  have hfu : u.ContainerViewKS_m395A D Δ (Env.hctx Γ_l_b.thaw Ω_b₀)
                      (fun _ a => a ∈ F ∨ a ∈ Ω_b₀.reach F) := by
                    rcases hr' with rfl | rfl
                    · exact hfw
                    · exact hfw.strictView
                  rw [hK_b] at hfu
                  refine hfu.mono (fun _ a hP => ?_) hle_b_fin
                  rcases hP with hP | hS
                  · exact .inl hP
                  · exact .inr (Env.reach_mono_of_anchors subset_rfl
                      (fun p hp => (hanc_final_iff p).mp hp) hS)
                have hPbL : ∀ {x : String} {u : Value},
                    (.named x, u) ∈ Ω_r.popFrame.curFrame.bindings →
                      CallerLiveForms_m401 D Δ Γ_l Ω Γ_out (Ω_dest.pushAnon v_dest) u := by
                  intro x u hmem G hG
                  have h_e : Env.OuterFormsF D Δ (Env.hctx Γ_l.freeze.thaw Ω_e)
                      (Γ_l.live \ G) (0 + 1) Ω_e := by
                    have h_src := Env.outerFormsF_entry_m401 hentrySource.frozenKillSteps.1
                      hentrySource.hiddenPinned
                      fun p hp => hG p ((hAe p).mp (entry_anchors_mem hentrySubtype p hp))
                    have h_src_w : Env.OuterFormsF D Δ
                        (Env.hctx Γ_l (Env.consAnonList
                          ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)))
                        (Γ_l.live \ G) 0
                        (Env.consAnonList
                          ((List.range f_d.inputs.length).map values).reverse
                          ((Ωls ops.length).withUp ∅)) :=
                      Env.OuterFormsF.of_map id (fun i b v _ hb => ⟨by
                        simp only [Env.bindings_consAnonList] at hb ⊢
                        exact hb,
                        Nat.zero_le _⟩)
                        (fun p hp => by
                          rw [anchors_consAnonList_withUp]; exact hp)
                        (fun a ha => by
                          rw [hidden_consAnonList_withUp] at ha; exact ha)
                        (BC.Ctx.Le.refl _) h_src
                    exact Env.OuterFormsF.entryShift_m401 (L := (Ωls ops.length).withUp ∅)
                      (held := ((List.range f_d.inputs.length).map values).reverse) hf_e
                      (fun p hp => entry_anchors_mem hentrySubtype p
                        (by rwa [anchors_consAnonList_withUp] at hp))
                      (fun a ha => by
                        rw [hidden_consAnonList_withUp]
                        exact entry_hidden_mem hentrySubtype a ha)
                      (hle_e.trans hle_entry) h_src_w
                  have h0 := hkc_b.outer 0 (Γ_l.live \ G) Finset.sdiff_subset h_e
                  have hmb : (.named x, u) ∈ Ω_b.outFrames.bindings := by
                    rw [← hframes_r]
                    exact Env.mem_bindings_of_mem_curFrame (Env.popFrame_named_mem hmem)
                  obtain ⟨r, w, hm, hew, hr'⟩ := hkept_b x u hmb
                  have hfw := (h0.containerLiveForms_m401 hm).of_eraseTypes hew.symm
                  have hfu : u.ContainerLiveForms_m401 D Δ (Env.hctx Γ_l_b.thaw Ω_b₀) Ω_b₀
                      (Γ_l.live \ G) := by
                    rcases hr' with rfl | rfl
                    · exact hfw
                    · exact hfw.strictView
                  have huh : ∀ η ∈ u.hidden, η ∈ (Ω_dest.pushAnon v_dest).hidden := by
                    intro η hη
                    have hmem' : (BC.Binder.named x, u) ∈
                        (Env.consAnonList [v_out] Ω_r.popFrame).bindings := by
                      rw [Env.bindings_consAnonList]
                      exact List.mem_append_right _ (Env.mem_bindings_of_mem_curFrame hmem)
                    have h1 : η ∈ (Env.consAnonList [v_out] Ω_r.popFrame).hidden :=
                      List.mem_flatMap.mpr ⟨_, hmem', hη⟩
                    rw [Env.hidden_eq_folds] at h1 ⊢
                    obtain ⟨f, hf, hηf⟩ := List.mem_flatMap.mp h1
                    exact List.mem_flatMap.mpr ⟨f, (EnvWrite.store_folds_perm
                      (Place.read_at_output hplace_dest) hwrite_dest).mem_iff.mpr hf, hηf⟩
                  rw [hK_b] at hfu
                  refine (hfu.mono hle_b_fin).env
                    (fun q hq => hfin_anc q (by rw [hanc_b]; exact hq))
                    (fun a ha => (hhid_final_iff a).mp ha) huh
                have hPbS : ∀ {x : String} {u : Value},
                    (.named x, u) ∈ Ω_r.popFrame.curFrame.bindings →
                      CallerMbSyn_m443A Γ_l Ω (Ω_dest.pushAnon v_dest) u := by
                  intro x u hmem G hG hfrG hav havV hanG
                  have hwfE := hentrySource.core.wellFormedAndLive
                  have h_e : Env.MbSynK_m372B G 1 Ω_e := by
                    refine Env.mbSynK_entry_m443A (Γ := Γ_l)
                      (E := Env.consAnonList ((List.range f_d.inputs.length).map values).reverse
                        (Ωls ops.length))
                      hentrySource.hiddenPinned2.real
                      hentrySource.curHiddenPinned2V
                      hentrySource.outerMbSyn
                      (fun k x root P ℓ α₀ α τ_p_0 τ_p w hb hr => ?_)
                      (fun k x root P T n αs τs vs ηs ζ φ hb hr => ?_)
                      hfrG
                      (fun a ha => ?_)
                      (fun a ha => ?_)
                      (fun p hp => hanG p ((hAe p).mp (entry_anchors_mem hentrySubtype p hp)))
                      (entry_anchors_mem hentrySubtype)
                      (fun a ha => by
                        rw [EnvSubtype.hidden_eq hentrySubtype]
                        exact Env.hidden_mem_of_folds entry_folds_mem a ha)
                      (fun j hj => ⟨j - Ω_e.curFrame.bindings.length +
                        ((List.range f_d.inputs.length).map values).reverse.length, ?_⟩)
                    · have hl : (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse
                          (Ωls ops.length)).lookup k = some root := by
                        unfold Env.lookup; rw [hb]; rfl
                      have hv := hwfE.allLive_read_hctx (π := ⟨k, P⟩) (.base hl hr)
                      simp only [Value.AllValidLifetimes] at hv
                      exact ⟨(Env.hctx_live_mem_iff _ _ α₀).mp hv.1, fun a ha => by
                        subst ha
                        exact (Env.hctx_live_mem_iff _ _ a).mp (BC.LftValid_some.mp hv.2.1)⟩
                    · obtain ⟨_, hr'⟩ := (hwfE.toWellFormed.bindingsWf _ (List.mem_of_getElem? hb)).read
                        hr hwfE.declsWf
                      obtain ⟨_, -, -, -, -, -, hcons, -⟩ := hr'
                      exact (hcons rfl).1
                    · obtain ⟨hheld, hrest⟩ := Env.AvoidsInitB_m443A.consAnonList.mp
                        (EvalOp.chain_avoidsInit_m443A hlstart hchain (hav a ha) ops.length le_rfl)
                      exact Env.AvoidsInitB_m443A.consAnonList.mpr
                        ⟨fun v hv => hheld v (by rwa [hleninputs]), hrest⟩
                    · obtain ⟨hheld, hrest⟩ := Env.AvoidsViewB.consAnonList.mp
                        (EvalOp.chain_avoidsView hlstart hchain (havV a ha) ops.length le_rfl)
                      exact Env.AvoidsViewB.consAnonList.mpr
                        ⟨fun v hv => hheld v (by rwa [hleninputs]), hrest⟩
                    · rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hj,
                        ← Env.outFrames_bindings, hf_e, Env.bindings_consAnonList,
                        List.getElem?_append_right (by simp)]
                      simp
                  have h0 : Env.MbSynK_m372B G 1 Ω_b₀ := hSy_b.1 G hG 0 h_e
                  have hmb : (.named x, u) ∈ Ω_b.outFrames.bindings := by
                    rw [← hframes_r]
                    exact Env.mem_bindings_of_mem_curFrame (Env.popFrame_named_mem hmem)
                  obtain ⟨r, w, hm, hew, hr'⟩ := hkept_b x u hmb
                  have hfw := (h0.mbSynV_m443A hm).of_eraseTypes hew
                  have hfu : u.MbSynV_m443A (fun a => a ∉ G ∧ a ∉ Ω_b₀.reach G) Ω_b₀ := by
                    rcases hr' with rfl | rfl
                    · exact hfw
                    · exact hfw.strictView
                  have huh : ∀ η ∈ u.hidden, η ∈ (Ω_dest.pushAnon v_dest).hidden := by
                    intro η hη
                    have hmem' : (BC.Binder.named x, u) ∈
                        (Env.consAnonList [v_out] Ω_r.popFrame).bindings := by
                      rw [Env.bindings_consAnonList]
                      exact List.mem_append_right _ (Env.mem_bindings_of_mem_curFrame hmem)
                    have h1 : η ∈ (Env.consAnonList [v_out] Ω_r.popFrame).hidden :=
                      List.mem_flatMap.mpr ⟨_, hmem', hη⟩
                    rw [Env.hidden_eq_folds] at h1 ⊢
                    obtain ⟨f, hf, hηf⟩ := List.mem_flatMap.mp h1
                    exact List.mem_flatMap.mpr ⟨f, (EnvWrite.store_folds_perm
                      (Place.read_at_output hplace_dest) hwrite_dest).mem_iff.mpr hf, hηf⟩
                  refine hfu.env (fun a ha => ⟨ha.1, fun hR => ha.2 ?_⟩)
                    (fun q hq => hfin_anc q (by rw [hanc_b]; exact hq)) huh
                  exact Env.reach_mono_of_anchors subset_rfl
                    (fun q hq => hfin_anc q (by rw [hanc_b]; exact hq)) hR
                have hPbN : ∀ {x : String} {u : Value},
                    (.named x, u) ∈ Ω_r.popFrame.curFrame.bindings →
                      CallerNfSyn_m537 Γ_l Ω (Ω_dest.pushAnon v_dest) u := by
                  intro x u hmem G hG hav hanG
                  have h_e : Env.NfSynK_m372B G 1 Ω_e := by
                    refine Env.nfSynK_entry_m537 (Γ := Γ_l)
                      (E := Env.consAnonList ((List.range f_d.inputs.length).map values).reverse
                        (Ωls ops.length))
                      (Env.OuterNFSyn_m349I.toK1_m372B
                        (by simpa only [Env.consAnonList_nil] using hi_e.outerNFSyn))
                      (fun a ha => ?_)
                      (fun p hp => hanG p ((hAe p).mp (entry_anchors_mem hentrySubtype p hp)))
                      (fun p hp => by
                        have hpΩ : p ∈ Ω.anchors := (hAe p).mp hp
                        exact Env.anchors_mem_of_folds (fun f hf => by
                          simpa only [hleninputs] using
                            EvalOp.chain_folds_mem hlstart hchain ops.length le_rfl f hf) p hpΩ)
                      (fun j hj => ⟨j - Ω_e.curFrame.bindings.length +
                        ((List.range f_d.inputs.length).map values).reverse.length, ?_⟩)
                    · obtain ⟨hheld, hrest⟩ := Env.AvoidsLandB_m537.consAnonList.mp
                        (EvalOp.chain_avoidsLand_m537 hlstart hchain (hav a ha) ops.length le_rfl)
                      exact Env.AvoidsLandB_m537.consAnonList.mpr
                        ⟨fun v hv => hheld v (by rwa [hleninputs]), hrest⟩
                    · rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right hj,
                        ← Env.outFrames_bindings, hf_e, Env.bindings_consAnonList,
                        List.getElem?_append_right (by simp)]
                      simp
                  have h0 : Env.NfSynK_m372B G 1 Ω_b₀ := hSy_b.2 G hG 0 h_e
                  have hmb : (.named x, u) ∈ Ω_b.outFrames.bindings := by
                    rw [← hframes_r]
                    exact Env.mem_bindings_of_mem_curFrame (Env.popFrame_named_mem hmem)
                  obtain ⟨r, w, hm, hew, hr'⟩ := hkept_b x u hmb
                  have hfw := (h0.synV_m537 hm).subjA_eraseTypes hew
                  have hfu : Value.SynV_m537 Value.SubjA_m402A
                      (fun a => a ∉ G ∧ a ∉ Ω_b₀.reach G) Ω_b₀ u := by
                    rcases hr' with rfl | rfl
                    · exact hfw
                    · exact hfw.subjA_strictView
                  have huh : ∀ η ∈ u.hidden, η ∈ (Ω_dest.pushAnon v_dest).hidden := by
                    intro η hη
                    have hmem' : (BC.Binder.named x, u) ∈
                        (Env.consAnonList [v_out] Ω_r.popFrame).bindings := by
                      rw [Env.bindings_consAnonList]
                      exact List.mem_append_right _ (Env.mem_bindings_of_mem_curFrame hmem)
                    have h1 : η ∈ (Env.consAnonList [v_out] Ω_r.popFrame).hidden :=
                      List.mem_flatMap.mpr ⟨_, hmem', hη⟩
                    rw [Env.hidden_eq_folds] at h1 ⊢
                    obtain ⟨f, hf, hηf⟩ := List.mem_flatMap.mp h1
                    exact List.mem_flatMap.mpr ⟨f, (EnvWrite.store_folds_perm
                      (Place.read_at_output hplace_dest) hwrite_dest).mem_iff.mpr hf, hηf⟩
                  refine hfu.env (fun a ha => ⟨ha.1, fun hR => ha.2 ?_⟩)
                    (fun q hq => hfin_anc q (by rw [hanc_b]; exact hq)) huh
                  exact Env.reach_mono_of_anchors subset_rfl
                    (fun q hq => hfin_anc q (by rw [hanc_b]; exact hq)) hR
                /- TRAP #4B: per-binding `hi_b₀`-outer facts for callee-eliminated lifetimes
                   `Γ_out.live \ Γ_l.live = Γ_l_b.live \ Γ_l_b.frozen`. -/
                have hPbE : ∀ {x : String} {u : Value},
                    (.named x, u) ∈ Ω_r.popFrame.curFrame.bindings →
                      CallerElimFacts D Δ Γ_l Γ_out (Ω_dest.pushAnon v_dest) u := by
                  intro x u hmem
                  have hmb : (.named x, u) ∈ Ω_b.outFrames.bindings := by
                    rw [← hframes_r]
                    exact Env.mem_bindings_of_mem_curFrame (Env.popFrame_named_mem hmem)
                  obtain ⟨r, w, hm, hew, hr'⟩ := hkept_b x u hmb
                  have hle_b0_fin : BC.Ctx.Le (Env.hctx Γ_l_b Ω_b₀)
                      (Env.hctx Γ_out (Ω_dest.pushAnon v_dest)) := by
                    have h1 : BC.Ctx.Le (Env.hctx Γ_l_b Ω_b₀) (Env.hctx Γ_l_b.thaw Ω_b₀) :=
                      Env.hctx_le_thaw Γ_l_b Ω_b₀
                    rw [hK_b Γ_l_b.thaw] at h1
                    exact h1.trans hle_b_fin
                  have huh : ∀ η ∈ u.hidden, η ∈ (Ω_dest.pushAnon v_dest).hidden := by
                    intro η hη
                    have hmem' : (BC.Binder.named x, u) ∈
                        (Env.consAnonList [v_out] Ω_r.popFrame).bindings := by
                      rw [Env.bindings_consAnonList]
                      exact List.mem_append_right _ (Env.mem_bindings_of_mem_curFrame hmem)
                    have h1 : η ∈ (Env.consAnonList [v_out] Ω_r.popFrame).hidden :=
                      List.mem_flatMap.mpr ⟨_, hmem', hη⟩
                    rw [Env.hidden_eq_folds] at h1 ⊢
                    obtain ⟨f, hf, hηf⟩ := List.mem_flatMap.mp h1
                    exact List.mem_flatMap.mpr ⟨f, (EnvWrite.store_folds_perm
                      (Place.read_at_output hplace_dest) hwrite_dest).mem_iff.mpr hf, hηf⟩
                  have hFh_elim : ∀ a ∈ Γ_l_b.live \ Γ_l_b.frozen, a ∉ Ω_b₀.hidden :=
                    fun a ha hh => hb_live a (hhid_b ▸ hh) (Finset.mem_sdiff.mp ha).1
                  have hfc_r : r.FreshCovered D Δ (Env.hctx Γ_l_b Ω_b₀)
                      (Γ_l_b.live \ Γ_l_b.frozen) := by
                    have hk_el := Env.SimInvariant.callerKillSteps_outer hi_b₀
                      (Γ_l_b.live \ Γ_l_b.frozen) hFh_elim
                    refine ⟨hk_el.containerKillSteps hFh_elim
                        (fun a ha => (Finset.mem_sdiff.mp ha).2) hm,
                      fun Q₀ e R y c u₀ hQv hy hct hyc hr_u hff hnmb ⟨a, ha_h, ha_s⟩ => ?_⟩
                    exact hi_b₀.outerRevealedCovered x r Q₀ e R y c u₀ hm hQv hy hct hyc hr_u hff
                      hnmb ⟨a, ha_h, (Finset.mem_sdiff.mp ha_s).2, hFh_elim a ha_s⟩
                  have hvks_r : r.ContainerViewKS_m395A D Δ (Env.hctx Γ_l_b Ω_b₀)
                      (fun α₀ a => a ∈ Γ_l_b.live \ Γ_l_b.frozen ∨
                        (a ∈ Ω_b₀.hidden ∧ a ∈ Env.prot Γ_l_b Ω_b₀ ∧
                          a ∉ Ω_b₀.reach Γ_l_b.frozen ∧ a ≠ α₀)) := by
                    obtain ⟨i₀, hi₀_out, hget₀⟩ := Env.exists_pos_of_mem_outFrames hm
                    have hl₀ : Ω_b₀.lookup i₀ = some r := by simp [Env.lookup, hget₀]
                    intro Q₀ e R y c ℓ α₀ a τ_p_0 τ_p w₀ hQv hy hct hyc hr_mb hP
                    have hr_env : EnvRead Ω_b₀ ⟨i₀, Q₀ ++ e :: R⟩
                        (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) :=
                      .base hl₀ (hy.append (Read.cons_iff.mpr ⟨c, hyc, hr_mb⟩))
                    have hnv : ¬ Ω_b₀.VisiblePath ⟨i₀, Q₀ ++ e :: R⟩ := by
                      rintro ⟨x', v', hget', hvis'⟩
                      rw [hget₀] at hget'
                      cases hget'
                      obtain ⟨c', hc'⟩ := Value.VisibleAlong.visibleChildAt_of_read' hvis' hy
                      rw [hct.visibleChildAt] at hc'
                      cases hc'
                    rcases hP with hlive_a | ⟨ha_h, ha_p, ha_nf, hne⟩
                    · have ha_nh : a ∉ Ω_b₀.hidden.toFinset := fun h =>
                        hFh_elim a hlive_a (List.mem_toFinset.mp h)
                      by_cases hαh : α₀ ∈ Ω_b₀.hidden.toFinset
                      · exact hi_b₀.fksViewKillProt ⟨i₀, Q₀ ++ e :: R⟩ ℓ α₀ a τ_p_0 τ_p w₀
                          hr_env hnv hi₀_out hαh ha_nh (Finset.mem_sdiff.mp hlive_a).2
                      · exact hi_b₀.frozenKillSteps2.real.1.2 ⟨i₀, Q₀ ++ e :: R⟩ ℓ α₀ a τ_p_0
                          τ_p w₀ ⟨hr_env, hnv, hi₀_out, hαh,
                            ⟨ha_nh, .inl (Finset.mem_sdiff.mp hlive_a).2⟩⟩
                    · exact hi_b₀.outerProtKillFormsH ⟨i₀, Q₀ ++ e :: R⟩ ℓ α₀ a τ_p_0 τ_p w₀
                        hr_env hi₀_out hnv (List.mem_toFinset.mpr ha_h) ha_p ha_nf hne
                  have hsv_r : r.ContainerSelfViewKS D Δ (Env.hctx Γ_l_b Ω_b₀) Γ_l_b Ω_b₀
                      Γ_l_b.frozen := by
                    obtain ⟨i₀, hi₀_out, hget₀⟩ := Env.exists_pos_of_mem_outFrames hm
                    have hl₀ : Ω_b₀.lookup i₀ = some r := by simp [Env.lookup, hget₀]
                    intro Q₀ e R y c ℓ α₀ τ_p_0 τ_p w₀ hQv hy hct hyc hr_mb hnh hh hp hnf
                    have hr_env : EnvRead Ω_b₀ ⟨i₀, Q₀ ++ e :: R⟩
                        (.mutBorrow ℓ α₀ (some α₀) τ_p_0 τ_p w₀) :=
                      .base hl₀ (hy.append (Read.cons_iff.mpr ⟨c, hyc, hr_mb⟩))
                    have hnv : ¬ Ω_b₀.VisiblePath ⟨i₀, Q₀ ++ e :: R⟩ := by
                      rintro ⟨x', v', hget', hvis'⟩
                      rw [hget₀] at hget'
                      cases hget'
                      obtain ⟨c', hc'⟩ := Value.VisibleAlong.visibleChildAt_of_read' hvis' hy
                      rw [hct.visibleChildAt] at hc'
                      cases hc'
                    have hifc : ¬ Ω_b₀.InsideFoldedHidingChain ⟨i₀, Q₀ ++ e :: R⟩ α₀ := by
                      intro hi
                      obtain ⟨b', r', hb', hval_in⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
                      rw [hget₀] at hb'
                      cases hb'
                      exact hnh ((Value.InsideFoldedHidingIn.append_iff hy hQv).mp hval_in)
                    have hα_nfr : α₀ ∉ Γ_l_b.frozen ∪ Env.frz Γ_l_b Ω_b₀ := by
                      intro hm'
                      rcases Finset.mem_union.mp hm' with h1 | h2
                      · exact hb_live α₀ (hhid_b ▸ hh) (Γ_l_b.frozenLive h1)
                      · exact hnf h2
                    exact hi_b₀.outerProtKillForms ⟨i₀, Q₀ ++ e :: R⟩ ℓ α₀ α₀ τ_p_0 τ_p w₀
                      hr_env hifc hi₀_out hnv (List.mem_toFinset.mpr hh) hp hα_nfr
                  refine ⟨?_, ?_, ?_⟩
                  · have hfw := hfc_r.of_eraseTypes hew.symm
                    have hfu : u.FreshCovered D Δ (Env.hctx Γ_l_b Ω_b₀)
                        (Γ_l_b.live \ Γ_l_b.frozen) := by
                      rcases hr' with rfl | rfl
                      · exact hfw
                      · exact hfw.strictView
                    rw [hΓ_l_b_frz] at hfu
                    exact hfu.mono hle_b0_fin
                  · have hfw := hvks_r.of_eraseTypes hew.symm
                    have hfu : u.ContainerViewKS_m395A D Δ (Env.hctx Γ_l_b Ω_b₀)
                        (fun α₀ a => a ∈ Γ_l_b.live \ Γ_l_b.frozen ∨
                          (a ∈ Ω_b₀.hidden ∧ a ∈ Env.prot Γ_l_b Ω_b₀ ∧
                            a ∉ Ω_b₀.reach Γ_l_b.frozen ∧ a ≠ α₀)) := by
                      rcases hr' with rfl | rfl
                      · exact hfw
                      · exact hfw.strictView
                    refine hfu.mono (fun α₀ a hP => ?_) hle_b0_fin
                    rw [hΓ_l_b_frz]
                    rcases hP with h1 | ⟨h1, h2, h3, h4⟩
                    · exact .inl h1
                    · exact .inr ⟨(hhid_final_iff a).mp h1,
                        Env.reach_mono_of_anchors subset_rfl
                          (fun p hp => (hanc_final_iff p).mp hp) h2,
                        fun hr => h3 (Env.reach_mono_of_anchors subset_rfl
                          (fun p hp => (hanc_final_iff p).mpr hp) hr), h4⟩
                  · have hfw := hsv_r.of_eraseTypes hew.symm
                    have hfu : u.ContainerSelfViewKS D Δ (Env.hctx Γ_l_b Ω_b₀) Γ_l_b Ω_b₀
                        Γ_l_b.frozen := by
                      rcases hr' with rfl | rfl
                      · exact hfw
                      · exact hfw.strictView
                    rw [hΓ_l_b_frz] at hfu
                    exact (hfu.mono hle_b0_fin).env hanc_final_iff
                      (fun a ha => (hhid_final_iff a).mp ha) huh
                have hPb : ∀ {x : String} {u : Value},
                    (.named x, u) ∈ Ω_r.popFrame.curFrame.bindings →
                      CallerFacts D Δ Γ_l Ω Γ_out (Ω_dest.pushAnon v_dest) u :=
                  fun hmem => ⟨hPbF hmem, hPbI hmem, hPbA hmem, hPbV hmem, hPbL hmem, hPbS hmem,
                    hPbN hmem, hPbE hmem⟩
                intro x u' hmem
                exact OutcomeCallerFrame.of_return_mem (Ξ' := Γ_out) hargsCaller hframe_r
                  hwrite_dest hvis_dest hPv hPb hmem
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he
      | loop he | callPtr he =>
          cases he

/-- The call interface without the G-19 carry (used by the plain Eval-Call simulation,
    `call_simulation`). -/
theorem call_frozen_induction_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks) :
    CallFrozenInductionStep D Δ Γ₀ :=
  CallFrozenInductionStepProt.weak (call_frozen_induction_step_prot hD hbchk)

end BorrowCheck.LLBCA.Call
