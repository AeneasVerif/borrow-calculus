module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldRewrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapVShared
public import BorrowCheck.LLBCA.Proofs.Typing.StructAlongDeadRight
public import BorrowCheck.BC.Proofs.DeadRightAlongF

/-!
# DEAD-RIGHT-F: a Dead-Right crossing of a folded field becomes a dead mutable borrow

`reports/bc3-inv-deadright.md` #23 (round m3, w1). Proof-side; no rule, invariant or statement
change. Inside the field `k` of a folded value `K` (a named binding of the current frame), the field
typing may cross, along a structural path, a mutable borrow `C = MB(ℓ, α₀, α, τ_p_0, τ_p, w)`
related to the field type's `&β mut (τ'_p | τ'_c)` only by BC Subtype-MutableBorrow-Dead-Right
(`BC.SubtypeTF.DeadRightAlong`: `β` dead, `C`'s image forgettable and compatible). Then LLBCα
Subtype-MutableBorrow-Dead-Right rewrites `C` into the dead borrow
`DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)`, whose BC view **is** the field type's node there, so the
field re-checks by the congruences above the first crossing (`BC.SubtypeTF.DeadRightAlong.first_fdr`).

The step is a `Reorg-Subtype` (`Env.FoldFieldRewrite`), and a step of the fold pass lowering
`openMbCount` (a dead borrow counts nothing, `C` counted itself) and keeping `rlTrueCount` (the
dead borrow's retained value is counted). It replaces, for a Dead-Right-crossed node, the WRAP-V-F
step of `Env.FoldWrapVStepM.of_killTyped`, whose re-check cannot keep the crossing forgettable (#23:
the wrapped node's new image `mut_loan ρ τ_N` is unrelated to the crossing's promise).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The first Dead-Right crossing, with the rebuild above it** (L1 of
    `reports/bc3-inv-deadright.md` keeping `SubtypeTF.structPath_inv`'s first outcome at the
    crossing): the crossing's premises (forgettability of the source borrow, compatibility with the
    target borrow), and the closure replacing the source borrow by any node typed at the target
    borrow at the tracked index. -/
theorem BC.SubtypeTF.DeadRightAlong.first_fdr {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ : BC.Ty} (hwf : σ.WellFormed D Δ)
    (h : BC.SubtypeTF D Δ Γ Α σ τ) :
    ∀ {Q : BC.PathElems}, BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q →
      ∃ (Q₁ Q₂ : BC.PathElems) (α β : Option Lifetime) (τ_p τ_c τ'_p τ'_c : BC.Ty),
        Q = Q₁ ++ .deref :: Q₂ ∧ BC.Ty.StructAt σ Q₁ (.mutBorrow α τ_p τ_c) ∧
        BC.Ty.StructAt τ Q₁ (.mutBorrow β τ'_p τ'_c) ∧
        BC.SubtypeTF.OnlyDeadRight D Δ Γ (BC.Ty.alphaS Γ Α σ Q₁) α β τ_p τ_c τ'_p τ'_c ∧
        BC.Forgettable D Δ Γ (BC.Ty.alphaS Γ Α σ Q₁) false (.mutBorrow α τ_p τ_c) ∧
        BC.Compat D (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) ∧
        ∀ w σ', BC.Ty.ReplaceAt σ Q₁ (.mutBorrow α τ_p τ_c) w σ' →
          BC.SubtypeTF D Δ Γ (BC.Ty.alphaS Γ Α σ Q₁) w (.mutBorrow β τ'_p τ'_c) →
          BC.SubtypeTF D Δ Γ Α σ' τ := by
  intro Q hdr
  induction hn : Q.length using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
      obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, hτ₁, hodr⟩ := hdr
      rcases BC.SubtypeTF.structPath_inv hσ₁ hwf h with
        ⟨τu, hst, hsub, hrepc⟩ | ⟨Q₁', e, Q₂', τ₁, hQ, hst, hnh⟩ | hdr'
      · cases hst.det hτ₁
        obtain ⟨hf, hc⟩ :=
          BC.SubtypeTF.DeadRightAlongF.node (hσ₁.wellFormed hwf) hsub hodr
        exact ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, hτ₁, hodr, hf, hc, hrepc⟩
      · subst hQ
        exact absurd (hτ₁.prefix_structHead hst) hnh
      · have hlt : Q₁.length < n := by
          subst hn
          simp
        obtain ⟨R₁, R₂, α', β', p, c, p', c', rfl, hσR, hτR, hodrR, hfR, hcR, hrebR⟩ :=
          ih _ hlt hdr' rfl
        exact ⟨R₁, R₂ ++ .deref :: Q₂, α', β', p, c, p', c', by simp, hσR, hτR, hodrR, hfR, hcR,
          hrebR⟩

/-- The prefix of a structural path read to some node is structural. -/
theorem Value.StructAlong.prefix_fdr : ∀ {P₁ P₂ : PathElems} {v y : Value},
    v.StructAlong (P₁ ++ P₂) → Read v P₁ y → v.StructAlong P₁
  | [], _, _, _, _, _ => trivial
  | e :: P₁, P₂, v, y, hs, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hc
              rw [hc] at hc'
              cases hc'
              exact ⟨c, hc, Value.StructAlong.prefix_fdr hs' hcr⟩
          | _ => exact (show False from hs).elim
      | box d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.StructAlong.prefix_fdr (v := d) hs hcr
          | _ => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Value.StructAlong.prefix_fdr (v := d) hs hcr
          | _ => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c', hc', hs'⟩ := hs
                  simp only [Value.childAt] at hc
                  rw [hc] at hc'
                  cases hc'
                  exact ⟨c, hc, Value.StructAlong.prefix_fdr hs' hcr⟩
              | _ => exact (show False from hs).elim
          | false => cases e with | _ => exact (show False from hs).elim
      | _ => cases e with | _ => exact (show False from hs).elim

/-- Proof-only: **DEAD-RIGHT-F**. Inside the field `k` of a folded value of a named binding of the
    current frame, the mutable borrow `C` at the loan spine `P` of the field is rewritten into the
    dead borrow `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)` (`Env.FoldFieldRewrite`; in practice by
    LLBCα Subtype-MutableBorrow-Dead-Right, `β` dead). -/
def Env.FoldDeadRightStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Env.FoldFieldRewrite D Δ Γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) Ω Ω'

/-- **DEAD-RIGHT-F is a `Reorg-Subtype`** keeping the structural invariants and `toBC`
    (`Env.FoldFieldRewrite.reorg`): the dead borrow's only child is `C`, its fold anchors are `C`'s
    contained ones and none dead. -/
theorem Env.FoldDeadRightStep.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) (h : Env.FoldDeadRightStep D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, h⟩ := h
  refine h.reorg hwf hhw hacyc hcc (fun {R y} hr => ?_)
    ⟨fun _ => trivial, fun hc => hc⟩
  cases R with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
  | cons e R' =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr ⟨R', hcr⟩
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- **P3D across DEAD-RIGHT-F** (`Env.FoldFieldRewrite.p3D`). -/
theorem Env.FoldDeadRightStep.p3D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldDeadRightStep D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) {L Φ : Nat → Finset Lifetime} (hP3 : Env.P3D D L Φ Ω) :
    Env.P3D D L Φ Ω' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := h
  exact h.p3D hhid hanc hP3

/-- **DEAD-RIGHT-F at depth in the current frame** is `Env.FoldDeadRightStep`. -/
theorem Env.FoldDeadRightAt.toStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hcur : i < Ω.curFrame.bindings.length) (h : Env.FoldDeadRightAt D Δ Γ i Ω Ω') :
    Env.FoldDeadRightStep D Δ Γ Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, -, hleaf, hxwf, hxal, hre, rfl⟩ := h
  exact ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ,
    k, hk, P, f', hcur, hget, hQ, hrK, hwK, hP, hrN, hwP, hleaf, hxwf, hxal, hre, rfl⟩

/-- **DEAD-RIGHT-F exists** at a folded field whose typing crosses, along the structural path `P`,
    a mutable borrow related to the field type only by Subtype-MutableBorrow-Dead-Right (`hdr`, for
    the folded value's declaration `T_d`). The first such crossing (`first_fdr`) is the image of a
    mutable borrow `C` read at a prefix `P₁` of `P` (`Value.StructAlong.mutBorrow_of_toBC_drr`); `C`
    is rewritten into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)` with `&β mut (τ'_p | τ'_c)` the field
    type's node at `P₁`: the leaf is LLBCα Subtype-MutableBorrow-Dead-Right (`β` dead, `C`
    forgettable at its LLBCα index by `Value.alphaS_retarget` and `Forgettable.of_toBC`, compatible
    with the target), and the new field re-checks by the rebuild above the crossing with the
    reflexive leaf (the dead borrow's image is the target node). -/
theorem Env.FoldDeadRightAt.of_deadRightAlong {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)) :
    ∃ out, Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) ∧ ∃ nv, Write root Q nv out := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, hlen, -, hty, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQe, hσ₁, hτ₁, hodr, hfB, hcomp, hreb⟩ :=
    BC.SubtypeTF.DeadRightAlong.first_fdr hfwf (hsubBC.toTransFree hD hfwf) hdr
  obtain ⟨P₁, P₂, ℓ, α₀, α', τ_p_0, τ_p', w, rfl, rfl, hrC⟩ := hP.mutBorrow_of_toBC_drr hQe hσ₁
  have hP₁ : vs[k].StructAlong P₁ := Value.StructAlong.prefix_fdr hP hrC
  have hCto : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC = .mutBorrow α τ_p τ_c :=
    (Read.structAt_toBC hrC hP₁).det hσ₁
  -- the node's well-formedness, validity, hidden liveness and anchors
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P₁ hP₁⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrC⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) := .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.StructAlong.foldedSpine P₁ hP₁).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  -- the forgettability, at the LLBCα index
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := ΑK) (f := vs[k]) P₁ hwfk hP₁
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh ΑK vs[k] P₁) false
      (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC := hCto ▸ hfB.change_alpha hret
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node
  have hwτ₁ := hτ₁.wellFormed hτkwf
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτ₁
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hτ₁.allValid_wvs hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  -- the new node
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P₁) := by
    unfold Value.WellFormed
    exact ⟨hpc, hodr.1, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrC (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwP
  rw [hCto] at hrep
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh ΑK f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype
  have hhard : ∀ P' S y, P₁ = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅ := by
    intro P' S y hPS hy
    by_cases hS : S = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrC
      rfl
    · exact Value.StructAlong.hardInit_strict P' (hPS ▸ hP₁) hS hy
  exact ⟨out, ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁, f', ℓ, α₀, α', τ_p_0,
    τ_p', w, β, τ'_p, τ'_c, hget, hQ, hrK, hwK, Value.StructAlong.loanSpine P₁ hP₁, hrC, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hodr.1 (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl⟩, _, hwK⟩

/-- **DEAD-RIGHT-F exists** in the current frame (`Env.FoldDeadRightAt.of_deadRightAlong`). -/
theorem Env.FoldDeadRightStep.of_deadRightAlong {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)) :
    ∃ out, Env.FoldDeadRightStep D Δ Γ Ω (Ω.update i out) :=
  (Env.FoldDeadRightAt.of_deadRightAlong hwf hhw hget hQ hrK hk hP hT hk' hdr).imp
    fun _ h => h.1.toStep hcur

/-- **DEAD-RIGHT-F is a step of the pass** (current frame; as `fold_pass_wrapV`): the
    Reorg-Subtype of `Env.FoldDeadRightStep.reorg`; `sim_inv` by
    `Env.RetargetFacts.simInvariantKept` (the outer frames are unchanged); the visible dead pins
    (nothing is visible below a dead borrow); the caller-frame facts (the variable payloads below the
    dead borrow are those of `C`); the carry and P3 (the outer frames are kept). It lowers
    `openMbCount` (`C` counted itself, a dead borrow counts nothing) and keeps `rlTrueCount` (the
    dead borrow's retained value `C` is counted). -/
theorem fold_pass_deadRightF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.FoldDeadRightStep D Δ Γ₀ Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hanc⟩ :=
    h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ,
    k, hk, P, f', hcur, hget, hQ, hrK, hwK, hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hrAll : Read root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hvar : PathElem.var ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  -- `sim_inv`: a retarget of the current frame
  have hres : root.ResKept out :=
    Write.resKept_of_kept hwAll hrAll fun r hr' => by simpa [Value.resFalseLoans] using hr'
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantKept hinv (Env.update_rest hget out) (fun _ => False)
      (fun π' _ _ _ _ _ _ hpi _ ho _ _ => absurd ho (by
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update, hpi]
        omega))
      (fun hi => absurd hi (by omega))
      (hllf := fun _ => by
        simpa [Env.consAnonList] using Env.LoansLanded.update_deadEnd_m10
          (by simpa [Env.consAnonList] using hinv.loansLanded) hget hwAll
          (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs)
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he))
          (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq]))
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) (Ω.update i out) := .base hl hwAll rfl
  have hdvp' := hdvp.write_noVisibleBelow hew
    (fun e S h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun hi => absurd hcur (by omega)) hvar
      fun R name v hx => by
        cases R with
        | nil => cases Read.det hx (.base rfl rfl)
        | cons e R' =>
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hx
            cases e with
            | bot =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                exact ⟨R', hcr⟩
            | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  have hlt : out.openMbCount < root.openMbCount := by
    have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
    have hbP : PathElem.bot ∉ P := hPf.var_bot_not_mem.2
    have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
    have h2 := hwP.openMbCount_add hrN hbP (Value.FoldedSpineAlong.noVml hPf)
    have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
    simp only [Value.openMbCount] at h1 h2
    omega
  have hrl : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
    have := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hrAll) hew
    simp only [Value.rlTrueCount] at this
    omega
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr⟩
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr,
    fun _ Z _ _ => (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hanc])).toZ Z,
    fun _ _ hP3 => hP3.of_outFrames_eq hout
      (Env.ChainSubTuD.of_perm (fun a => by rw [hhid]) fun q => by rw [hanc]),
    .single_move h0 (.cur hout)⟩,
    Env.openMbCount_update_lt hget hlt, hrl⟩

/-- **DEAD-RIGHT-F at depth in an outer frame is a step of the pass** (round m5b, approved
    proposal P-a), as the outer NORM of `fold_pass_norm`: the Reorg-Subtype of
    `Env.foldFieldRewrite_reorg` (any frame); `sim_inv` by `Env.RetargetFacts.simInvariantKept`
    as for a leaf step at depth (`Env.LeafStepAtDepthF.simInvariant_outer`): the borrows off the
    write path are kept, the crossed positions and those below the written node are the existing
    residue `Env.RetargetFacts.passCrossed_TODO` (generic in the written node), the written node is
    no live borrow (`Env.PassRowsAt.of_node`); `outer_revealed_covered` by the walk
    (`Env.OuterRevealedCovered.walk`) whose leaf is `stop` at the dead borrow (a forgettability
    source node with no hard initial lifetime), the nodes crossed above it having none
    (`Env.FoldDeadRightAt`'s P37 conjunct); P3D by `Env.P3D.envWrite_kill_tuD` (no folded spine
    enters a dead borrow, which is no loan; the hidden lifetimes and folds are `C`'s); the
    caller-frame carry is the hypothesis field `Env.FoldPassCrossOn.deadRight` at the own step
    `hown`. It lowers `openMbCount` and keeps `rlTrueCount`, as `fold_pass_deadRightF`. -/
theorem fold_pass_deadRightF_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (hout : Ω.curFrame.bindings.length ≤ i)
    (hown : Env.FoldPassOwnStep A Ω Ω') (h : Env.FoldDeadRightAt D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have h₀ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, rfl⟩ := h
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hanc⟩ :=
    Env.foldFieldRewrite_reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles hk hget hQ hrK hwK
      hwfK hP hrN hwP hleaf hxwf hxal (fun {R y} hr => by
        cases R with
        | nil =>
            cases Read.det hr (.base rfl rfl)
            exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
        | cons e R' =>
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
            cases e with
            | bot =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                exact .inr ⟨R', hcr⟩
            | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc)
      (fun _ => ⟨fun _ => trivial, fun hc => hc⟩) hre
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  have hrAll : Read root (Q ++ .field k :: P) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hres : root.ResKept out :=
    Write.resKept_of_kept hwAll hrAll fun r hr' => by simpa [Value.resFalseLoans] using hr'
  -- `outer_revealed_covered`: the walk stops at the dead borrow
  have hleafT : Nonempty {t : Value.WalkTree (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) //
      t.SpineGood []} :=
    ⟨⟨.stop (.inr ⟨.bot, _, rfl⟩) (by simp [Value.hardInitLfts]), fun P' y hcr _ => .inr
      ⟨[], by cases hcr; rfl⟩⟩⟩
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine hleafT P hP hrN hwP
  have horc : Env.OuterRevealedCovered D Δ Γ₀ (Ω.update i out) := by
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hhw hl hrK hctK hKc hwe t
      (fun P' y hcr hy _ a' ha' => ?_) (fun a => by rw [hhid]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a')
    · rw [hhard P' S y hS hy] at ha'
      exact absurd ha' (Finset.notMem_empty a')
  have hf := Env.RetargetFacts.updateAny hhw hget hb hhid hto' hin' hres horc
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) (Ω.update i out) := .base hl hwAll rfl
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantKept hinv (Env.update_rest hget out)
      (fun q => Env.PassCrossedAt (Q ++ .field k :: P) q ∨
        (true = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S))
      (Env.update_keptFrom_pass hget hwAll
        (fun q => true = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)
        fun e S _ _ _ _ _ _ hC _ => absurd ⟨rfl, e, S, rfl⟩ hC)
      (fun hi => Env.PassRowsAt.union Env.passCrossed_split
        (hf.passCrossed_TODO hinv hget hi hk hrK hwK hwP hre true).1
        (Env.PassRowsAt.of_node hew.read_written fun _ _ _ _ _ _ he => by cases he))
      (hllf := fun _ => by
        simpa [Env.consAnonList] using Env.LoansLanded.update_deadEnd_m10
          (by simpa [Env.consAnonList] using hinv.loansLanded) hget hwAll
          (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs)
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
            (fun _ _ _ _ _ he => by cases he))
          (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq]))
  -- the visible dead pins, the caller-frame facts
  have hewK : EnvWrite Ω ⟨i, Q⟩
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) (Ω.update i out) :=
    .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewK
    (fun e S h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hvar : PathElem.var ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll
      (fun _ hv => Call.Env.not_visiblePath_field (.base hl hrK) k P ⟨x, root, hget, hv⟩) hvar
      fun R name v hx => by
        cases R with
        | nil => cases Read.det hx (.base rfl rfl)
        | cons e R' =>
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hx
            cases e with
            | bot =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                exact ⟨R', hcr⟩
            | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  -- the measures
  have hlt : out.openMbCount < root.openMbCount := by
    have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
    have hbP : PathElem.bot ∉ P := hPf.var_bot_not_mem.2
    have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
    have h2 := hwP.openMbCount_add hrN hbP (Value.FoldedSpineAlong.noVml hPf)
    have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
    simp only [Value.openMbCount] at h1 h2
    omega
  have hrl : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
    have := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hrAll) hew
    simp only [Value.rlTrueCount] at this
    omega
  -- P3D: no folded spine enters a dead borrow
  have hP3 : ∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω → Env.P3D D L Φ (Ω.update i out) :=
    fun _ _ hp => hp.envWrite_kill_tuD hew
      (fun e he => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at he)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ he => by cases he)
      (Env.ChainSubTuD.iterate_of_envWrite (.base hl hrAll) hew (by simp [Value.hidden])
        (by simp [Value.folds]))
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr⟩
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr,
    fun _ _ hR hX => hX.deadRight i Ω _ hR hinv hown hout h₀, hP3,
    .single_move h0 (.deadRight h₀)⟩, Env.openMbCount_update_lt hget hlt, hrl⟩

end BorrowCheck.LLBCA

end
