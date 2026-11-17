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
        simpa [Env.consAnonList] using Env.LoansLandedOuter.update_deadEnd_m98I
          (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwAll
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

/-! ### P-WRAP-C: the DEAD-RIGHT-F selection before a hide (round m59) -/

/-- The BC image of a path is taken element-wise (round m59). -/
theorem PathElems.toBCS_append_m59D :
    ∀ (P R : PathElems), PathElems.toBCS (P ++ R) = PathElems.toBCS P ++ PathElems.toBCS R
  | [], _ => rfl
  | e :: P, R => by
      cases e with
      | field i => simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m59D P R]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_m59D P R]

/-- **One step of P-WRAP-C** (round m59, `reports/bc3-atk-wrapc.md` §2.1, adopted): when the
    completion clause `Env.DeadRightDone_m59D` fails, the selected borrow's field typing crosses a
    Dead-Right-only borrow on a structural path of a current-frame folded field, and
    DEAD-RIGHT-F rewrites the first such crossing (`Env.FoldDeadRightStep.of_deadRightAlong`):
    a step of the pass (`fold_pass_deadRightF`) lowering `openMbCount`, keeping `rlTrueCount` and
    the outer frames. -/
theorem deadRight_step_m59D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A H : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (hnd : ¬ Env.DeadRightDone_m59D D Δ Γ₀ H Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.outFrames = Ω.outFrames := by
  simp only [Env.DeadRightDone_m59D, not_forall, not_not] at hnd
  obtain ⟨i, x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w, T_d,
    hk', hcur, hget, hQ, hrK, hP, hrC, hT, -, hdr⟩ := hnd
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hP' : vs[k].StructAlong (P ++ [.deref]) :=
    Value.StructAlong.append hrC hP (show w.StructAlong [] from trivial)
  obtain ⟨out, hstep⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget hQ hrK hk hP'
    hT hk' (by rw [PathElems.toBCS_append_m59D]; exact hdr)
  obtain ⟨h1, h2, h3⟩ := fold_pass_deadRightF hinv hdvp hstep
  exact ⟨_, h1, h2, h3, Env.outFrames_update_of_lt Ω i out hcur⟩

/-- **The stand-alone P-WRAP-C pass** (round m59), for a hide with no fold pass
    (Reorg-Forget-MutableBorrow): DEAD-RIGHT-F steps (`deadRight_step_m59D`) until the
    completion clause `Env.DeadRightDone_m59D` holds, by induction on `openMbCount`. Every step is
    a step of the pass in the current frame (the outer frames are kept). -/
theorem deadRight_pass_m59D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (A H : Lifetime → Prop) :
    ∀ (n : Nat) (Ω : Env), Ω.openMbCount = n → Env.SimInvariant D Δ Γ₀ [] Ω →
      Env.DeadVisiblePinnedP A Ω →
      ∃ Ω₁, Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧ Ω₁.outFrames = Ω.outFrames ∧
        Env.DeadRightDone_m59D D Δ Γ₀ H Ω₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hn hinv hdvp
  by_cases hdone : Env.DeadRightDone_m59D D Δ Γ₀ H Ω
  · exact ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
      fun _ _ _ _ => Env.FoldPassCarryZ.refl Ω, fun _ _ h => h, .refl⟩, rfl, hdone⟩
  · obtain ⟨Ω', hstep, hlt, -, hout⟩ := deadRight_step_m59D hinv hdvp hdone
    obtain ⟨Ω₁, hstep₁, hout₁, hdone₁⟩ :=
      ih _ (hn ▸ hlt) Ω' rfl hstep.2.1 hstep.2.2.2.1
    exact ⟨Ω₁, hstep.trans hstep₁, hout₁.trans hout, hdone₁⟩

/-- **The outer-class rows at the good crossings of an outer DEAD-RIGHT-F step** (round m22): a
    borrow crossed strictly above the written node, above the folded value `K` keeps its content's
    BC view (`K` is a content container), and inside `K`'s field, where the good-header gate holds,
    its new content is typed wherever the old one is (`Value.DrCrossGood_m19w3.hasType`); the rows
    of the old content are the source's (`RetargetedBindings.outerClass_of_keptFrom1`,
    `Env.OuterProtForms.form_of_keptFrom`, with `Env.KeptFrom` off the write path). -/
theorem Env.passRowsCrossGood_m22 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hf : Env.RetargetFacts D Δ Γ Ω (Ω.update i out))
    (hget : Ω.bindings[i]? = some (.named x, root)) {Q P : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {f' x₀ old : Value}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out)
    (hrN : Read vs[k] P old) (hwP : Write vs[k] P x₀ f')
    (hwf' : f'.toBC.WellFormed D Δ.toBC)
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
      k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
      (Env.PassCrossedAt (Q ++ .field k :: P) q ∧ q ≠ Q ++ .field k :: P) ∧
        ¬ ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
          ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁) := by
  have hD : D.WellFormed := by
    have h : Env.WellFormedAndLive D Δ Γ (Env.consAnonList [] Ω) := hinv.core.wellFormedAndLive
    exact h.declsWf
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hkc : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: P) old := hrK.append (.fieldAdt rfl hkc rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) x₀ out :=
    Write.append hrK (.fieldAdt rfl hkc rfl rfl hwP) hwK
  have hrev := Write.reverse_tuD hwAll hrAll
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ x₀ (Ω.update i out) := .base hl hwAll rfl
  have hb := Env.update_sameBinder hget out
  have hctxE : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := hf.bindings.hctx_eq
  have hleE : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ (Ω.update i out)) := by
    rw [hctxE]
    exact BC.Ctx.Le.refl _
  have hlu : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hrK' : Read out Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    hwK.readback
  have hkc' : (vs.set k f')[k]? = some f' := List.getElem?_set_self hk
  /- the common part: a crossed borrow of the target, the source's at the same position, and the
     transfer of its content's typings -/
  have key : ∀ (q : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value),
      ((Env.PassCrossedAt (Q ++ .field k :: P) q ∧ q ≠ Q ++ .field k :: P) ∧
        ¬ ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
          ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁) →
      Read out q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ∃ w, EnvRead Ω ⟨i, q⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G → HasType D Δ G ∅ w τ_p →
          HasType D Δ G ∅ w' τ_p := by
    intro q ℓ α₀ α τ_p_0 τ_p w' ⟨⟨⟨S, hS⟩, hne⟩, hgood⟩ hrq
    have hnot : ¬ (Q ++ .field k :: P) <+: q := fun ⟨Z, hZ⟩ => hne (by
      have h1 := congrArg List.length hZ
      have h2 := congrArg List.length hS
      simp only [List.length_append] at h1 h2
      have hZ0 : Z = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hZ0
      simpa using hZ.symm)
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrq hnot
    obtain ⟨w, rfl⟩ : ∃ w, n' = .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨w', rfl⟩
      · exact Write.mutBorrow_fwd_tuD hwZ hZ
    refine ⟨w, .base hl hrn', fun G hG hold => ?_⟩
    -- inside the field `k`, or above the folded value
    by_cases hin : ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁
    · obtain ⟨P₁, R, hPR, hR, rfl⟩ := hin
      have hgate : Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁ :=
        Classical.byContradiction fun hng => hgood ⟨P₁, R, hPR, hR, rfl, hng⟩
      have hr₁ : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        have h₁ := Read.down_m18 hrK hrn'
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h₁
        simp only [Value.childAt, hkc, Option.some.injEq] at hc
        subst hc
        exact hcr
      have hr₂ : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
        have h₁ := Read.down_m18 hrK' hrq
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h₁
        simp only [Value.childAt, hkc', Option.some.injEq] at hc
        subst hc
        exact hcr
      obtain ⟨T_d, hT, hk'⟩ := hTd
      exact (hgate vs[k] ℓ α₀ α τ_p_0 τ_p w w' hkc hr₁ hr₂ G hG hold T_d hT hk').hasType hD hG
        hwf' (hre T_d hT hk') hr₂
    · -- above the folded value: the content's view is kept
      have hqQ : q <+: Q := by
        obtain ⟨S', hS'⟩ : q <+: Q ++ .field k :: P := ⟨S, hS.symm⟩
        rcases List.prefix_or_prefix_of_prefix ⟨S, hS.symm⟩ (List.prefix_append Q (.field k :: P))
          with h₁ | ⟨Z, hZ⟩
        · exact h₁
        · exfalso
          cases Z with
          | nil =>
              simp only [List.append_nil] at hZ
              subst hZ
              cases Read.det hrq hrK'
          | cons e Z =>
              have h₂ : Q ++ e :: Z <+: Q ++ .field k :: P := ⟨S', by rw [hZ]; exact hS'⟩
              obtain ⟨rfl, hZP⟩ := List.cons_prefix_cons.mp ((List.prefix_append_right_inj Q).mp h₂)
              obtain ⟨R, hR⟩ := hZP
              refine hin ⟨Z, R, hR.symm, fun hR0 => ?_, hZ.symm⟩
              subst hR0
              simp only [List.append_nil] at hR
              subst hR
              exact hne hZ.symm
      obtain ⟨Z, rfl⟩ := hqQ
      cases Z with
      | nil =>
          rw [List.append_nil] at hrK'
          cases Read.det hrq hrK'
      | cons e Z =>
      have hwe : Write root (q ++ e :: Z ++ [.field k]) f' out :=
        Write.append hrK (.fieldAdt rfl hkc rfl rfl (.base rfl rfl)) hwK
      obtain ⟨n₁, out₁, hr₁, hw₁, hw₂⟩ := Write.split (by simpa [List.append_assoc] using hwe)
      obtain rfl := Read.det hr₁ hrn'
      obtain rfl := Read.det hw₂.readback hrq
      have hrKq : Read (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: Z)
          (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := Read.down_m18 hrn' hrK
      have hto := Write.toBC_through hw₁ hrKq (by simp [Value.IsContentContainer])
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at hto
      unfold HasType at hold ⊢
      rw [hto.2.2]
      exact hold
  constructor
  · intro π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv hα₀ _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ α τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (fun e S he => by
        have h₁ := congrArg Path.projs he
        change q = (Q ++ .field k :: P) ++ e :: S at h₁
        exact hC.1.2 (by
          obtain ⟨⟨S', hS'⟩, -⟩ := hC.1
          have h₂ := congrArg List.length h₁
          have h₃ := congrArg List.length hS'
          simp only [List.length_append, List.length_cons] at h₂ h₃
          omega)) hb hrw hnv
    have hrows := RetargetedBindings.outerClass_of_keptFrom1 (w' := w) hf.bindings hinv
      hf.curLen hout hα₀ hkept
    rw [hctxE] at hrows ⊢
    refine ⟨fun hfr hex => ⟨fun h' => htr _ (BC.Ctx.Le.refl _) ((hrows.1 hfr hex).1 h'),
      fun h' => htr _ (BC.Ctx.Le.kill_self _ _) ((hrows.1 hfr hex).2 h')⟩,
      fun a ha hfr => htr _ (BC.Ctx.Le.kill_self _ _) (hrows.2 a ha hfr)⟩
  · intro π' ℓ α₀ τ_p_0 τ_p w' hpi hC hout hr hnv hex hh hp hfz _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrq : Read out q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          rw [hlu] at hl'
          cases hl'
          exact hrd
    obtain ⟨w, hrw, htr⟩ := key q ℓ α₀ none τ_p_0 τ_p w' hC hrq
    have hkept : Env.KeptFrom Ω (Ω.update p out) ⟨p, q⟩ ⟨ℓ, α₀, none, τ_p_0, τ_p, w.toBC⟩ :=
      EnvWrite.keptFrom_off hew (fun e S he => by
        have h₁ := congrArg Path.projs he
        change q = (Q ++ .field k :: P) ++ e :: S at h₁
        exact hC.1.2 (by
          obtain ⟨⟨S', hS'⟩, -⟩ := hC.1
          have h₂ := congrArg List.length h₁
          have h₃ := congrArg List.length hS'
          simp only [List.length_append, List.length_cons] at h₂ h₃
          omega)) hb hrw hnv
    have hop : Env.OuterProtForms D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtForms
    have hform := hop.form_of_keptFrom (w' := w) (fun a ha => hf.hidden ▸ ha)
      hf.bindings.anchors_eq hleE hf.curLen hex hout hh hp hfz hkept
    rw [hctxE] at hform ⊢
    exact htr _ (BC.Ctx.Le.refl _) hform

/-- Below a dead borrow written at `π` over its old borrow `c`, the folded ancestors hiding a
    lifetime are the source's one `⊥` shallower (round m22b; DEAD-RIGHT's analogue of
    `Call.EnvWrite.insideFoldedHiding_insertBot`). -/
theorem EnvWrite.insideFoldedHiding_insertDead_m22b {E E' : Env} {π : Path} {c : Value}
    {β : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty} (hr : EnvRead E π c)
    (hw : EnvWrite E π (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some c)) E') {T' : PathElems}
    {a : Lifetime} (hi : E.InsideFoldedHiding (π ++ T') a) :
    E'.InsideFoldedHiding (π ++ (PathElem.bot :: T')) a := by
  have hne : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := fun e S h => by
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
    have := congrArg List.length h'
    simp at this
  rcases hi.append_cases hr with hi | ⟨a', e, S, r, rfl, hra, hf⟩
  · exact ((hw.insideFoldedHiding_iff π hne).mpr hi).append _
  · have h₀ := Env.InsideFoldedHiding.of_read hw.read_written (a := PathElem.bot :: a') (e := e)
      (S := S) (Read.cons_iff.mpr ⟨c, rfl, hra⟩) hf
    simpa using h₀

/-- Below a dead borrow written at `π`, no position is inside a folded value not hiding a
    lifetime: the dead borrow has no child visible up to folded values (round m22b). -/
theorem EnvWrite.not_insideFoldedNotHiding_insertDead_m22b {E E' : Env} {π : Path} {c : Value}
    {β : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty}
    (hw : EnvWrite E π (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some c)) E') (T' : PathElems)
    (a : Lifetime) : ¬ E'.InsideFoldedNotHiding (π ++ (PathElem.bot :: T')) a := by
  intro hi
  obtain ⟨x, v, hv, hvis⟩ := hi.visiblePathUpToFolded
  obtain ⟨hl, hrd⟩ := hw.read_written
  change E'.bindings[π.pos]? = _ at hv
  have hl' : E'.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  change v.VisibleAlongUpToFolded (π.projs ++ PathElem.bot :: T') at hvis
  have h' := ((Read.visibleAlongUpToFolded_append hrd _).mp hvis).2
  simp [Value.VisibleAlongUpToFolded] at h'

/-- **The outer-class rows strictly below the node of an outer DEAD-RIGHT-F step** (round m22b):
    the only child of the dead borrow `DMB(β, …, some c)` written at `Pw` is its old borrow `c`
    (at `.bot`), so a borrow of the target strictly below `Pw` is the source's one `⊥` shallower,
    with the same content, kept (`Env.KeptFrom`: invisible below the folded value, its hiding
    folded ancestors kept, inside no folded value not hiding a lifetime); its rows are the
    source's (`RetargetedBindings.outerClass_of_keptFrom1`, `Env.OuterProtForms.form_of_keptFrom`). -/
theorem Env.passRowsBelowDead_m22b {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hf : Env.RetargetFacts D Δ Γ Ω (Ω.update i out))
    (hget : Ω.bindings[i]? = some (.named x, root)) {Q P : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {c : Value} {β : Option Lifetime}
    {τ₁ τ₂ τ₃ τ₄ : BC.Ty}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hr₀ : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ c)
    (hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.deadMutBorrow β τ₁ τ₂ τ₃ τ₄ (some c))
      (Ω.update i out)) :
    Env.PassRowsAt D Δ Γ Ω (Ω.update i out) i (fun q =>
      ∃ e S, q = (Q ++ .field k :: P) ++ e :: S) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hb := Env.update_sameBinder hget out
  have hctxE : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := hf.bindings.hctx_eq
  have hleE : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ (Ω.update i out)) := by
    rw [hctxE]
    exact BC.Ctx.Le.refl _
  /- a borrow strictly below the dead borrow is kept from the source's one `⊥` shallower -/
  have key : ∀ (q : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w' : Value), (∃ e S, q = (Q ++ .field k :: P) ++ e :: S) →
      EnvRead (Ω.update i out) ⟨i, q⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      Env.KeptFrom Ω (Ω.update i out) ⟨i, q⟩ ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ := by
    rintro q ℓ α₀ α τ_p_0 τ_p w' ⟨e, S, rfl⟩ hr
    obtain ⟨u, hu, hus⟩ := EnvRead.split hr
    obtain rfl := EnvRead.det hu hew.read_written
    obtain ⟨c', hc', hc'S⟩ := Read.cons_iff.mp hus
    cases e with
    | bot =>
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        have hsrc : EnvRead Ω ((⟨i, Q ++ .field k :: P⟩ : Path) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') :=
          EnvRead.append hr₀ hc'S
        have hinvis : ¬ Ω.VisiblePath ((⟨i, Q ++ .field k :: P⟩ : Path) ++ S) := by
          have h := Call.Env.not_visiblePath_field (.base hl hrK) k (P ++ S)
          have he : ((⟨i, Q ++ .field k :: P⟩ : Path) ++ S) = ⟨i, Q ++ .field k :: (P ++ S)⟩ := by
            change (⟨i, (Q ++ .field k :: P) ++ S⟩ : Path) = _
            simp [List.append_assoc]
          rw [he]
          exact h
        exact Env.KeptFrom.of_env (π₀ := (⟨i, Q ++ .field k :: P⟩ : Path) ++ S) rfl hb hsrc hinvis rfl
          (fun _ h => EnvWrite.insideFoldedHiding_insertDead_m22b hr₀ hew h)
          (fun h => absurd h (EnvWrite.not_insideFoldedNotHiding_insertDead_m22b hew S α₀))
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc'
  constructor
  · intro π' ℓ α₀ α τ_p_0 τ_p w' hpi hC hout hr hnv hα₀ _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hrows := RetargetedBindings.outerClass_of_keptFrom1 hf.bindings hinv hf.curLen hout hα₀
      (key q ℓ α₀ α τ_p_0 τ_p w' hC hr)
    exact hrows
  · intro π' ℓ α₀ τ_p_0 τ_p w' hpi hC hout hr hnv hex hh hp hfz _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hop : Env.OuterProtForms D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtForms
    exact hop.form_of_keptFrom (fun a ha => hf.hidden ▸ ha) hf.bindings.anchors_eq hleE hf.curLen
      hex hout hh hp hfz (key q ℓ α₀ none τ_p_0 τ_p w' hC hr)

/-- **DEAD-RIGHT-F at depth in an outer frame is a step of the pass** (round m5b, approved
    proposal P-a), as the outer NORM of `fold_pass_norm`: the Reorg-Subtype of
    `Env.foldFieldRewrite_reorg` (any frame); `sim_inv` by `Env.RetargetFacts.simInvariantKept`
    as for a leaf step at depth (`Env.LeafStepAtDepthF.simInvariant_outer`): the borrows off the
    write path are kept, the crossed positions are proved at good headers
    (`Env.passRowsCrossGood_m22`) and the residue `Env.FoldPassOpen.drCrossBad` at bad ones, those
    below the written node are kept from the dead borrow's old borrow (`Env.passRowsBelowDead_m22b`),
    the written node is no live borrow (`Env.PassRowsAt.of_node`); `outer_revealed_covered` by the walk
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
      (fun hi => by
        /- round m22: the crossed borrows are the good-header ones (proved,
           `Env.passRowsCrossGood_m22`) and the bad-header ones (`Env.FoldPassOpen.drCrossBad`);
           below the written node the source's (round m22b, `Env.passRowsBelowDead_m22b`), at it
           the node -/
        have hD : D.WellFormed := hwf.declsWf
        have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
          EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
            (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
        have hHLf : vs[k].HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
          (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrf.hidden_subset η hη))
        obtain ⟨hwff, -⟩ := hwfK.foldedField hk
        have hsubf : Subtype D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q)
            vs[k].loanSet vs[k] f' :=
          Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true) hwff hrN hwP
            subset_rfl fun Λ'' _ => hleaf Λ''
        have hwff' : f'.WellFormed D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) :=
          hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hxwf
        have hTd : ∃ T_d, D.HasTypeDecl T T_d ∧
            k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
          obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK
          simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
          exact ⟨T_d, hT, hlen ▸ hk⟩
        have hgood := Env.passRowsCrossGood_m22 hinv hf hget hk hrK hwK hrN hwP
          (hwff'.weak hD).toBCWF hre hTd
        have hbad : Env.PassRowsAt D Δ Γ₀ Ω (Ω.update i out) i (fun q =>
            ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
              ¬ Env.DrCrossGoodAt_m22 D Δ Γ₀ Ω root Q T n αs τs vs ηs k f' P₁) :=
          Env.PassRowsAt.union (fun q ⟨P₁, R, hPR, hR, hq, hng⟩ => by
            by_cases hbh : Env.DrCrossBadHeader_m54C D Δ Γ₀ Ω vs ηs T n αs τs k f' P₁
            · exact .inl ⟨P₁, R, hPR, hR, hq, hng, hbh⟩
            · exact .inr ⟨P₁, R, hPR, hR, hq, hng, hbh⟩)
          (Env.FoldPassOpen.residue_TODO (.drCrossBad hf hinv hget hi hk hrK hwK hwP))
          (Env.FoldPassOpen.residue_TODO (.drCrossOther hf hinv hget hi hk hrK hwK hwP))
        have hbelow := Env.passRowsBelowDead_m22b (D := D) (Δ := Δ) hinv hf hget hrK
          (EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
            (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)) hew
        have hnode := Env.PassRowsAt.of_node (D := D) (Δ := Δ) (Γ := Γ₀) (Ω := Ω) hew.read_written
          fun _ _ _ _ _ _ he => by cases he
        refine Env.PassRowsAt.union (fun q hq => ?_) (Env.PassRowsAt.union (fun q h => h) hgood hbad)
          (Env.PassRowsAt.union (fun q h => h) hbelow hnode)
        by_cases hqw : q = Q ++ .field k :: P
        · exact .inr (.inr hqw)
        rcases hq with hc | hb'
        · by_cases hB : ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
              ¬ Env.DrCrossGoodAt_m22 D Δ Γ₀ Ω root Q T n αs τs vs ηs k f' P₁
          · exact .inl (.inr hB)
          · exact .inl (.inl ⟨⟨hc, hqw⟩, hB⟩)
        · exact .inr (.inl hb'.2))
      (hllf := fun _ => by
        simpa [Env.consAnonList] using Env.LoansLandedOuter.update_deadEnd_m98I
          (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwAll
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
