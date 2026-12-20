module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLeafStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldRewrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapVShared
public import BorrowCheck.LLBCA.Proofs.Typing.StructAlongDeadRight
public import BorrowCheck.BC.Proofs.DeadRightAlongF
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynWrite367B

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
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.FoldDeadRightStep D Δ Γ₀ Ω Ω')
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hanc⟩ :=
    h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ,
    k, hk, P, f', hcur, hget, hQ, hrK, hwK, hP, hrN, hwP, -, -, -, -, -, rfl⟩ := h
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
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) (Ω.update i out) := .base hl hwAll rfl
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (show Env.CurHiddenPinned2V Γ₀ Ω by
          simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V).writeBlocker hew
        (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
        (fun a => by rw [hhid]) (fun p => by rw [hanc]))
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
    fun _ _ _ hL _ _ _ => (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hanc])).toX hL,
    .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩,
    Env.openMbCount_update_lt hget hlt, hrl⟩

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
  refine ⟨?_, ?_, ?_⟩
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
  · /- round m200B (plan K2): the kill-step rows of a kept borrow are the source's -/
    intro π' ℓ α₀ a τ_p_0 τ_p w' hpi hC hout hr _
    obtain ⟨p, q⟩ := π'
    change p = i at hpi
    subst hpi
    have hH : ∀ a, a ∈ (Ω.update p out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hf.hidden]
    have hok : Env.OuterProtKillForms D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
    have hvk : Env.FksViewKillProt D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
    exact ⟨fun hh hex hp hfz => hok.form_of_keptFrom_m193C hH hf.bindings.anchors_eq hleE hf.curLen
        hex hout hh hp hfz (key q ℓ α₀ (some a) τ_p_0 τ_p w' hC hr),
      fun hh hah haf => hvk.form_of_keptFrom_m193C hH hleE hf.curLen
        hout hh hah haf (key q ℓ α₀ (some a) τ_p_0 τ_p w' hC hr),
      fun ha hp hfz hne => (show Env.OuterProtKillFormsH_m281I D Δ Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH).form_of_keptFrom_m287A
        hH hf.bindings.anchors_eq hleE hf.curLen hout ha hp hfz hne
        (key q ℓ α₀ (some a) τ_p_0 τ_p w' hC hr)⟩

/-- Proof-only (round m306B, C-DRL (iii)): **the stored rows at the gate-failing crossings of an
    outer DEAD-RIGHT-F** from `Ω` to `Ω'` in the binding `i`, at every decomposition of the step:
    what `fold_pass_deadRightF_outer0_rows_m306B` reads of a guard. Given by the m172A guard
    (`Env.DrOuterGuard_m172A.rows_m306B`: no gate-failing crossing) and by the m176C guard
    (`Env.DrOuterGuard176_m306B.rows_m306B`: the gate-failing crossed borrows are frozen,
    `Env.crossGateRows_of_exposedGood_m176C`). -/
def Env.DrOuterRows_m306B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (f : Value) (P : PathElems) (f' : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
    Ω' = Ω.update i out → vs[k]? = some f → Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Write f P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) f' →
    Env.HiddenWf Γ Ω →
    Env.HiddenWf Γ Ω' →
    Env.PassRowsAt D Δ Γ Ω Ω' i (fun q =>
      ∃ P₁ R, P = P₁ ++ R ∧ R ≠ [] ∧ q = Q ++ .field k :: P₁ ∧
        ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁) ∧
    (∀ (P₁ : PathElems) (e : PathElem) (T' : PathElems) (ℓ' : LoanId) (α₀' a : Lifetime)
        (τ_p_0' τ_p' : BC.Ty) (w₁ w₂ : Value),
      P = P₁ ++ e :: T' → ¬ Env.DrCrossGoodAt_m22 D Δ Γ Ω root Q T n αs τs vs ηs k f' P₁ →
      Read f P₁ (.mutBorrow ℓ' α₀' (some a) τ_p_0' τ_p' w₁) →
      Read f' P₁ (.mutBorrow ℓ' α₀' (some a) τ_p_0' τ_p' w₂) →
      a ≠ α₀' → a ∈ Ω.hidden → a ∉ Env.prot Γ Ω →
      ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ .field k :: P₁⟩ a →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w₂ τ_p')

/-- The m172A guard gives the rows (no crossing fails the gate). -/
theorem Env.DrOuterGuard_m172A.rows_m306B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (hg : Env.DrOuterGuard_m172A D Δ Γ i Ω Ω') :
    Env.DrOuterRows_m306B D Δ Γ i Ω Ω' :=
  fun x root out Q T n αs θ₀ τs vs ηs φ k f P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c hget hrK hwK hΩ
    hf hrN hwP _ _ =>
  ⟨Env.crossGateRows_of_crossAllGood_m172A
    (hg x root out Q T n αs θ₀ τs vs ηs φ k f P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c hget hrK hwK
      hΩ hf hrN hwP),
    fun P₁ e T' _ _ _ _ _ _ _ hP hng _ _ _ _ _ _ =>
      absurd (hg x root out Q T n αs θ₀ τs vs ηs φ k f P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c
        hget hrK hwK hΩ hf hrN hwP P₁ (e :: T') hP (List.cons_ne_nil _ _)) hng⟩

/-- Proof-only (round m306B, C-DRL (iii) of `reports/bc3-wC-m296.md`): **the m176C guard of an
    outer DEAD-RIGHT-F** from `Ω` to `Ω'` in the binding `i`: at every decomposition of the step,
    every crossed borrow is exposed and is frozen or passes the m22 gate
    (`Env.CrossAllExposedGood_m176C`). At a reveal its frozen half follows from the stored
    `outer_unexposed` (an exposed live crossed borrow is no member, hence frozen) — which is why
    DR-F at the reveal comes first (`reports/bc3-wI-m299.md` cp. 4 (3)). -/
def Env.DrOuterGuard176_m306B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∀ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (f : Value) (P : PathElems) (f' : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) →
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
    Ω' = Ω.update i out → vs[k]? = some f → Read f P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Write f P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) f' →
    Env.CrossAllExposedGood_m176C D Δ Γ Ω root Q T n αs τs vs ηs k f' P

/-- The m176C guard gives the rows: a gate-failing crossed borrow is frozen
    (`Env.crossGateRows_of_exposedGood_m176C`). -/
theorem Env.DrOuterGuard176_m306B.rows_m306B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (hg : Env.DrOuterGuard176_m306B D Δ Γ i Ω Ω') :
    Env.DrOuterRows_m306B D Δ Γ i Ω Ω' := by
  intro x root out Q T n αs θ₀ τs vs ηs φ k f P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c hget hrK hwK hΩ
    hf hrN hwP hhw hhw'
  have hk : k < vs.length := (List.getElem?_eq_some_iff.mp hf).1
  have hfk : vs[k] = f := (List.getElem?_eq_some_iff.mp hf).2
  subst hfk hΩ
  have hG := hg x root out Q T n αs θ₀ τs vs ηs φ k vs[k] P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p τ'_c
    hget hrK hwK rfl hf hrN hwP
  refine ⟨Env.crossGateRows_of_exposedGood_m176C hget hk hrK hwK hrN hwP hG hhw', ?_⟩
  intro P₁ e T' ℓ' α₀' a τ_p_0' τ_p' w₁ _ hP hng hr₁ _ _ ha _ _
  rcases (hG P₁ (e :: T') hP (List.cons_ne_nil _ _)).2 with hgood | hfrz
  · exact absurd hgood hng
  · have hfa : a ∈ Γ.frozen := (hfrz vs[k] ℓ' α₀' (some a) τ_p_0' τ_p' w₁ hf hr₁).2 a rfl
    exact absurd
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha,
        BC.LftCtx.live_sub_lifetimes Γ a (Γ.frozenLive hfa)⟩)
      (by rw [hhw.2.1]; exact Finset.notMem_empty a)

/-- **DEAD-RIGHT-F at depth in an outer frame, at the relaxed P37** (round m301B; the part of
    `fold_pass_deadRightF_outer` that does not read the pass's own step): the Reorg-Subtype of
    `Env.foldFieldRewrite_reorg` (any frame); `sim_inv` by `Env.RetargetFacts.simInvariantKept`;
    `outer_revealed_covered` by the walk (`Env.OuterRevealedCovered.walk`) whose leaf is `stop` at
    the dead borrow, the nodes crossed above it having their hard initial lifetimes frozen or hidden
    on a forget-free path (`Env.FoldDeadRightAtFH_m301B`'s relaxed P37, exactly the walk's premise
    `hP37b`); the rest as `fold_pass_deadRightF_outer` (round m5b): the crossed positions at good
    headers under the guard `hg`, the positions below the written node kept from the dead borrow's
    old borrow, P3D, the visible dead pins, the caller-frame facts, the measures.
    Round m306B (C-DRL (iii)): stated over the stored rows at the gate-failing crossings
    (`Env.DrOuterRows_m306B`, the only use of the guard), which the m172A guard gives
    (`fold_pass_deadRightF_outer0_m301B`) and the m176C guard gives
    (`fold_pass_deadRightF_outer0_176_m306B`).
    Before round m301B (the strict statement): **DEAD-RIGHT-F at depth in an outer frame is a step
    of the pass** (round m5b, approved proposal P-a), as the outer NORM of `fold_pass_norm`: the Reorg-Subtype of
    `Env.foldFieldRewrite_reorg` (any frame); `sim_inv` by `Env.RetargetFacts.simInvariantKept`
    as for a leaf step at depth (`Env.LeafStepAtDepthF.simInvariant_outer`): the borrows off the
    write path are kept, the crossed positions are proved at good headers
    (`Env.passRowsCrossGood_m22`); round m172A: the step is GUARDED (`hg`,
    `Env.DrOuterGuard_m172A`: every crossed position passes the m22 gate, G1 of
    `reports/bc3-wC-m171.md`), so no gate-failing crossing is left (before: the deleted row
    `crossGate_m142D`); those
    below the written node are kept from the dead borrow's old borrow (`Env.passRowsBelowDead_m22b`),
    the written node is no live borrow (`Env.PassRowsAt.of_node`); `outer_revealed_covered` by the walk
    (`Env.OuterRevealedCovered.walk`) whose leaf is `stop` at the dead borrow (a forgettability
    source node with no hard initial lifetime), the nodes crossed above it having none
    (`Env.FoldDeadRightAt`'s P37 conjunct); P3D by `Env.P3D.envWrite_kill_tuD` (no folded spine
    enters a dead borrow, which is no loan; the hidden lifetimes and folds are `C`'s); the
    caller-frame carry is the hypothesis field `Env.FoldPassCrossOn.deadRight` at the own step
    `hown`. It lowers `openMbCount` and keeps `rlTrueCount`, as `fold_pass_deadRightF`. -/
theorem fold_pass_deadRightF_outer0_rows_m306B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.FoldDeadRightAtFH_m301B D Δ Γ₀ i Ω Ω')
    (hg : Env.DrOuterRows_m306B D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep0 D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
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
      (fun P' y hcr hy hff a' ha' => ?_) (fun a => by rw [hhid]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a')
    · exact hhard P' S y hS hy hff a' ha'
  have hf := Env.RetargetFacts.updateAny hhw hget hb hhid hto' hin' hres horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK)
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) (Ω.update i out) := .base hl hwAll rfl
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
  have hrows := hg x root out Q T n αs θ₀ τs vs ηs φ k vs[k] P f' ℓ α₀ α τ_p_0 τ_p w β τ'_p
    τ'_c hget hrK hwK rfl (List.getElem?_eq_getElem hk) hrN hwP hhw hf.hiddenWf
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantKept hinv (Env.update_rest hget out)
      (fun q => Env.PassCrossedAt (Q ++ .field k :: P) q ∨
        (true = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S))
      (Env.update_keptFrom_pass hget hwAll
        (fun q => true = true ∧ ∃ e S, q = (Q ++ .field k :: P) ++ e :: S)
        fun e S _ _ _ _ _ _ hC _ => absurd ⟨rfl, e, S, rfl⟩ hC)
      (fun hi => by
        /- round m22: the crossed borrows are the good-header ones (proved,
           `Env.passRowsCrossGood_m22`) and the gate-failing ones, none under the guard `hg`
           (round m172A; before, the deleted row `crossGate_m142D`);
           below the written node the source's (round m22b, `Env.passRowsBelowDead_m22b`), at it
           the node -/
        have hgood := Env.passRowsCrossGood_m22 hinv hf hget hk hrK hwK hrN hwP
          (hwff'.weak hD).toBCWF hre hTd
        have hbad := hrows.1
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
      /- round m200B (plan K2): the promise clause across the dead-right wrap, no row
         `Env.SimKitOpen.subtypeRetarget` -/
      (hplf := fun _ => (hinv.outerLanding_deadRightMB_m193C (EnvRead.append
          (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN))
        hew (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq])).2)
      /- round m203A (plan K3): F‴ₕ across the dead-right wrap, no row `Env.SimKitOpen.fksVA` -/
      (hfvf := fun _ => hinv.fksField_m203A hk hget hQ hrK hwK
        (Value.LoanSpineAlong.foldedSpine P hP) hrN hwP hf.hidden hf.bindings.anchors_eq
        (Value.MbFoldBack_m119D.dmbWrap_m119D.toK_m126D _)
        (fun _ P₁ e T' ℓ' α₀' a τ_p_0' τ_p' w₁ w₂ hPeq hr₁ hr₂ hne ha' hanp hex => by
          by_cases hgood : Env.DrCrossGoodAt_m22 D Δ Γ₀ Ω root Q T n αs τs vs ηs k f' P₁
          · obtain ⟨T_d, hT, hk'⟩ := hTd
            have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
              simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
            have hr₀' : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩
                (.mutBorrow ℓ' α₀' (some a) τ_p_0' τ_p' w₁) :=
              .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr₁))
            have hfold := hsrc _ ℓ' α₀' a τ_p_0' τ_p' w₁ hr₀'
              (Env.not_visiblePath_below_folded hget hrK (.field k) P₁) hne
              (.inr ⟨List.mem_toFinset.mpr ha', hanp, hex⟩)
            exact (hgood vs[k] ℓ' α₀' (some a) τ_p_0' τ_p' w₁ w₂ (List.getElem?_eq_getElem hk) hr₁ hr₂
              ((Env.hctx Γ₀ Ω).killOpt (some a)) (BC.Ctx.Le.kill_self _ _) hfold T_d hT hk').hasType
              hD (BC.Ctx.Le.kill_self _ _) (hwff'.weak hD).toBCWF (hre T_d hT hk') hr₂
          · exact hrows.2 P₁ e T' ℓ' α₀' a τ_p_0' τ_p' w₁ w₂ hPeq hgood hr₁ hr₂ hne ha' hanp hex))
      /- round m248B (R3 of `reports/bc3-wI-m238.md`): `outer_unexposed` across the dead-right
         wrap, a leaf write (a dead borrow is on no folded spine) -/
      (houf := fun _ => by
        simpa only [Env.consAnonList_nil] using
          (show Env.MembersUnexposed_m210C D Γ₀ Ω by
            simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).leaf_m248B hget
            (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)) hwAll
            (fun e Y hs => by
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at hs)
            (fun _ _ _ _ _ _ he => by cases he) (by simp [Value.HoldsLiveRes])
            (fun p => by rw [hf.bindings.anchors_eq]))
      /- round m354A: `outer_nf_syn` across the leaf write (`Env.OuterNFSyn_m349I.leaf_m354A`) -/
      (hnff := fun _ => by
        simpa only [Env.consAnonList_nil] using
          (show Env.OuterNFSyn_m349I Γ₀ Ω by
            simpa only [Env.consAnonList_nil] using hinv.outerNFSyn).leaf_m354A hget
          (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)) hwAll
          (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs)
          (Value.noSubjA_of_m402A rfl)
          (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [hf.bindings.anchors_eq]))
          (Env.chain_sub_of_iff_m354A (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq])))
      /- round m367B: `outer_mb_syn` across the same leaf write -/
      (hmbf := fun _ => by
        simpa only [Env.consAnonList_nil] using
          (show Env.OuterMbSyn_m353I Γ₀ Ω by
            simpa only [Env.consAnonList_nil] using hinv.outerMbSyn).leaf_m367B hget
          (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)) hwAll
          (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ he => by cases he)
          (Env.frz_sub_of_iff_m367B subset_rfl (fun p => by rw [hf.bindings.anchors_eq]))
          (Env.chain_sub_of_iff_m354A (fun a => by rw [hf.hidden]) (fun p => by rw [hf.bindings.anchors_eq])))
      (hpin2V := fun _ =>
        (show Env.CurHiddenPinned2V Γ₀ Ω by
          simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V).writeBlocker hew
          (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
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
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr⟩,
    Env.openMbCount_update_lt hget hlt, hrl⟩

/-- **The outer DR-F step under the m172A guard** (round m301B; round m306B: a corollary of
    `fold_pass_deadRightF_outer0_rows_m306B`, statement unchanged). -/
theorem fold_pass_deadRightF_outer0_m301B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.FoldDeadRightAtFH_m301B D Δ Γ₀ i Ω Ω')
    (hg : Env.DrOuterGuard_m172A D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep0 D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount :=
  fold_pass_deadRightF_outer0_rows_m306B hinv hdvp h hg.rows_m306B

/-- **C-DRL (iii): the outer DR-F step under the m176C guard** (round m306B; `reports/bc3-wC-m296.md`
    cp. 7 (c)): the reorganization, the whole `sim_inv` at the target, the view, the pins, the
    hidden lifetimes, the anchors and the caller-frame facts, with the crossed borrows exposed and
    frozen-or-gated (`Env.DrOuterGuard176_m306B`) instead of all gated; the stored rows at the
    gate-failing (frozen) crossings by `Env.crossGateRows_of_exposedGood_m176C`. -/
theorem fold_pass_deadRightF_outer0_176_m306B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.FoldDeadRightAtFH_m301B D Δ Γ₀ i Ω Ω')
    (hg : Env.DrOuterGuard176_m306B D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep0 D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount :=
  fold_pass_deadRightF_outer0_rows_m306B hinv hdvp h hg.rows_m306B

end BorrowCheck.LLBCA

end
