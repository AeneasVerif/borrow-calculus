module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldAnchorPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldRelax
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassInvisible
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassLoanSpine
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassWAcc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNormLoan
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapVLoan
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadImage
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath

/-!
# The fold's pin pass: the residual steps, one step, and the pass

`reports/bc3-hcs-design-v17.md` §3.0–§3.2, R27.13 §1 item 2 (KI-d). Split off `FoldPass.lean` so that
the pass's steps can read `hval` (`Env.FoldHval`, the BC state of the actual Reorg-Fold) and the
anchor-path lemma (`FoldAnchorPath.lean`), which import `FoldPass.lean`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The pass measure: `(Env.rlTrueCount, Env.openMbCount)`, lexicographic

`reports/bc3-inv-rlrec.md` §6.1, R27.14. PIN and WRAP decrease `openMbCount`; NORM keeps it and is
followed by a PIN; P-DEMOTE decreases the number of reserved loans with a current
(`Env.rlTrueCount`, `EndLifetimes/WalkMeasure.lean`) and keeps `openMbCount`; P-RELAX keeps both
and is taken only together with the P-DEMOTE or NORM it enables, so a separate unrelaxed-header
count is not needed. -/

/-- PIN, WRAP and NORM keep the reserved loans with a current. -/
theorem Env.RlKept.rl_eq {Ω Ω' : Env} (h : Env.RlKept Ω Ω') :
    Ω'.rlTrueCount = Ω.rlTrueCount := by
  obtain ⟨π, u, u', hr, hw, hs⟩ := h
  have he := EnvWrite.rlTrueCount_add hr hw
  rcases hs with ⟨τ, rfl⟩ | ⟨ℓ, α₀, α, α', τ0, τp, w, rfl, rfl⟩ | ⟨ℓ, α₀, τ0, τp, w, rfl, rfl⟩
  · simp only [Value.rlTrueCount] at he
    omega
  · simp only [Value.rlTrueCount] at he
    omega
  · simp only [Value.rlTrueCount] at he
    omega

/-- **P-DEMOTE (P37 guarded) strictly decreases the count** (as
    `Env.DemoteStepAtDepthF.rlTrueCount_lt`). -/
theorem Env.DemoteStepAtDepthFG.rlTrueCount_lt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.DemoteStepAtDepthFG D Δ Γ i Ω Ω') :
    Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrP, hwP, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hf := Write.rlTrueCount_add hwP hrP
  simp only [Value.rlTrueCount] at hf
  have hroot := Write.rlTrueCount_add hwK hrK
  have hs := Values.rlTrueCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.rlTrueCount] at hroot
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
  omega

/-- P-RELAX keeps the open mutable borrows. -/
theorem Env.RelaxStepAtDepthF.openMbCount_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.RelaxStepAtDepthF D Δ Γ i Ω Ω') :
    Ω'.openMbCount = Ω.openMbCount := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, hQ, hrK, hwK, -, hP, hrP, hwP, -, -, -, -, -, -, -,
    rfl⟩ := h
  have hKs : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnm : PathElem.bot ∉ Q ++ .field k :: P := fun hb =>
    (List.mem_append.mp hb).elim hQ.var_bot_not_mem.2 hKs.var_bot_not_mem.2
  have hrA : Read root (Q ++ .field k :: P) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrP)
  have hwA : Write root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have h1 := hwA.openMbCount_add hrA hnm
    ((Value.FoldedSpineAlong.noVml hQ).append hrK (Value.FoldedSpineAlong.noVml hKs))
  simp only [Value.openMbCount] at h1
  exact Env.openMbCount_update_eq hget (by omega)

/-- Proof-only: **progress of a residual step**: fewer reserved loans with a current; or as many,
    and fewer open mutable borrows; or as many of both, with the pass's borrow at `π_b` now dead,
    invisible and pinnable (the following PIN removes it). -/
def Env.PassProgress (Ω Ω_n : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 : BC.Ty) :
    Prop :=
  Ω_n.rlTrueCount < Ω.rlTrueCount ∨ (Ω_n.rlTrueCount = Ω.rlTrueCount ∧
    (Ω_n.openMbCount < Ω.openMbCount ∨ (Ω_n.openMbCount = Ω.openMbCount ∧ ∃ τ_p' w',
      EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧
      ¬ Ω_n.VisiblePath π_b ∧ Ω_n.PinnablePath α₀ π_b)))

/-- **#15 (b′-deep): the chain of invisible folds, relaxed outermost first, then NORM**. By
    induction on `Env.FoldChainFP`: at a `step`, P-RELAX of the next fold's header to the instance
    of the current field type (`fold_pass_relax_level`), which keeps the pass's borrow, makes the
    new header's field type the next level's `τ`, keeps the index safe, and every lifetime of the
    new field type is a lifetime of `τ` or an existential of the fold (not bad); at the `leaf`,
    the field type has a mutable borrow at a safe region, at a safe index: NORM applies
    (`Value.normReadyAlong_of_normOK`). The relaxations keep both pass counts. -/
theorem fold_pass_chain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Θ : BC.LftCtx} {π_b : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hA : A α₀) :
    ∀ {Α : BC.LftSet} {f : Value} {τ : BC.Ty} {rest : PathElems},
      Env.FoldChainFP D Δ Θ Α f τ rest →
      ∀ {Ω : Env} {x : String} {root : Value} {P : PathElems} {T : String} {n : Nat}
        {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
        {ηs : List Lifetime} {φ : Bool} {k : Nat} {T_d : BC.TypeDecl},
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω → Env.DeadVisiblePinnedP A Ω →
      (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ¬ Ω.ProtAfterHide Γ γs α₀ → Env.hctx (hideBase Γ γs) Ω = Θ →
      π_b.pos < Ω.curFrame.bindings.length →
      Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b → π_b.projs = P ++ .field k :: rest →
      Read root P (.adt T n false (some (αs, θ)) τs vs ηs none φ) → vs[k]? = some f →
      D.HasTypeDecl T T_d → ∀ (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = τ →
      Value.alphaAt Θ ∅ root P = Α → BC.NormIdxOK Θ a Α →
      (∀ y ∈ τ.lifetimes, ¬ BC.NormBad Θ a (some y)) →
      ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        Ω₁.rlTrueCount = Ω.rlTrueCount ∧ Ω₁.openMbCount = Ω.openMbCount ∧
        ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
          Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
          ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
          (root₁.NormReadyAlong D Δ (Env.hctx (hideBase Γ γs) Ω₁)
            (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
              a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
            ∃ Ω₂, Env.FoldDeadRightStep D Δ (hideBase Γ γs) Ω₁ Ω₂) := by
  intro Α f τ rest hch
  induction hch with
  | @leaf Α f τ Q β τ'_p τ'_c hQ hst =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hdvp _ _ _ hΘ hcur hget hrr hpa hpin hP hK
        hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      refine ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
        fun _ _ _ _ => Env.FoldPassCarryZ.refl Ω, fun _ _ h => h, .refl⟩, rfl, rfl, x, root, hget,
        hrr, hpa, ?_, hpin, ?_⟩
      · have h := Call.Env.not_visiblePath_field (E := Ω) (p := π_b.pos) (Q := P)
          (.base hl hK) k Q
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP
        subst hP
        exact h
      · refine (Value.normReadyAlong_of_normOK hwf.declsWf
          (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hpa hrr hP hK hf hQ hΑ
          fun T_d' hT' hk' => ?_).imp id fun ⟨hQd, T_d', hT', hk', hdr⟩ => ?_
        rotate_left
        · obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
          have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
          have hpa₀ := hpa
          rw [hP] at hpa₀
          rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hdr
          obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget
            (Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)) hK hkv hQd hT'
            hk' hdr
          exact ⟨_, hdrs⟩
        cases hT'.unique hT
        refine ⟨β, τ'_p, τ'_c, hst, fun y hy => ?_⟩
        subst hy
        refine hτok y (hst.lifetimes_subset ?_)
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
  | @stepRT Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f₁ hR hK₁ hf₁ hst' hnos hQ hst =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hdvp hAh hAr hnp hΘ hcur hget hrr hpa hpin
        hP hK hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      obtain ⟨Ω₂, out, hstep, hrl, hmb, hΘ₂, hcur₂, hget₂, hrr₂, hpa₂, hpin₂, hrK₂, hΑ₂⟩ :=
        fold_pass_retype_level (A := A) hinv hdvp hcur hget hrr hpa hpin hP hK hkv hR hK₁ hT hk
          hst' hnos hτok hΑ
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: Q := by simp [hP]
      -- the field type of the relaxed fold names no bad lifetime
      have hrK : Read root (P ++ .field k :: R) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
        hwf.toWellFormed.view_le_init (.base hl hrr)
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₁', θ₁)) τs₁' vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) :=
        fun y hy => hτok y (hst'.lifetimes_subset hy)
      have hwf₂ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₂ := by
        have hc : Env.consAnonList [] Ω₂ = Ω₂ := by simp [Env.consAnonList]
        exact hc ▸ hstep.2.1.core.wellFormedAndLive
      have hl₂ : Ω₂.lookup π_b.pos = some out := by simp [Env.lookup, hget₂]
      refine ⟨Ω₂, hstep, hrl, hmb, x, out, hget₂, hrr₂, hpa₂, ?_, hpin₂, ?_⟩
      · have h := Call.Env.not_visiblePath_field (E := Ω₂) (p := π_b.pos) (Q := P ++ .field k :: R)
          (.base hl₂ hrK₂) k₁ Q
        obtain ⟨pos, projs⟩ := π_b
        simp only at hP₁
        subst hP₁
        exact h
      · have hwr := hwf₂.bindingsWf _ (List.mem_of_getElem? hget₂)
        rw [hΘ₂] at hwr ⊢
        refine (Value.normReadyAlong_of_normOK hwf₂.declsWf hwr hpa₂ hrr₂ hP₁ hrK₂ hf₁ hQ hΑ₂
          fun T_d' hT' hk' => ?_).imp id fun ⟨hQd, T_d', hT', hk', hdr⟩ => ?_
        rotate_left
        · obtain ⟨hkv₁, rfl⟩ := List.getElem?_eq_some_iff.mp hf₁
          have hhw₂ : Env.HiddenWf (hideBase Γ γs) Ω₂ := by
            have hc : Env.consAnonList [] Ω₂ = Ω₂ := by simp [Env.consAnonList]
            exact hc ▸ hstep.2.1.hiddenWf
          have hpa₂' := hpa₂
          rw [hP₁] at hpa₂'
          rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl), ← hΘ₂] at hdr
          obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf₂ hhw₂ hcur₂ hget₂
            (Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa₂')) hrK₂ hkv₁ hQd
            hT' hk' hdr
          exact ⟨_, hdrs⟩
        obtain ⟨β, τ'_p, τ'_c, hsa⟩ := hst T_d' hT' hk'
        refine ⟨β, τ'_p, τ'_c, hsa, fun y hy => ?_⟩
        subst hy
        refine Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfoldsK hupper hk' y
          (hsa.lifetimes_subset ?_)
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
  | @step Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f₁ hR hK₁ hf₁ hns hst' hnos _
      ih =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hdvp hAh hAr hnp hΘ hcur hget hrr hpa hpin
        hP hK hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hD : D.WellFormed := hwf.declsWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, hidx, hΑ₁⟩ :=
        fold_pass_relax_level hinv hcur hget hrr hpa hpin hP hK hkv hR hK₁ hns hT hk hst' hnos hτok
          hΑ
      obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hinv hdvp (hrelax.toLeaf hD) hcur
      have hhid₁ := hstep₁.2.2.2.2.1
      have hanc₁ := hstep₁.2.2.2.2.2.1
      have hAh₁ : ∀ a, A a → a ∈ γs ∨ a ∈ (Ω.update π_b.pos out).hidden := by
        rw [hhid₁]
        exact hAh
      have hAr₁ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ (Ω.update π_b.pos out).anchors ∧
            (x ∈ (Ω.update π_b.pos out).hidden ∨ x ∈ γs)) γ a := by
        simp only [hhid₁, hanc₁]
        exact hAr
      have hnp₁ : ¬ (Ω.update π_b.pos out).ProtAfterHide Γ γs α₀ := by
        rw [Env.protAfterHide_congr hhid₁ hanc₁]
        exact hnp
      have hΘ₁ := (Env.FoldPassCarry.hctx_chain_eq (Γ₀ := hideBase Γ γs) hhid₁ hanc₁).1
      have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
        rw [Env.curFrame_bindings_length_update]
        exact hcur
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: Q := by simp [hP]
      -- the relaxed fold's declaration
      have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) (Ω.update π_b.pos out) := by
        have hc : Env.consAnonList [] (Ω.update π_b.pos out) = Ω.update π_b.pos out := by
          simp [Env.consAnonList]
        exact hc ▸ hstep₁.2.1.core.wellFormedAndLive
      have hpa₁' := hpa₁
      rw [hP₁] at hpa₁'
      have hwfK₁ := Value.WellFormed.read_at_spine hrK₁
        (hwf₁.bindingsWf _ (List.mem_of_getElem? hget₁))
        (Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa₁'))
      obtain ⟨T_d₁, hT₁, -, -, -, -, -, -, hlen₁, -, -, -, -⟩ := id hwfK₁
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen₁
      have hk₁ : k₁ < (T_d₁.fieldTypesExists n₁ αs₁' τs₁' (ηs₁.map some)).length :=
        hlen₁ ▸ (List.getElem?_eq_some_iff.mp hf₁).1
      -- no lifetime of the next field type is bad
      have hrK : Read root (P ++ .field k :: R) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
        hwf.toWellFormed.view_le_init (.base hl hrr)
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₁', θ₁)) τs₁' vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) :=
        fun y hy => hτok y (hst'.lifetimes_subset hy)
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfoldsK hupper
        hk₁
      obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, hrest⟩ := ih T_d₁ hT₁ hk₁ hstep₁.2.1 hstep₁.2.2.2.1 hAh₁ hAr₁
        hnp₁ hΘ₁ hcur₁ hget₁ hrr₁ hpa₁ hpin₁ hP₁ hrK₁ hf₁ hT₁ hk₁ rfl hidx (hidx ▸ hΑ₁) hτok₁
      refine ⟨Ω₂, hstep₁.trans hstep₂, ?_, ?_, hrest⟩
      · rw [hrl₂, hrelax.rlTrueCount_eq]
      · rw [hmb₂, hrelax.openMbCount_eq]
  | @stepRTMid Α f τ R Q R' T₁ n₁ αs₁ αs₁' θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ k₁ f₁ hR hK₁ hf₁ hst' hnos _
      ih =>
      intro Ω x root P T n αs θ τs vs ηs φ k T_d hinv hdvp hAh hAr hnp hΘ hcur hget hrr hpa hpin
        hP hK hf hT hk hτ hαA hΑ hτok
      subst hΘ hτ hαA
      obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
      have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      obtain ⟨Ω₂, out, hstep, hrl, hmb, hΘ₂, hcur₂, hget₂, hrr₂, hpa₂, hpin₂, hrK₂, hΑ₂⟩ :=
        fold_pass_retype_level (A := A) hinv hdvp hcur hget hrr hpa hpin hP hK hkv hR hK₁ hT hk
          hst' hnos hτok hΑ
      have hhid₂ := hstep.2.2.2.2.1
      have hanc₂ := hstep.2.2.2.2.2.1
      have hAh₂ : ∀ a, A a → a ∈ γs ∨ a ∈ Ω₂.hidden := by
        rw [hhid₂]
        exact hAh
      have hAr₂ : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ Ω₂.anchors ∧ (x ∈ Ω₂.hidden ∨ x ∈ γs)) γ a := by
        simp only [hhid₂, hanc₂]
        exact hAr
      have hnp₂ : ¬ Ω₂.ProtAfterHide Γ γs α₀ := by
        rw [Env.protAfterHide_congr hhid₂ (fun q => by rw [hanc₂])]
        exact hnp
      have hP₁ : π_b.projs = (P ++ .field k :: R) ++ .field k₁ :: Q := by simp [hP]
      have hwf₂ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₂ := by
        have hc : Env.consAnonList [] Ω₂ = Ω₂ := by simp [Env.consAnonList]
        exact hc ▸ hstep.2.1.core.wellFormedAndLive
      have hpa₂' := hpa₂
      rw [hP₁] at hpa₂'
      have hwfK₂ := Value.WellFormed.read_at_spine hrK₂
        (hwf₂.bindingsWf _ (List.mem_of_getElem? hget₂))
        (Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa₂'))
      obtain ⟨T_d₁, hT₁, -, -, -, -, -, -, hlen₁, -, -, -, -⟩ := id hwfK₂
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen₁
      have hk₁ : k₁ < (T_d₁.fieldTypesExists n₁ αs₁' τs₁' (ηs₁.map some)).length :=
        hlen₁ ▸ (List.getElem?_eq_some_iff.mp hf₁).1
      have hrK : Read root (P ++ .field k :: R)
          (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₁)
      have hfoldsK : (ηs₁, none) ∈ Ω.folds :=
        EnvRead.mem_folds (π := ⟨π_b.pos, P ++ .field k :: R⟩) (.base hl hrK)
      have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
        hwf.toWellFormed.view_le_init (.base hl hrr)
      have hupper : ∀ y ∈ (Value.adt T₁ n₁ false (some (αs₁', θ₁)) τs₁' vs₁ ηs₁ none φ₁).toBC.lifetimes,
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) :=
        fun y hy => hτok y (hst'.lifetimes_subset hy)
      have hτok₁ := Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfoldsK hupper
        hk₁
      obtain ⟨Ω₃, hstep₃, hrl₃, hmb₃, hrest⟩ := ih T_d₁ hT₁ hk₁
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ out (P ++ .field k :: R)) hstep.2.1
        hstep.2.2.2.1 hAh₂ hAr₂ hnp₂ hΘ₂ hcur₂ hget₂ hrr₂ hpa₂ hpin₂ hP₁ hrK₂ hf₁ hT₁ hk₁ rfl
        rfl hΑ₂ hτok₁
      exact ⟨Ω₃, hstep.trans hstep₃, by rw [hrl₃, hrl], by rw [hmb₃, hmb], hrest⟩

/-- **The residual steps of the pass** (`reports/bc3-hcs-design-v17.md` §3.0–§3.2, R6.2–R6.3), at
    a live borrow: WRAP at a `⊥` region; LOWER/NORM elsewhere, leaving the same borrow dead. The
    step keeps the pass's facts and does not add a mutable borrow outside a `⊥`; it removes one,
    or leaves the borrow at `π_b` dead, invisible and pinnable. -/
theorem fold_pass_residual {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b)
    (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Env.PassProgress Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  by_cases hreg : root.BotRegionNoDeadRight D Δ (Env.hctx (hideBase Γ γs) Ω) π_b.projs
  · obtain ⟨Ω', hstep, hlt, hrk⟩ := fold_pass_wrap hinv hdvp hget hrr hpa hA hreg
    exact ⟨Ω', hstep, .inr ⟨hrk.rl_eq, .inl hlt⟩⟩
  by_cases hready : root.NormReadyAlong D Δ (Env.hctx (hideBase Γ γs) Ω)
      (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
        a ∈ Ω.hidden) π_b.projs
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  · obtain ⟨Ω_n, hstep, heq, hrn, hnv', hpin', hrk⟩ :=
      fold_pass_norm hinv hdvp hget hrr hpa hA hnv hpin hready
    exact ⟨Ω_n, hstep, .inr ⟨hrk.rl_eq, .inr ⟨heq, τ_p, w, hrn, hnv', hpin'⟩⟩⟩
  by_cases hdead : BC.LftDead (Env.hctx (hideBase Γ γs) Ω) α ∧
      ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
        (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool) (f : Value) (act : Bool),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.LoanSpineAlong act Q ∧
        ∀ P' S x, Q = P' ++ S → S ≠ [] → Read f P' x → f.ForgetFreeAlong P' →
          ∀ a ∈ x.hardInitLfts, Ω.curFrame.bindings.length ≤ π_b.pos →
            a ∈ (hideBase Γ γs).frozen ∨ a ∈ Ω.hidden
  · obtain ⟨hd, Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, act, hP, hK, hf, hsQ, hH⟩ := hdead
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    exact absurd (Value.normReadyAlong_of_dead hwf.declsWf
      (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hpa hrr hP hK hf hsQ hH hd) hready
  by_cases hdreg : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong Q ∧
        ((Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ
          (Env.hctx (hideBase Γ γs) Ω) ∨
          Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀ = ∅) ∧
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
              BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
                (.mutBorrow β τ'_p τ'_c) ∧ BC.LftDead ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) β ∧
              ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) ∅
                f.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q) ∧
              (BC.SubtypeTF.OnlyDeadRight D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) ∅ α β
                  τ_p w.toBC τ'_p τ'_c →
                BC.Subtype D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ) ∅ w.toBC τ_p)
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, hP, hK, hf, hsQ, hffK, hdr⟩ := hdreg
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    replace hffK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedFieldsLocal D Δ
        (Env.hctx (hideBase Γ γs) Ω) := by
      rcases hffK with hffK | hΑ
      · exact hffK
      · have hpa₀ := hpa
        rw [hP] at hpa₀
        have hwfK := Value.WellFormed.read_at_spine hK
          (hwf.bindingsWf _ (List.mem_of_getElem? hget))
          (Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀))
        rw [hΑ] at hwfK
        exact hwfK.foldedFieldsLocal
    exact absurd (Value.normReadyAlong_of_deadRegion hwf.declsWf
      (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hpa hrr hP hK hf hsQ hffK hdr) hready
  /- Cases (a)/(b) (R27.13 §1 item 2, `reports/bc3-inv-fp1326-residues.md` §1.3, items 3, 4): the
     innermost folded value `K` is BC-visible, the rest of the path is structural and the field
     type has a mutable borrow there. NORM re-checks at `K`'s own index
     (`Value.normReadyAlong_of_normOK`): every lifetime BC sees in the binding (in the current
     frame: the binding with a literal written at the place, W-ACC, `fold_pass_wacc_root`) is live
     in `kill(Γ, γ⃗)` (`hval`, or `outer_frozen`), hence not bad for the NORM
     (`Env.foldPass_not_normBad_of_le`); that covers the visible shared loans above `K` (the index)
     and `K`'s header; `K`'s existentials are not bad (`Env.foldPass_existential_not_normBad`,
     `hAr`; `K` is unanchored, `hidden_wf`). -/
  by_cases hstr : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong Q ∧ root.VisibleAlong Q₀ ∧
        ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
              BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
                (.mutBorrow β τ'_p τ'_c)
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, hP, hK, hf, hsQ, hvQ₀, hτQ⟩ := hstr
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
      intro y hy
      obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
      refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
      rintro y' hy' (hγ' | hh')
      · cases hy'
        exact hyγ hγ'
      · cases hy'
        exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
    /- W-ACC (round 14): outside the current frame every lifetime of the binding is live
       (`outer_frozen`); in the current frame, the root seen through the Reorg-Fold's write
       (`fold_pass_wacc_root`). -/
    obtain ⟨r', hvQ₀', hK', hαr, hroot⟩ : ∃ r' : Value, r'.VisibleAlong Q₀ ∧
        Read r' Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
        ∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
      by_cases hout : Ω.curFrame.bindings.length ≤ π_b.pos
      · refine ⟨root, hvQ₀, hK, fun _ _ => rfl, fun y hy => ?_⟩
        have hb := hget
        rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
        exact Env.outer_toBC_live hh hinv (by rw [Env.outFrames_bindings]; exact List.mem_of_getElem? hb) hy
      · exact fold_pass_wacc_root hh hinv hval hacc₀ hget (Nat.lt_of_not_le hout) hrr hnU hP hK hvQ₀
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb =>
      hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hfolds : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
    have hKlf : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
        y ∈ (Γ.kill γs.toFinset).live := fun y hy =>
      hroot y (Read.toBC_lifetimes_subset hK' hvQ₀' hy)
    have hΑ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
      rw [← hαr]
      exact Value.alphaAt_normIdxOK_visible hlive Q₀ hvQ₀' hroot BC.NormIdxOK.empty
    have hregF : ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
            BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q)
              (.mutBorrow β τ'_p τ'_c) ∧
            ∀ x, β = some x → ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some x) := by
      intro T_d hT hk'
      obtain ⟨β, τ'_p, τ'_c, hst⟩ := hτQ T_d hT hk'
      refine ⟨β, τ'_p, τ'_c, hst, fun y hy => ?_⟩
      subst hy
      refine Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds
        (fun y hy => hlive y (hKlf y hy)) hk' y ?_
      refine BC.Ty.StructAt.lifetimes_subset hst ?_
      simp only [BC.Ty.lifetimes]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
    rcases Value.normReadyAlong_of_normOK (H := fun a => Ω.curFrame.bindings.length ≤ π_b.pos →
        a ∈ (hideBase Γ γs).frozen ∨ a ∈ Ω.hidden) hwf.declsWf (hwf.bindingsWf _ hmemΩ) hpa hrr hP
        hK hf hsQ hΑ hregF with hnr | ⟨hQd, T_d, hT, hk', hdr⟩
    · exact absurd hnr hready
    · obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hdr
      obtain ⟨o, hdrs, nv, hwr⟩ := Env.FoldDeadRightAt.of_deadRightAlong hwf hhw hget
        (Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)) hK hkv hQd hT
        hk' hdr
      by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
      · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcur)
        exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · have hown : Env.FoldPassOwnStep A Ω (Ω.update π_b.pos o) :=
          ⟨π_b.pos, x, root, ℓ, α₀, some a, τ_p_0, τ_p, w, Q₀, .field k :: Q, nv, o,
            Nat.le_of_not_lt hcur, hA, hget, hP ▸ hrr, hwr, rfl⟩
        obtain ⟨hstep, hlt, hrl⟩ :=
          fold_pass_deadRightF_outer hinv hdvp (Nat.le_of_not_lt hcur) hown hdrs
        exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- #15 (d1)/(c), congruent case (round 16): as cases (a)/(b), the path from the field crossing
     fake mutable loans, shared loans and if-then-else nodes (`Value.SLPathFP`), the field type
     followed through loan types, the field typing decomposing by congruences
     (`Value.normReadyAlong_of_normOK_loan`). -/
  by_cases hstrL : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (Q' : BC.PathElems),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.SLPathFP Q Q' ∧ root.VisibleAlong Q₀ ∧
        (∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
              BC.Ty.LoanAtFP (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
                (.mutBorrow β τ'_p τ'_c)) ∧
            ¬ BC.LoanOneSidedFP D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ζ)
              (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) f.toBC
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q')
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, Q', hP, hK, hf, hsQ, hvQ₀, hτQ⟩ := hstrL
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
      intro y hy
      obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
      refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
      rintro y' hy' (hγ' | hh')
      · cases hy'
        exact hyγ hγ'
      · cases hy'
        exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
    /- W-ACC (round 14): outside the current frame every lifetime of the binding is live
       (`outer_frozen`); in the current frame, the root seen through the Reorg-Fold's write
       (`fold_pass_wacc_root`). -/
    obtain ⟨r', hvQ₀', hK', hαr, hroot⟩ : ∃ r' : Value, r'.VisibleAlong Q₀ ∧
        Read r' Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
        ∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
      by_cases hout : Ω.curFrame.bindings.length ≤ π_b.pos
      · refine ⟨root, hvQ₀, hK, fun _ _ => rfl, fun y hy => ?_⟩
        have hb := hget
        rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
        exact Env.outer_toBC_live hh hinv (by rw [Env.outFrames_bindings]; exact List.mem_of_getElem? hb) hy
      · exact fold_pass_wacc_root hh hinv hval hacc₀ hget (Nat.lt_of_not_le hout) hrr hnU hP hK hvQ₀
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb =>
      hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hfolds : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
    have hKlf : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
        y ∈ (Γ.kill γs.toFinset).live := fun y hy =>
      hroot y (Read.toBC_lifetimes_subset hK' hvQ₀' hy)
    have hΑ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
      rw [← hαr]
      exact Value.alphaAt_normIdxOK_visible hlive Q₀ hvQ₀' hroot BC.NormIdxOK.empty
    have hnb : ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (y : Lifetime),
          y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes →
          ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun T_d hT hk' y hy =>
      Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds
        (fun y hy => hlive y (hKlf y hy)) hk' y hy
    have hregL : ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
            BC.Ty.LoanAtFP (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
              (.mutBorrow β τ'_p τ'_c) ∧
            ∀ x, β = some x → ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some x)) ∧
          (∀ (P₁ P₂ : BC.PathElems) (β : Option Lifetime) (t₂ : BC.Ty),
            Q' = P₁ ++ .loan :: P₂ →
            BC.Ty.LoanAtFP (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ (.shrLoan β t₂) →
            ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a β) ∧
          ¬ BC.LoanOneSidedFP D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt none)
            (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) f.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' := by
      intro T_d hT hk'
      obtain ⟨⟨β, τ'_p, τ'_c, hst⟩, hcg⟩ := hτQ T_d hT hk'
      refine ⟨⟨β, τ'_p, τ'_c, hst, fun y hy => ?_⟩, fun P₁ P₂ β' t₂ _ hr₁ => ?_, hcg⟩
      · subst hy
        refine hnb T_d hT hk' y (BC.Ty.LoanAtFP.lifetimes_subset hst ?_)
        simp only [BC.Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)
      · cases β' with
        | none =>
            rintro ⟨γ, hγ, -, hγn⟩
            exact (BC.LftDead.leDead (.emptyDead rfl) hγn).not_live hγ
        | some y =>
            refine hnb T_d hT hk' y (BC.Ty.LoanAtFP.lifetimes_subset hr₁ ?_)
            simp only [BC.Ty.lifetimes]
            exact Finset.mem_union_left _ BC.mem_freeLifetimes_some
    rcases Value.normReadyAlong_of_normOK_loan (H := fun a => Ω.curFrame.bindings.length ≤ π_b.pos →
        a ∈ (hideBase Γ γs).frozen ∨ a ∈ Ω.hidden) hwf.declsWf (hwf.bindingsWf _ hmemΩ) hpa hrr
        hP hK hf hsQ hΑ hregL with hnr | ⟨T_d, hT, hk', hdr⟩
    · exact absurd hnr hready
    · obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at hdr
      have hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
        rw [hP] at hrr
        obtain ⟨m, hm, hmr⟩ := hrr.split
        cases Read.det hm hK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
        simp only [Value.childAt, List.getElem?_eq_getElem hkv, Option.some.injEq] at hc
        subst hc
        exact hcr
      obtain ⟨o, hdrs, nv, hwr⟩ := Env.FoldDeadRightAt.of_loanLeaf hwf hhw hget
        (Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)) hK hkv hsQ hrM
        hT hk' hdr
      by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
      · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp (hdrs.toStep hcur)
        exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
      · have hown : Env.FoldPassOwnStep A Ω (Ω.update π_b.pos o) :=
          ⟨π_b.pos, x, root, ℓ, α₀, some a, τ_p_0, τ_p, w, Q₀, .field k :: Q, nv, o,
            Nat.le_of_not_lt hcur, hA, hget, hP ▸ hrr, hwr, rfl⟩
        obtain ⟨hstep, hlt, hrl⟩ :=
          fold_pass_deadRightF_outer hinv hdvp (Nat.le_of_not_lt hcur) hown hdrs
        exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- #15 one-sided / misaligned loan nodes with `M`'s full form (round 17, Part 3): as `hstrL`,
     without asking the field typing to decompose along the path. The re-check is the full NORM
     crossing (`Value.normReadyAlong_of_fullForm`, `BC.SubtypeTF.normPath`), which needs `M`'s
     current typed against its promise in `Γ^Ω` itself and the crossed promises and visible
     shared-loan regions of the source not bad. -/
  by_cases hfullB : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (Q' : BC.PathElems),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.SLPathFP Q Q' ∧ root.VisibleAlong Q₀ ∧
        HasType D Δ (Env.hctx (hideBase Γ γs) Ω) ∅ w τ_p ∧
        ∀ a, α = some a →
          f.NormSpineOK (BC.NormTgtOK (Env.hctx (hideBase Γ γs) Ω) a)
            (fun β => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a β) Q
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, Q', hP, hK, hf, hsQ, hvQ₀, hfull,
      hok⟩ := hfullB
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
      intro y hy
      obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
      refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
      rintro y' hy' (hγ' | hh')
      · cases hy'
        exact hyγ hγ'
      · cases hy'
        exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
    obtain ⟨r', hvQ₀', hK', hαr, hroot⟩ : ∃ r' : Value, r'.VisibleAlong Q₀ ∧
        Read r' Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
        ∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
      by_cases hout : Ω.curFrame.bindings.length ≤ π_b.pos
      · refine ⟨root, hvQ₀, hK, fun _ _ => rfl, fun y hy => ?_⟩
        have hb := hget
        rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hout] at hb
        exact Env.outer_toBC_live hh hinv (by rw [Env.outFrames_bindings]; exact List.mem_of_getElem? hb) hy
      · exact fold_pass_wacc_root hh hinv hval hacc₀ hget (Nat.lt_of_not_le hout) hrr hnU hP hK hvQ₀
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb =>
      hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hfolds : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
    have hKlf : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
        y ∈ (Γ.kill γs.toFinset).live := fun y hy =>
      hroot y (Read.toBC_lifetimes_subset hK' hvQ₀' hy)
    have hΑ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
        (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
      rw [← hαr]
      exact Value.alphaAt_normIdxOK_visible hlive Q₀ hvQ₀' hroot BC.NormIdxOK.empty
    exact absurd (Value.normReadyAlong_of_fullForm hwf.declsWf (hwf.bindingsWf _ hmemΩ) hpa hrr
      hP hK hf hsQ (hok a rfl) hfull hΑ fun T_d hT hk' y hy =>
        Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds
          (fun y hy => hlive y (hKlf y hy)) hk' y hy) hready
  /- The same at any folded value `K` (visible or not, any frame: (b′-loan-1s), (b′-loan-rt),
     (b′-out) and (c) below an invisible fold), NORM at `K`'s own header and index, when that
     index and `K`'s header name no bad lifetime (for a BC-visible `K` these follow from W-ACC,
     `hfullB`). -/
  by_cases hfullK : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (Q' : BC.PathElems),
        π_b.projs = Q₀ ++ .field k :: Q ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.SLPathFP Q Q' ∧ HasType D Δ (Env.hctx (hideBase Γ γs) Ω) ∅ w τ_p ∧
        ∀ a, α = some a →
          f.NormSpineOK (BC.NormTgtOK (Env.hctx (hideBase Γ γs) Ω) a)
            (fun β => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a β) Q ∧
          BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
            (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) ∧
          ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC.lifetimes,
            ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y)
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, Q', hP, hK, hf, hsQ, hfull, hc⟩ :=
      hfullK
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    obtain ⟨hok, hΑ, hKlf⟩ := hc a rfl
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb =>
      hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hfolds : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
    exact absurd (Value.normReadyAlong_of_fullForm hwf.declsWf (hwf.bindingsWf _ hmemΩ) hpa hrr
      hP hK hf hsQ hok hfull hΑ fun T_d hT hk' y hy =>
        Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds hKlf hk' y hy) hready
  /- P-DEMOTE and P-RELAX, in the current frame (R27.14, `reports/bc3-inv-rlrec.md` §6.1): a
     demotion decreases the reserved loans with a current; a relaxation is taken with the demotion
     it enables, or with the NORM of the pass's borrow it enables (a nested header re-typed to
     the enclosing instance, #15 (b′)). -/
  by_cases hdem : ∃ i Ω₁, i < Ω.curFrame.bindings.length ∧
      Env.DemoteStepAtDepthFG D Δ (hideBase Γ γs) i Ω Ω₁
  · obtain ⟨i, Ω₁, hcur, hd⟩ := hdem
    obtain ⟨hstep, -⟩ := fold_pass_leaf (A := A) hinv hdvp hd.toLeaf hcur
    exact ⟨Ω₁, hstep, .inl hd.rlTrueCount_lt⟩
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  by_cases hrd : ∃ i Ω₁ Ω₂, i < Ω.curFrame.bindings.length ∧
      Env.RelaxStepAtDepthF D Δ (hideBase Γ γs) i Ω Ω₁ ∧
      i < Ω₁.curFrame.bindings.length ∧ Env.DemoteStepAtDepthFG D Δ (hideBase Γ γs) i Ω₁ Ω₂
  · obtain ⟨i, Ω₁, Ω₂, hcur, hrx, hcur₁, hd⟩ := hrd
    obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hinv hdvp (hrx.toLeaf hD) hcur
    obtain ⟨hstep₂, -⟩ := fold_pass_leaf (A := A) hstep₁.2.1 hstep₁.2.2.2.1 hd.toLeaf hcur₁
    have h1 := hrx.rlTrueCount_eq
    have h2 := hd.rlTrueCount_lt
    exact ⟨Ω₂, hstep₁.trans hstep₂, .inl (by omega)⟩
  by_cases hrn : ∃ i Ω₁, i < Ω.curFrame.bindings.length ∧
      Env.RelaxStepAtDepthF D Δ (hideBase Γ γs) i Ω Ω₁ ∧
      ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
        Read root₁ π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
        ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
        root₁.NormReadyAlong D Δ (Env.hctx (hideBase Γ γs) Ω₁)
          (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
            a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  · obtain ⟨i, Ω₁, hcur, hrx, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁⟩ := hrn
    obtain ⟨hstep₁, heq₁⟩ := fold_pass_leaf (A := A) hinv hdvp (hrx.toLeaf hD) hcur
    obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk⟩ :=
      fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
    have h1 := hrx.rlTrueCount_eq
    have h2 := hrk.rl_eq
    exact ⟨Ω_n, hstep₁.trans hstep₂, .inr ⟨by omega, .inr ⟨by omega, τ_p, w, hrn', hnv', hpin'⟩⟩⟩
  /- #15 (b′), current frame, structural: P-RELAX then NORM (the `hrn` branch),
     `fold_pass_invisibleFold_relax`. -/
  by_cases hinvis : Env.FoldPassInvisibleFold D Ω π x root π_b
  · rcases fold_pass_invisibleFold_relax hh hinv hAh hAr hval hget hrr hpa hA hnp hnv hpin hα
        hinvis with
      ⟨i, Ω₁, hcur, hrx, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁ | ⟨Ω₂, hdrs⟩⟩ |
        ⟨Ω₁, hdrs⟩
    · exact absurd ⟨i, Ω₁, hcur, hrx, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁⟩ hrn
    · obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hinv hdvp (hrx.toLeaf hD) hcur
      obtain ⟨hstep₂, hlt, hrl₂⟩ := fold_pass_deadRightF hstep₁.2.1 hstep₁.2.2.2.1 hdrs
      have h1 := hrx.rlTrueCount_eq
      have h3 := hrx.openMbCount_eq
      exact ⟨Ω₂, hstep₁.trans hstep₂, .inr ⟨by omega, .inl (by omega)⟩⟩
    · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp hdrs
      exact ⟨Ω₁, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- #15 (b′-deep), current frame: a chain of invisible folds below a BC-visible `K₀`, each
     reached through structural heads / fake mutable / shared loans with a congruent field typing:
     P-RELAX outermost first, then NORM (`fold_pass_chain`). -/
  by_cases hdeep : Env.FoldPassInvisibleFoldDeep D Δ (hideBase Γ γs) Ω π x root π_b
  · obtain ⟨hcur, hnw, Q₀, rest, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, hP, hK₀, hvQ₀, hf₀,
      hch⟩ := hdeep
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
    have hlive : ∀ y ∈ (Γ.kill γs.toFinset).live,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
      intro y hy
      obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp hy
      refine Env.foldPass_not_normBad_of_le hh hhw hα₀ hnp haα ⟨some y, .reflOld rfl, ?_⟩
      rintro y' hy' (hγ' | hh')
      · cases hy'
        exact hyγ hγ'
      · cases hy'
        exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
    have hroot : ∀ y ∈ root.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
      have hmem : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings :=
        List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
      exact fun y hy => BC.Ty.ValidLifetimes.live_of_mem _
        (hval.allValid_of_mem (Env.mem_toBC_of_mem_curFrame hmem) hnw) hy
    have hfolds₀ : (ηs₀, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK₀)
    have hK₀lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
        ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
      hlive y (hroot y (Read.toBC_lifetimes_subset hK₀ hvQ₀ hy))
    have hspK₀ : root.FoldedSpineAlong Q₀ := by
      have hpa₀ := hpa
      rw [hP] at hpa₀
      exact Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    have hwfK₀ := Value.WellFormed.read_at_spine hK₀ (hwf.bindingsWf _ hmemΩ) hspK₀
    obtain ⟨T_d₀, hT₀, -, -, -, -, -, -, hlen₀, -, -, -, -⟩ := id hwfK₀
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen₀
    have hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length :=
      hlen₀ ▸ (List.getElem?_eq_some_iff.mp hf₀).1
    have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw (hAr α₀ hA) hnp haα hfolds₀ hK₀lf
      hk₀'
    have hΑ₀ := Value.alphaAt_normIdxOK_visible hlive Q₀ hvQ₀ hroot BC.NormIdxOK.empty
    obtain ⟨Ω₁, hstep₁, hrl, hmb, x₁, root₁, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, hready₁⟩ :=
      fold_pass_chain hh hA (hch T_d₀ hT₀ hk₀') hinv hdvp hAh hAr hnp rfl hcur hget hrr hpa hpin hP
        hK₀ hf₀ hT₀ hk₀' rfl rfl hΑ₀ hfield₀
    rcases hready₁ with hready₁ | ⟨Ω₂, hdrs⟩
    · obtain ⟨Ω_n, hstep₂, heq₂, hrn', hnv', hpin', hrk⟩ :=
        fold_pass_norm hstep₁.2.1 hstep₁.2.2.2.1 hget₁ hrr₁ hpa₁ hA hnv₁ hpin₁ hready₁
      have h2 := hrk.rl_eq
      exact ⟨Ω_n, hstep₁.trans hstep₂, .inr ⟨by omega, .inr ⟨by omega, τ_p, w, hrn', hnv', hpin'⟩⟩⟩
    · obtain ⟨hstep₂, hlt, hrl₂⟩ := fold_pass_deadRightF hstep₁.2.1 hstep₁.2.2.2.1 hdrs
      exact ⟨Ω₂, hstep₁.trans hstep₂, .inr ⟨by omega, .inl (by omega)⟩⟩
  /- WRAP-V-F (round 29, `reports/bc3-inv-form.md` §2.3, `reports/bc3-atk-form.md` §3): the
     pass's borrow lies, in the current frame, below a node `N` of a folded field reached along a
     structural path, whose field type is `mut_loan ρ τ_N` there with `ρ` live and whose BC view is
     a forgettable structural head (a RightForget at `ρ` gives the forgettability:
     `BC.SubtypeTF.structHead_mutLoan_inv_wvs`): `N` is wrapped below a virtual mutable loan
     (`Env.FoldWrapVStep.of_rightForget`, `fold_pass_wrapV`), lowering `openMbCount`. Round m3: if
     a mutable borrow crossed by the path to `N` is related to the field type only by
     Subtype-MutableBorrow-Dead-Right, that borrow becomes a dead borrow instead (DEAD-RIGHT-F,
     `fold_pass_deadRightF`), also lowering `openMbCount`. -/
  by_cases hwv : ∃ (Q₀ P R : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f N : Value) (ρ : Lifetime)
        (τ_N : BC.Ty),
        π_b.projs = Q₀ ++ .field k :: (P ++ R) ∧ π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong P ∧ Read f P N ∧ N.toBC.StructHead ∧
        BC.LftLive (Env.hctx (hideBase Γ γs) Ω) ρ ∧
        (∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
              (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
          (BC.Ty.alphaS (Env.hctx (hideBase Γ γs) Ω)
            (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) f.toBC (PathElems.toBCS P))
          true N.toBC
  · obtain ⟨Q₀, P, R, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, N, ρ, τ_N, hP, hcur, hK, hf, hsP, hrN,
      hNs, hρ, hτ, hfN⟩ := hwv
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb => hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hQ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    have hrr' : Read root ((Q₀ ++ .field k :: P) ++ R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      simpa using hrr
    have hrNr : Read root (Q₀ ++ .field k :: P) N :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
    obtain ⟨N', hN', hR⟩ := Read.split hrr'
    cases Read.det hN' hrNr
    have hpa' : root.PinAlong ((Q₀ ++ .field k :: P) ++ R) := by simpa [hP] using hpa
    have hbR : PathElem.bot ∉ R := fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb)
    have hvR : N.NoVmlAlong R := hpa'.noVml.drop hrNr
    rcases Env.FoldWrapVStep.of_rightForget hwf hhw hcur hget hQ hK hk hsP hrN hNs
      hρ hτ hfN ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hbR, hvR⟩ with ⟨out, hst⟩ | ⟨out, hst⟩
    · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hst
      exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
    · obtain ⟨hstep, hlt, hrl⟩ := fold_pass_deadRightF hinv hdvp hst
      exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- WRAP-V-F through loan layers of the field type, self-typed (round 32; the fold-pass twin of
     the End walk's `Env.exitLiveWalk_arlNonStruct_loanVIn`): the pass's borrow lies, in the
     current frame, at a structural path `R` of a folded field, and the descent of the field typing
     along `R`'s image through the transparent layers of the field type (loan types passed by a
     -Right rule, ADT types by Subtype-Cons-Adt: `BC.SubtypeTF.arlPath_inv`) ends at a prefix `P₁`
     by Subtype-MutableLoan-RightForget at a region `ρ` not dead (`BC.SubtypeTF.ArlPre` with
     `BC.SubtypeTF.ArlPreJ`'s RightForget, at any index `Α'`). The node `N` at `P₁` is wrapped as
     `VML(ρ, ρ, N, toBC N, [])` (`Env.FoldWrapVStep.of_selfTyped`), the field re-checked by the
     descent's rebuild with the leaf `BC.SubtypeTF.selfRecheck_fwv`. -/
  by_cases hwvA : ∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (T_d : BC.TypeDecl)
        (P₁ P₂ : BC.PathElems) (u₁ τ' : BC.Ty) (ρ : Option Lifetime) (Α' : BC.LftSet),
        π_b.projs = Q₀ ++ .field k :: R ∧ π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong R ∧ D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          PathElems.toBCS R = P₁ ++ P₂ ∧ BC.Ty.StructAt f.toBC P₁ u₁ ∧
          ¬ BC.LftDead (Env.hctx (hideBase Γ γs) Ω) ρ ∧
          BC.SubtypeTF D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ρ) Α' u₁ τ' ∧
          BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' true u₁ ∧
          ∀ w σ', BC.Ty.ReplaceAt f.toBC P₁ u₁ w σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' w
              (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
              (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
  · obtain ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, T_d, P₁, P₂, u₁, τ', ρ, Α', hP, hcur,
      hK, hf, hsR, hT, hk', hPe, hst, hρ, hkill, hfg, hrb⟩ := hwvA
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb => hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hQ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx (hideBase Γ γs) Ω) ρ₀ := by
      cases ρ with
      | none => exact absurd (.emptyDead rfl) hρ
      | some ρ₀ =>
          refine ⟨ρ₀, rfl, ?_⟩
          by_contra hn
          exact hρ (.dead rfl hn)
    obtain ⟨R₁, R₂, rfl, hR₁e, -⟩ := PathElems.toBCS_eq_append_arlLoan hPe
    subst hR₁e
    have hrM : Read vs[k] (R₁ ++ R₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      obtain ⟨m, hm, hmr⟩ := hrr.split
      cases Read.det hm hK
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
      subst hc
      exact hcr
    obtain ⟨N, hrN, hR⟩ := hrM.split
    obtain ⟨hR₁, -⟩ := Value.StructAlong.split_fw hsR hrN
    cases hst.det (Read.structAt_toBC hrN hR₁)
    have hrNr : Read root (Q₀ ++ .field k :: R₁) N :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
    have hpa' : root.PinAlong ((Q₀ ++ .field k :: R₁) ++ R₂) := by simpa [hP] using hpa
    have hbR : PathElem.bot ∉ R₂ := fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb)
    have hvR : N.NoVmlAlong R₂ := hpa'.noVml.drop hrNr
    obtain ⟨out, hstp⟩ := Env.FoldWrapVStep.of_selfTyped hwf hhw hcur hget hQ hK hk
      (Value.StructAlong.loanSpine R₁ hR₁) hrN hρl
      hfg (fun T_d' hT' hk'' f' hwv => by
        cases hT.unique hT'
        have hrep := Write.toBC_replaceAt_struct R₁ hR₁ hrN hwv
        have hvml : (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC =
            .mutLoan (BC.LftVar.ofOpt (some ρ₀)) N.toBC := by
          simp [Value.toBC, latestFuture]
        have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α'
            (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC
            (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') :=
          hvml ▸ BC.SubtypeTF.selfRecheck_fwv hkill hfg
        exact (hrb _ _ hrep hleaf).toSubtype)
      ⟨R₂, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hbR, hvR⟩
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hstp
    exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- WRAP-V-F below a fake mutable loan of the field, self-typed (round 32; the twin of the End
     walk's WRAP-V-IN below an activated reserved loan's fake loan, `Env.ExitWrapVStep.of_inArl`):
     the pass's borrow lies, in the current frame, at a structural path `R₁` of the content `v` of
     a fake mutable loan `FML(γ, v)` at a structural path `R₀` of a folded field. The field typing
     reaches the loan's image at a target node `t` (the outer rebuild), and the loan-level
     re-check `⌊γ mut toBC v⌋ ≤ t` descends (`BC.SubtypeTF.arlTop_inv`, its `ArlPreTop`
     outcome) to a prefix `P₁` of `R₁`'s image, ending by RightForget at a region `ρ` not dead
     (the inner rebuild). The node `N` at `P₁` is wrapped as `VML(ρ, ρ, N, toBC N, [])` over the
     loan spine `R₀ ++ loan :: P₁` (`Env.FoldWrapVStep.of_loanIn`). -/
  by_cases hwvL : ∃ (Q₀ R₀ R₁ : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (γ : Option Lifetime)
        (v : Value) (T_d : BC.TypeDecl) (t : BC.Ty) (Α₁ : BC.LftSet) (P₁ P₂ : BC.PathElems)
        (u₁ τ' : BC.Ty) (ρ : Option Lifetime) (Α' : BC.LftSet),
        π_b.projs = Q₀ ++ .field k :: (R₀ ++ .loan :: R₁) ∧
        π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong R₀ ∧ Read f R₀ (.fakeMutLoan γ v) ∧ v.StructAlong R₁ ∧
        D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          (∀ w σ', BC.Ty.ReplaceAt f.toBC (PathElems.toBCS R₀)
              (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) w σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α₁ w t →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
              (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
          PathElems.toBCS R₁ = P₁ ++ P₂ ∧ BC.Ty.StructAt v.toBC P₁ u₁ ∧
          ¬ BC.LftDead (Env.hctx (hideBase Γ γs) Ω) ρ ∧
          BC.SubtypeTF D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ρ) Α' u₁ τ' ∧
          BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' true u₁ ∧
          ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' w
              (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α₁
              (.mutLoan (BC.LftVar.ofOpt γ) σ') t
  · obtain ⟨Q₀, R₀, R₁, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, γ, v, T_d, t, Α₁, P₁, P₂, u₁, τ',
      ρ, Α', hP, hcur, hK, hf, hR₀, hrL, hR₁, hT, hk', hout, hPe, hst, hρ, hkill, hfg,
      hin⟩ := hwvL
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb => hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hQ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx (hideBase Γ γs) Ω) ρ₀ := by
      cases ρ with
      | none => exact absurd (.emptyDead rfl) hρ
      | some ρ₀ =>
          refine ⟨ρ₀, rfl, ?_⟩
          by_contra hn
          exact hρ (.dead rfl hn)
    obtain ⟨R₁a, R₁b, rfl, hR₁e, -⟩ := PathElems.toBCS_eq_append_arlLoan hPe
    subst hR₁e
    have hrM : Read v (R₁a ++ R₁b) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      obtain ⟨m, hm, hmr⟩ := hrr.split
      cases Read.det hm hK
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
      subst hc
      obtain ⟨m', hm', hmr'⟩ := hcr.split
      cases Read.det hm' hrL
      obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hmr'
      simp only [Value.childAt, Option.some.injEq] at hc'
      subst hc'
      exact hcr'
    obtain ⟨N, hrN, hR⟩ := hrM.split
    obtain ⟨hR₁a, -⟩ := Value.StructAlong.split_fw hR₁ hrN
    cases hst.det (Read.structAt_toBC hrN hR₁a)
    have hrNr : Read root (Q₀ ++ .field k :: (R₀ ++ .loan :: R₁a)) N :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl
        (hrL.append (Read.cons_iff.mpr ⟨v, rfl, hrN⟩)))
    have hpa' : root.PinAlong ((Q₀ ++ .field k :: (R₀ ++ .loan :: R₁a)) ++ R₁b) := by
      simpa [hP] using hpa
    have hbR : PathElem.bot ∉ R₁b := fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb)
    have hvR : N.NoVmlAlong R₁b := hpa'.noVml.drop hrNr
    obtain ⟨out, hstp⟩ := Env.FoldWrapVStep.of_loanIn hwf hhw hcur hget hQ hK hk hR₀ hrL hR₁a
      hrN hρl hkill hfg hin (fun T_d' hT' hk'' w σ' hrep hw => by
        cases hT.unique hT'
        exact hout w σ' hrep hw)
      ⟨R₁b, ℓ, α₀, α, τ_p_0, τ_p, w, hR, hbR, hvR⟩
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hstp
    exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- The same at the loan level (`arlTop_inv`'s `ArlLoanLevel` outcome): after transparent -Right
     layers of the target node `t`, the whole fake loan passes `⌊ρ mut τ'⌋` by RightForget at a
     region `ρ` not dead. The fake loan itself is wrapped as `VML(ρ, ρ, FML(γ, v), toBC FML(γ, v),
     [])` at the structural path `R₀` (`Env.FoldWrapVStep.of_selfTyped`; the twin of
     `Env.ExitWrapVStep.of_topArl`). -/
  by_cases hwvT : ∃ (Q₀ R₀ R₁ : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (γ : Option Lifetime)
        (v : Value) (T_d : BC.TypeDecl) (t τ' : BC.Ty) (Α₁ Α' : BC.LftSet)
        (ρ : Option Lifetime),
        π_b.projs = Q₀ ++ .field k :: (R₀ ++ .loan :: R₁) ∧
        π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.StructAlong R₀ ∧ Read f R₀ (.fakeMutLoan γ v) ∧ D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          (∀ w σ', BC.Ty.ReplaceAt f.toBC (PathElems.toBCS R₀)
              (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) w σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α₁ w t →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
              (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
          ¬ BC.LftDead (Env.hctx (hideBase Γ γs) Ω) ρ ∧
          BC.SubtypeTF D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ρ) Α'
            (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) τ' ∧
          BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' true
            (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) ∧
          ∀ s', BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' s'
              (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α₁ s' t
  · obtain ⟨Q₀, R₀, R₁, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, γ, v, T_d, t, τ', Α₁, Α', ρ, hP,
      hcur, hK, hf, hR₀, hrL, hT, hk', hout, hρ, hkill, hfg, hlvl⟩ := hwvT
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb => hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hQ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx (hideBase Γ γs) Ω) ρ₀ := by
      cases ρ with
      | none => exact absurd (.emptyDead rfl) hρ
      | some ρ₀ =>
          refine ⟨ρ₀, rfl, ?_⟩
          by_contra hn
          exact hρ (.dead rfl hn)
    have htoL : (Value.fakeMutLoan γ v).toBC = .mutLoan (BC.LftVar.ofOpt γ) v.toBC := by
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
    have hrM : Read (.fakeMutLoan γ v) (.loan :: R₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      obtain ⟨m, hm, hmr⟩ := hrr.split
      cases Read.det hm hK
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
      subst hc
      obtain ⟨m', hm', hmr'⟩ := hcr.split
      cases Read.det hm' hrL
      exact hmr'
    have hpa' : root.PinAlong ((Q₀ ++ .field k :: R₀) ++ .loan :: R₁) := by
      simpa [hP] using hpa
    have hrNr : Read root (Q₀ ++ .field k :: R₀) (.fakeMutLoan γ v) :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrL)
    have hbR : PathElem.bot ∉ PathElem.loan :: R₁ := fun hb =>
      hpa'.bot_not_mem (List.mem_append_right _ hb)
    have hvR : (Value.fakeMutLoan γ v).NoVmlAlong (.loan :: R₁) := hpa'.noVml.drop hrNr
    obtain ⟨out, hstp⟩ := Env.FoldWrapVStep.of_selfTyped hwf hhw hcur hget hQ hK hk
      (Value.StructAlong.loanSpine R₀ hR₀) hrL hρl (by rw [htoL]; exact hfg)
      (fun T_d' hT' hk'' f' hwv => by
        cases hT.unique hT'
        have hrep := Write.toBC_replaceAt_struct R₀ hR₀ hrL hwv
        have hrep' : BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS R₀)
            (.mutLoan (BC.LftVar.ofOpt γ) v.toBC)
            (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) (.mutLoan (BC.LftVar.ofOpt γ) v.toBC))
            f'.toBC := by
          simp only [Value.toBC, latestFuture, BC.LftVar.monadLift_eq_ofOpt] at hrep
          exact hrep
        have hleaf := BC.SubtypeTF.selfRecheck_fwv hkill hfg
        exact (hout _ _ hrep' (hlvl _ hleaf)).toSubtype)
      ⟨.loan :: R₁, ℓ, α₀, α, τ_p_0, τ_p, w, hrM, hbR, hvR⟩
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hstp
    exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- C2.4, vacuous (round 32, `reports/bc3-inv-fold15.md` §2.5 (i)): the descent of a field
     typing reaching `M`'s image `&β mut …` (no RightForget above `M`) gives `β ≤ a` for `M`'s view
     `a`; when `β` is an existential `η` of a folded value `K` above `M`, `η ≤ a ≤ α₀` and
     `η` hidden put `η` in `α₀`'s anchor chain (`Env.hidden_le_chain`), so `M` lies inside a
     folded value hiding `α₀`'s chain, against its pinnability. -/
  by_cases hc24 : ∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat) (hd : Option AdtHeader)
        (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
        (φ : Bool) (η : Lifetime),
        π_b.projs = Q₀ ++ .field k :: R ∧ Read root Q₀ (.adt T n false hd τs vs ηs ζ φ) ∧
        η ∈ ηs ∧ BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some η) α
  · exfalso
    obtain ⟨Q₀, R, k, T, n, hd, τs, vs, ηs, ζ, φ, η, hP, hK, hη, hle⟩ := hc24
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
    have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
      hwf.toWellFormed.view_le_init (.base hl hrr)
    have hKr : EnvRead Ω ⟨π_b.pos, Q₀⟩ (.adt T n false hd τs vs ηs ζ φ) := .base hl hK
    have hηh : η ∈ Ω.hidden := hKr.hidden_subset η (by simp [Value.hidden, hη])
    rcases Env.hidden_le_chain hhw hηh (.trans hle haα) with rfl | hc
    · exact hpin.not_insideFoldedHidingChain
        ⟨⟨π_b.pos, Q₀⟩, .field k, R, T, n, hd, τs, vs, ηs, ζ, φ, rfl, hP, hKr, .inl hη⟩
    · exact hpin.not_insideFoldedHidingChain
        ⟨⟨π_b.pos, Q₀⟩, .field k, R, T, n, hd, τs, vs, ηs, ζ, φ, rfl, hP, hKr, .inr ⟨η, hη, hc⟩⟩
  /- WRAP-V-F at the end of the field descent along a loan path of the source (round 32,
     `reports/bc3-inv-fold15.md` §2.1–§2.2): the pass's borrow lies, in the current frame, at a
     path `R` of a folded field through structural heads, fake mutable loans, shared loans and
     if-then-else branches (`Value.SLPathFP`), and the descent of the field typing along `R`'s
     image (`BC.SubtypeTF.fieldDesc_fwv`, every folded field: `Value.fieldDesc_of_wf_fwv`) ends
     by RightForget at a region not dead: its `FieldDescRes_fwv` outcome (J) with
     `BC.SubtypeTF.ArlPreJ`'s second disjunct. `Env.FoldWrapVStep.of_fieldDesc`. -/
  by_cases hwvD : ∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value) (R' : BC.PathElems)
        (T_d : BC.TypeDecl) (P₁ P₂ : BC.PathElems) (u₁ τ' : BC.Ty) (ρ : Option Lifetime)
        (Α' : BC.LftSet),
        π_b.projs = Q₀ ++ .field k :: R ∧ π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
        f.SLPathFP R R' ∧ D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          R' = P₁ ++ P₂ ∧ BC.Ty.LoanAtFP f.toBC P₁ u₁ ∧
          ¬ BC.LftDead (Env.hctx (hideBase Γ γs) Ω) ρ ∧
          BC.SubtypeTF D Δ.toBC ((Env.hctx (hideBase Γ γs) Ω).killOpt ρ) Α' u₁ τ' ∧
          BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' true u₁ ∧
          ∀ w σ', BC.Ty.LoanReplaceFP f.toBC P₁ u₁ w σ' →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' w
              (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
            BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω)
              (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) σ'
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
  · obtain ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, R', T_d, P₁, P₂, u₁, τ', ρ, Α', hP,
      hcur, hK, hf, hsR, hT, hk', hPe, hst, hρ, hkill, hfg, hrb⟩ := hwvD
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ := hpa
    rw [hP] at hpa₀
    have hb0 : PathElem.bot ∉ Q₀ := fun hb => hpa₀.bot_not_mem (List.mem_append_left _ hb)
    obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
    have hQ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    have hrf : Read root (Q₀ ++ [.field k]) vs[k] :=
      hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
    have hpa' : root.PinAlong ((Q₀ ++ [.field k]) ++ R) := by simpa [hP] using hpa
    have hbR : PathElem.bot ∉ R := fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb)
    have hrM : Read vs[k] R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      obtain ⟨m, hm, hmr⟩ := hrr.split
      cases Read.det hm hK
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
      subst hc
      exact hcr
    obtain ⟨out, hstp⟩ := Env.FoldWrapVStep.of_fieldDesc hwf hhw hcur hget hQ hK hk hsR hrM hbR
      (hpa'.noVml.drop hrf) hT hk' hPe hst hρ hkill hfg hrb
    obtain ⟨hstep, hlt, hrl⟩ := fold_pass_wrapV hinv hdvp hstp
    exact ⟨_, hstep, .inr ⟨hrl, .inl hlt⟩⟩
  /- #15 (F)-(iii), the dead image (round 33, `reports/bc3-inv-fold15.md` §2.5 (iii),
     `reports/bc3-atk-fold15.md` §2): the field descent of a BC-visible folded value `K` without
     existentials, in the current frame, reaches `M`'s image, a mutable-borrow type (or the
     reserved-borrow type above it) of dead region; the hiding Fold's `hend` gives `M`'s full form
     (`Env.foldFull_of_tie_endable_fwv`; claim 8: `Env.lftDead_hideBase_of_hctx_fwv`), so the
     `hfullB` NORM applies (its index and spine conditions given). Round m4 (w4): unless `M` may be
     related to its image only by Subtype-MutableBorrow-Dead-Right (`M`'s image forgettable and
     compatible with it, the second outcome of `Env.foldFull_of_tie_endable_fwv`, where the full
     form is FALSE in reachable states, CEX-N): that case falls through to the residual (DR-tie,
     UNKNOWN: DEAD-RIGHT-F of `M` along the `Value.SLPathFP` tie, not mechanized). -/
  by_cases hdimg : ∃ (Q₀ Q : PathElems) (k : Nat) (T : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (φ : Bool) (f : Value) (Q' : BC.PathElems) (T_d : BC.TypeDecl) (F img : BC.Ty)
        (Pτ : BC.PathElems) (b : Option Lifetime) (τ'_p τ'_c : BC.Ty) (a : Lifetime)
        (Α' : BC.LftSet),
        π_b.projs = Q₀ ++ .field k :: Q ∧ π_b.pos < Ω.curFrame.bindings.length ∧
        Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs [] none φ) ∧ vs[k]? = some f ∧
        f.SLPathFP Q Q' ∧ root.VisibleAlong Q₀ ∧ α = some a ∧
        f.NormSpineOK (BC.NormTgtOK (Env.hctx (hideBase Γ γs) Ω) a)
          (fun β => ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a β) Q ∧
        D.HasTypeDecl T T_d ∧ (T_d.fieldTypes n αs τs)[k]? = some F ∧
        BC.Ty.ArlPathAt D F Pτ img ∧ Env.ArlMBImg img b τ'_p τ'_c ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α'
          (.mutBorrow (some a) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c) ∧
        (∀ γ ∈ BC.LftSet.filterLe (Env.hctx (hideBase Γ γs) Ω) (some a) Α',
          BC.LftDead (Env.hctx (hideBase Γ γs) Ω) γ) ∧
        BC.LftDead (Env.hctx (hideBase Γ γs) Ω) b ∧
        ¬ (BC.Forgettable D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) Α' false
            (.mutBorrow (some a) τ_p w.toBC) ∧
          BC.Compat D (.mutBorrow (some a) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c))
  · obtain ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, φ, f, Q', T_d, F, img, Pτ, b, τ'_p, τ'_c, a, Α', hP,
      hcur, hK, hf, hsQ, hvQ₀, ha, hok, hT, hF, hp, himg, hsub, hfilt, hb, hndr⟩ := hdimg
    have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
    have hfull := (Env.foldFull_of_tie_endable_fwv hh hwf hhw hend hget hcur hvQ₀ hK hT hF hp
      himg hsub hfilt hb).resolve_right hndr
    refine absurd ⟨Q₀, Q, k, T, n, αs, θ₀, τs, vs, [], none, φ, f, Q', hP, hK, hf, hsQ, hvQ₀,
      hfull, fun a' ha' => ?_⟩ hfullB
    obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
    exact hok
  /- TODO(selfref) #15: LOWER / NORM residue of the pass (v17.9 R9.1–R9.2; R27.13 §3 #15). Closed
     above: WRAP (`⊥` region); NORM with a direct re-check (`fold_pass_norm`); at a dead view
     (`Value.normReadyAlong_of_dead`, along loan spines); at a dead region on a structural path
     with fields typed at `∅` (`Value.normReadyAlong_of_deadRegion`); cases (a)/(b) by the index
     collapse when the innermost folded value is BC-visible, the path below it structural, the
     field type a mutable borrow there (`hstr`; the written binding through `fold_pass_wacc_root`);
     and, in the current frame, whenever P-DEMOTE, P-RELAX + P-DEMOTE, or P-RELAX + NORM applies
     (the lexicographic measure `Env.PassProgress`); and, at any folded value `K` reached along
     `Value.SLPathFP` (any frame, any alignment of the field typing with the path), whenever `M`
     has its full form `Γ^Ω ⊢ w : τ_p` and no crossed source promise / visible shared-loan region,
     nor `K`'s index and header, is `BC.NormBad` (`hfullB` for a BC-visible `K`, the index and
     header from W-ACC; `hfullK` otherwise): NORM by the full crossing `BC.SubtypeTF.normPath`
     (round 17, Part 3). So every slice below is left only where `M` lacks its full form in
     `Γ^Ω` (its current typed against its promise only in `kill(Γ^Ω, α₀)`, the FKS kill-step
     form) or a crossed lifetime is bad. **Round 29:** there NORM is the wrong move: the full form
     can be FALSE (crate F1, `reports/bc3-atk-form.md` §3.1, BC premises kernel-checked: a fold
     field typed by Subtype-MutableLoan-RightForget at a live `ρ` checks `M` only by its
     kill-step). The replacement is WRAP-V-F at the outermost live RightForget node `N` of the
     field tie above `M` (`Env.FoldWrapVStep`, `fold_pass_wrapV`; F1's premises kernel-checked,
     `AtkFormF1WrapScratch`), closed above (the `hwv` branch) in the current frame when `N` is
     reached from the field along a structural path, its BC view is a structural head and the
     field type there is `mut_loan ρ τ_N` with `ρ` live: the field typing is inverted along the
     path (`BC.SubtypeTF.structPath_inv`), and a RightForget there gives the forgettability the
     branch asks (`BC.SubtypeTF.structHead_mutLoan_inv_wvs`; with MutableLoan-Right the branch
     needs it given). Round 32 (the `hwvA` branch): also when the field type reaches `N`'s image
     through loan types (-Right) and ADT types (Subtype-Cons-Adt), i.e. the descent
     `BC.SubtypeTF.arlPath_inv` of the field typing along `M`'s structural path ends by RightForget
     at a prefix, `N` any node there (no structural-head condition): the self-typed VML
     (`Env.FoldWrapVStep.of_selfTyped`). Round 32 (`reports/bc3-inv-fold15.md` §2.1–§2.2): `N`
     reached through loan nodes **of the value** (structural heads, fake mutable loans, visible or
     hidden shared loans, if-then-else branches: `Value.SLPathFP`) is closed by the `hwvD` branch:
     the field descent `BC.SubtypeTF.fieldDesc_fwv` (congruences, Subtype-Cons-Adt, the source
     peels Dead-Left / SharedLoan-Subsumed, the target peels) applies to every folded field
     (`Value.fieldDesc_of_wf_fwv`) and its RightForget outcome is the self-typed WRAP-V-F over the
     loan spine (`Env.FoldWrapVStep.of_fieldDesc`; the `hwvA` / `hwvL` / `hwvT` branches are its
     earlier special cases). A field type at `N` related by MutableLoan-Right is not a separate
     slice (I-FOLD15 §2.3: a target peel). Left of the WRAP-V-F slices, by the descent's other
     outcomes: (F) `M`'s image reached with no RightForget above it (I-FOLD15 §2.5): the
     existential case (C2.4) is closed, vacuously (`hc24`: `Env.hidden_le_chain` against
     `hpin`); the image's lifetime dead in a BC-visible `K` without existentials, in the current
     frame, is closed (round 33, `hdimg`: `hend` and `Env.arlPath_deadClause` give the full form,
     `Env.foldFull_of_tie_endable_fwv`, then the `hfullB` NORM; through
     `Env.arlPath_deadClause_adtRest_TODO` for a pending / nested ADT field type) when the tie's
     index below `M`'s view is dead and the spine is NORM-safe; left of it: a `K` with
     existentials (the field type names hidden lifetimes: `endable` in `hideBase Γ γ⃗` does not
     reach it), an index member below `M`'s view not dead, a NORM-unsafe spine, an invisible or
     outer-frame `K`; the image live and not hidden (the chain lemma or (b′)); (B) Subtype-Bot
     at a prefix (the non-region `⊥`, C2.5). Also left: reserved / activated nodes on the field
     path (not `Value.SLPathFP`,
     (d2)–(d4)) and the outer-frame WRAP-V-F (a `FoldPassCrossOn` field, restricted to the
     no-crossing branch, claim C3.4). No conjunct supplies the full form of a pass subject
     (round 17, Part 4): FKS v1's clauses need `α₀ ∉ prot`, but a pass subject's `α₀` is
     reached from `γ⃗`, live in `hideBase Γ γ⃗`; `dead_forms` / `outer_prot_forms` are for dead
     views. It fails when the current holds a live loan `SL(β, ·)`, `β ≤ α₀`, against a
     loan-free promise (Subsumed / Dead-Left need an index member or `kill(·, α₀)`). Left, all of the form "construct the step data from this
     branch's hypotheses":
     (b′) the invisible fold `K` (below a further folded value `K₀`): the current-frame case with
     `K₀` BC-visible, `K₀ → K` and `K →` borrow structural, `K₀`'s field type an instance of `K`'s
     ADT at `K` (`Env.FoldPassInvisibleFold`) is closed above (`fold_pass_invisibleFold_relax`,
     no index-`∅` typing). Left here:
     (b′-out) the same in an outer frame (P-RELAX outside the current frame is not a pass step:
     `fold_pass_leaf` is of the current frame only), UNKNOWN. (b′-loan,
     b′-deep) a chain of any depth of invisible folds below a BC-visible `K₀`, each reached along
     a path `R` through structural heads, fake mutable loans and shared loans (`Value.SLPathFP`),
     the current field type following the BC path `R'` of `R` to an instance `K'` of the fold's
     ADT with the field typing decomposed by congruences along `R'`, is closed above
     (`Env.FoldPassInvisibleFoldDeep`, `fold_pass_chain`: P-RELAX outermost first, then NORM).
     Left of it, at some level of the chain: (b′-loan-1s) some loan node at a prefix `R₁` of `R'` is related only by a
     one-sided rule (`BC.LoanOneSidedFP`: Subtype-SharedLoan-Subsumed, Subtype-*Loan-Dead-Left,
     Subtype-*Loan-Right, Subtype-MutableLoan-RightForget), UNKNOWN (closed by `hfullK` when `M`
     has its full form and the innermost fold's header and index are safe): the leaf `K ≤ K'`
     may then hold only in `Γ^Ω.kill(α)` (RightForget) or at an index the LLBCα one does not
     cover, and a Dead-Left shared loan's lifetime need not be NormBad-free. P-RETYPE's raise
     `SL(α, x) ↦ SL(β, x)` (R27.33) does not reach this slice: a one-sided `SL(α, σ₂)` /
     `SL(β, τ₂)` node fails `α ≤ β ∧ σ₂ ≤ τ₂` at `insert β Α₁`, so the raise is either not an
     LLBCα `Subtype.shrLoan` (`α ≰ β`) or leaves the node one-sided (`reports/bc3-w2-r17.md`
     Part 3); it addresses the congruent-node index mismatch of (b′-loan-rt); (b′-loan-rt) `K`'s ADT a
     single-constructor existential-free structure whose header relation is only the structure
     round trip (P-RELAX at `K`'s own index fails there, `reports/bc3-w2-r3.md` Checkpoint 3,
     crate I2): closed at the **last** fold of the chain by P-RETYPE (round 17, Part 4:
     `Env.FoldChainFP.stepRT`, `fold_pass_retype_level`: the visible shared loans on `R` raised to
     their targets' lifetimes, so `K`'s index covers BC's, then the round-trip P-RELAX, then
     NORM), and at an **intermediate** level by P-RETYPE then the rest of the chain (round m6,
     `Env.FoldChainFP.stepRTMid`, the rest asked at every index since the raised one is known only
     after the raise). Left: an intermediate round-trip fold whose rest of the chain holds only at
     some indices (not at the raised one), UNKNOWN; (b′-loan-rl) reserved loans with a
     current, if-then-else or activated nodes on `R`: as (d2)/(d3). The field type of `K₀`
     leaving the structural/loan heads above `K` falls under (c);
     (3 i) the binding the Fold writes (W-ACC) is closed above since round 14
     (`fold_pass_wacc_root`, from `hacc₀`);
     (c) UNKNOWN, the field type leaves the structural heads above the borrow, in the cases
     not closed by the congruent loan branch (`hstrL`, round 16: the source's fake mutable /
     shared loans met by the field type's loans through Subtype-MutableLoan / -SharedLoan): a target
     `mut_loan` / `shared_loan` where the source path has no loan node, or one related only by a
     one-sided rule (`BC.LoanOneSidedFP`: Subtype-*Loan-Right, -Dead-Left, -RightForget,
     SharedLoan-Subsumed; the re-check passes the loan's lifetime, a header argument), or a nested
     folded header met by Subtype-Cons-Adt (the `hrn` branch, data not constructed), or a `⊥` above
     the borrow that is not a `⊥` region (a non-`ForgetRec` rest of the path). The loan and
     Cons-Adt cases of (c) on a `Value.SLPathFP` path are closed with `M`'s full form (`hfullB`,
     `hfullK`; the crossing covers Subtype-Cons-Adt, Subtype-Bot and RightForget);
     (d) R9.2 (ii) loan spines with a live view: (d1) closed for FML/SL/ITE nodes with a
     congruent field typing (`hstrL`; an if-then-else node's live branch is its BC view's branch,
     encoded as field `0`/`1` of `BC.Ty.LoanAtFP`); left: one-sided loan nodes (as (c); closed
     with `M`'s full form, `hfullB`); (d2) a crossed `RL(true)`: the `hrd` branch, missing
     `DemoteImgOK` at `u`'s image after the relaxation (`Value.demote_fieldRecheck` reduces it to
     the relaxed field type; reasoned only) and the outer-frame case (the branches above are
     current-frame only, so `FoldPassCrossOn` does not grow); (d3)/(d4) a live view inside ARB /
     ARL contents, or ARB / ARL innermost: UNKNOWN (shared with #12's ARB branch). Round 32
     (`reports/bc3-inv-fold15.md` §2.8): the one-sided loan-node slices (c), (b′-loan-1s) and
     (d1 one-sided) reduce, at the innermost fold, to the field descent's outcomes: its
     RightForget outcome is closed (`hwvD`), (F) and (B) are left as above. Round m4 (Dead-Right,
     `reports/bc3-inv-deadright.md` #30/#31, W-DR of `reports/bc3-atk-fnorm.md`): where NORM's re-check
     meets a mutable borrow related to the field type only by Subtype-MutableBorrow-Dead-Right, the pass
     rewrites it into a dead borrow (DEAD-RIGHT-F): in the current frame (`hstr`, `hstrL` — below a
     loan spine since round m5, `Env.FoldDeadRightStep.of_loanLeaf` — `hinvis`, `hdeep`, `hwv`), and
     in an outer frame (`hstr`, `hstrL`, round m5b: `fold_pass_deadRightF_outer`, an
     `Env.FoldPassMove.deadRight` move whose caller-frame carry is the hypothesis field
     `Env.FoldPassCrossOn.deadRight`). Round m4 (w4), left here: (DR-tie) the `hdimg`
     tie of a BC-visible `K` when `M` may be related to its image only by
     Subtype-MutableBorrow-Dead-Right (`Env.foldFull_of_tie_endable_fwv`'s second outcome; the
     full form is FALSE there in reachable states): UNKNOWN, DEAD-RIGHT-F of `M` along the
     `Value.SLPathFP` tie (not mechanized). -/
  sorry

/-- **G-18** (`reports/bc3-hcs-design-v17.md` R6.1, R27.13 §3 #14, `reports/bc3-assess-g18.md`):
    the pin premise of a dead mutable borrow, pinnable, in a named binding of an outer frame, whose
    hidden initial lifetime is not protected after the hide (Lost), from `dead_forms_outer`
    (R27.26: the stored outer source of route (F)). -/
theorem fold_pass_lost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hHC : HideCtx Γ γs) {Ω : Env} (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hpin : Ω.PinnablePath α₀ π_b) (hout : Ω.OutsideCurFrame π_b)
    (hhid : α₀ ∈ Ω.hidden) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) :
    BC.Subtype D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) ∅ w.toBC τ_p := by
  /- `dead_forms_outer` gives the form, or puts `α₀` in `Γ₀.frozen ∪ frz(Γ₀, Ω)` (the borrow is
     pinnable, so not inside a fold hiding its chain): `α₀` hidden is not frozen, and a
     frozen-reached `α₀` stays protected after the hide (`frozen ⊆ kill(Γ, γ⃗).live`), against
     `hnp`. -/
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := .base hl hrr
  have hdfo : Env.DeadFormsOuter D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.deadFormsOuter
  rcases hdfo π_b ℓ α₀ τ_p_0 τ_p w hr hpin.not_insideFoldedHidingChain hout with h | hfz
  · exact h
  exfalso
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  rcases Finset.mem_union.mp hfz with hf | hf
  · have hm : α₀ ∈ Ω.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hhid,
        BC.LftCtx.live_sub_lifetimes _ α₀ ((hideBase Γ γs).frozenLive hf)⟩
    rw [hhw.2.1] at hm
    simp at hm
  · obtain ⟨ζ, hζ, hc⟩ := Env.mem_reach.mp hf
    have hconv : ∀ y z, Relation.TransGen (Env.AnchorStep Ω) y z → Relation.TransGen
        (fun ζ η => (ζ, η) ∈ Ω.anchors ∧ (η ∈ Ω.hidden ∨ η ∈ γs)) y z := by
      intro y z h
      induction h with
      | single h => exact .single ⟨h.1, .inl h.2⟩
      | tail _ h ih => exact ih.tail ⟨h.1, .inl h.2⟩
    exact hnp ⟨ζ, hHC.mem_kill_live_of_frozen (hHC.base_frozen ▸ hζ), hconv _ _ hc⟩

/-- **The dead case of the pass** (§3.1 steps 2–3): a dead mutable borrow at an invisible position
    pinnable for its initial lifetime `α₀ ∈ A` is pinned. At a `⊥` region the premise is D1
    (`Value.WellFormed.pinPremise_of_botRegionAlong`). -/
theorem fold_pass_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (hA : A α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b) (hpin : Ω.PinnablePath α₀ π_b) :
    ∃ Ω', Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Env.RlKept Ω Ω' := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  obtain ⟨x, root, hget, hrr, hpa⟩ := fold_pass_root hh hinv hr (hAh α₀ hA) hpin
  by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
  · -- current frame: the endable evidence of BC's `endable(Γ, Ω)`, carried from the root
    have hh₀ : HideCtx (hideBase Γ γs) [] := ⟨by simp, by simp, fun _ _ _ => by simp⟩
    have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω.toBC := fun q hq hmq =>
      BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hend q hq hmq)
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have hρ : EnvRead Ω ⟨π_b.pos, []⟩ root := .base hl (.base rfl rfl)
    have hk := hinv.mutBorrow_killSetW_of_visible hh₀ hall₀ hρ
      ⟨x, root, hget, Value.visibleAlong_nil root⟩ hcur (by simp) hrr (.emptyDead rfl)
    rw [List.toFinset_nil, BC.LftCtx.killSet_empty] at hk
    exact fold_pass_pin hinv hdvp hget hrr hpa hnv hk
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  by_cases hsubj : α₀ ∈ Ω.hidden.toFinset \ Env.prot (hideBase Γ γs) Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ (hideBase Γ γs).frozen ∪ Ω.hidden.toFinset)
  · -- a subject of `frozen_kill_steps`: its dead form is the premise
    have hfks : Env.FrozenKillStepsV1 D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.frozenKillSteps.1
    exact fold_pass_pin hinv hdvp hget hrr hpa hnv
      ((hfks π_b ℓ α₀ none τ_p_0 τ_p w
        ⟨hr, hnv, hsubj, hpin.not_insideFoldedHidingChain⟩).1 (.inl rfl))
  -- otherwise `α₀` is hidden and protected (`α₀ ∈ γ⃗` is live, hence not hidden: a subject)
  have hprot : α₀ ∈ Ω.hidden ∧ α₀ ∈ Env.prot (hideBase Γ γs) Ω := by
    have hnf := hh.not_frozen_of_hidden hhw (hAh α₀ hA)
    rcases hAh α₀ hA with hγ | hhid
    · exfalso
      have hnh : α₀ ∉ Ω.hidden := fun hx =>
        hhw.not_live α₀ hx (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ)))
      exact hsubj (.inr ⟨by unfold Env.OutsideCurFrame; omega, by simp [hnf, hnh]⟩)
    · refine ⟨hhid, ?_⟩
      by_contra hnp
      exact hsubj (.inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hhid, hnp⟩))
  -- G-18: outer frame, `α₀` hidden, protected before the fold and not after it
  exact fold_pass_pin hinv hdvp hget hrr hpa hnv
    (fold_pass_lost hh hinv hget hrr hpin (by unfold Env.OutsideCurFrame; omega) hprot.1 hnp)

/-- **One step of the pass** (§3.1–§3.2): a mutable borrow at an invisible position pinnable for
    its initial lifetime `α₀ ∈ A`, outside the value to fold, is pinned (dead), LOWERed/NORMed then
    pinned (live, region not `⊥`), or wrapped below a `⊥` (live, `⊥` region). Each step removes
    a mutable borrow not below a `⊥`. -/
theorem fold_pass_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hA : A α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b) (hpin : Ω.PinnablePath α₀ π_b)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S) :
    ∃ Ω', Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω' ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
      (Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.openMbCount < Ω.openMbCount)) := by
  cases α with
  | none =>
      obtain ⟨Ω', hstep, hlt, hrk⟩ := fold_pass_dead hh hinv hend hdvp hAh hr hA hnp hnv hpin
      exact ⟨Ω', hstep, .inr ⟨hrk.rl_eq, hlt⟩⟩
  | some a =>
      obtain ⟨x, root, hget, hrr, hpa⟩ := fold_pass_root hh hinv hr (hAh α₀ hA) hpin
      obtain ⟨Ω_n, hstep, hcase⟩ := fold_pass_residual hh hinv hend hdvp hAh hAr hval hacc₀ hget hrr
        hpa hA hnp hnv hpin (by simp) hnU
      rcases hcase with hlt | ⟨hreq, hlt | ⟨hmeq, τ_p', w', hr', hnv', hpin'⟩⟩
      · exact ⟨Ω_n, hstep, .inl hlt⟩
      · exact ⟨Ω_n, hstep, .inr ⟨hreq, hlt⟩⟩
      · have hend' : BC.Env.Endable D Δ.toBC Γ Ω_n.toBC := by rw [hstep.2.2.1]; exact hend
        have hAh' : ∀ a, A a → a ∈ γs ∨ a ∈ Ω_n.hidden := by
          rw [hstep.2.2.2.2.1]; exact hAh
        have hnp' : ¬ Ω_n.ProtAfterHide Γ γs α₀ := by
          rw [Env.protAfterHide_congr hstep.2.2.2.2.1 hstep.2.2.2.2.2.1]; exact hnp
        obtain ⟨Ω', hstep', hlt, hrk⟩ :=
          fold_pass_dead hh hstep.2.1 hend' hstep.2.2.2.1 hAh' hr' hA hnp' hnv' hpin'
        have := hrk.rl_eq
        exact ⟨Ω', hstep.trans hstep', .inr ⟨by omega, by omega⟩⟩

/-- **The fold's pin pass** (§3.1–§3.2), by lexicographic induction on the reserved loans with a
    current and the mutable borrows not below a `⊥`: while a mutable borrow at an invisible position pinnable for its initial lifetime
    `α₀ ∈ A` lies outside the value to fold, take a step of the pass. -/
theorem fold_pass_aux {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) (A H : Lifetime → Prop) (p : BC.Place) :
    ∀ (r n : Nat) (Ω : Env), Ω.rlTrueCount = r → Ω.openMbCount = n →
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω → BC.Env.Endable D Δ.toBC Γ Ω.toBC →
      Env.DeadVisiblePinnedP A Ω → (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      (∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) →
      ∀ {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId}, Env.FoldHval Γ γs π τ' σ Ω →
      (∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π) →
      ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        Ω₁.FoldPassDone (fun a => A a ∧ ¬ Ω₁.ProtAfterHide Γ γs a)
          (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω₁ p .mut v π_U →
          ∃ S : PathElems, π_b = π_U ++ S) ∧
        Env.DeadRightDone_m59D D Δ (hideBase Γ γs) H Ω₁ := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hr₀ hn hinv hend hdvp hAh hAr π τ' σ hval hacc₀
  by_cases hdone : Ω.FoldPassDone (fun a => A a ∧ ¬ Ω.ProtAfterHide Γ γs a)
      (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
  · /- P-WRAP-C (round m59): once no borrow of the pass's own selection is left, the borrows
       selected by DEAD-RIGHT-F (`Env.DeadRightDone_m59D`) are rewritten, one step lowering
       `openMbCount` and keeping `rlTrueCount` (`deadRight_step_m59D`). -/
    by_cases hdr : Env.DeadRightDone_m59D D Δ (hideBase Γ γs) H Ω
    · exact ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
        fun _ _ _ _ => Env.FoldPassCarryZ.refl Ω, fun _ _ h => h, .refl⟩, hdone, hdr⟩
    obtain ⟨Ω', hstep, hlt, hreq, -⟩ := deadRight_step_m59D hinv hdvp hdr
    have hend' : BC.Env.Endable D Δ.toBC Γ Ω'.toBC := by rw [hstep.2.2.1]; exact hend
    have hacc' : ∃ τ, BC.Env.PlaceProj Γ Ω'.toBC p .mut τ π := by rw [hstep.2.2.1]; exact hacc₀
    have hAh' : ∀ a, A a → a ∈ γs ∨ a ∈ Ω'.hidden := by rw [hstep.2.2.2.2.1]; exact hAh
    have hAr' : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω'.anchors ∧ (x ∈ Ω'.hidden ∨ x ∈ γs)) γ a := by
      simp only [hstep.2.2.2.2.1, hstep.2.2.2.2.2.1]
      exact hAr
    obtain ⟨Ω₁, hstep₁, hdone₁⟩ := ih _ (hn ▸ hlt) Ω' (hreq.trans hr₀) rfl hstep.2.1 hend'
      hstep.2.2.2.1 hAh' hAr' (hstep.foldHval hval) hacc'
    exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩
  · simp only [Env.FoldPassDone, not_forall] at hdone
    obtain ⟨π_b, ℓ, α₀, α, τ_p_0, τ_p, w, hr, ⟨hA, hnp⟩, hnv, hpin, hnU⟩ := hdone
    obtain ⟨Ω', hstep, hlt⟩ := fold_pass_step hh hinv hend hdvp hAh hAr hval hacc₀ hr hA hnp hnv hpin
      (fun h => by
        obtain ⟨π_U, v, hpl, hn⟩ := hnU
        exact hn (h π_U v hpl))
    have hend' : BC.Env.Endable D Δ.toBC Γ Ω'.toBC := by rw [hstep.2.2.1]; exact hend
    have hacc' : ∃ τ, BC.Env.PlaceProj Γ Ω'.toBC p .mut τ π := by rw [hstep.2.2.1]; exact hacc₀
    have hAh' : ∀ a, A a → a ∈ γs ∨ a ∈ Ω'.hidden := by rw [hstep.2.2.2.2.1]; exact hAh
    have hAr' : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω'.anchors ∧ (x ∈ Ω'.hidden ∨ x ∈ γs)) γ a := by
      simp only [hstep.2.2.2.2.1, hstep.2.2.2.2.2.1]
      exact hAr
    rcases hlt with hlt | ⟨hreq, hlt⟩
    · obtain ⟨Ω₁, hstep₁, hdone₁⟩ := ihr _ (hr₀ ▸ hlt) _ Ω' rfl rfl hstep.2.1 hend'
        hstep.2.2.2.1 hAh' hAr' (hstep.foldHval hval) hacc'
      exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩
    · obtain ⟨Ω₁, hstep₁, hdone₁⟩ := ih _ (hn ▸ hlt) Ω' (hreq.trans hr₀) rfl hstep.2.1 hend'
        hstep.2.2.2.1 hAh' hAr' (hstep.foldHval hval) hacc'
      exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩

end BorrowCheck.LLBCA

end
