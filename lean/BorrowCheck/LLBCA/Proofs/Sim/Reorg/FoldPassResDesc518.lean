module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ResDesc515
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ResWrap518
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassViaMB362
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassWAcc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassInvisible
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FoldPassBad
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesAct116
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ChainWrapK476

/-!
# The fold pass through live reservations: X1 / X3 (round m518B, RR3 of R-RES)

`reports/bc3-wB-m518.md`; plan R-RES of investigator m515I (`reports/bc3-wI-m515.md`, FP-3 / FP-4).

The pass's candidates — the X6 `⊥`-wrap `Env.FoldCurBotWrap_m326A`, the fold-field WRAP-V
`Env.FoldWrapVAnyCand_m433A`, NORM `Value.NormReadyGuarded_m171C` — are stated on LOAN SPINES of a
fold field (which cross live reservations `RL(true)`) with LLBCα `Write`s; what stopped at the first
reservation was only the producer, the descent. With RES-DESC (`Value.resDesc_m515I`, `Write`-based
rebuild) this file supplies the producers:

* `Env.wrapViaMB_coreJW_m518B` / `Env.nodeJCandW_m518B` — `Env.wrapViaMB_coreJ_m410I` /
  `Env.nodeJCand_m461A` with the node at a LOAN-SPINE prefix and a `Write`-based rebuild (the node
  may lie in the current of a crossed reservation).
* `Env.resLive_m518B` — a crossed reservation's loan lifetime is live (well-formedness `β₀ ≤ β`,
  validity `β₀` live); so `Env.s1Cand_m518B`: a Subtype-Bot / Dead-Right node above the subject with
  no mutable borrow on its `SLPathFP` continuation has a BOX before the first live reservation below
  it (a live reservation is not forgettable outside an indirection) — WRAP-BOX
  (`Env.wrapIdxCoreW_m518B`); and `Env.resX2WrapV_m518B`: WRAP-V-RES at an X2 crossing at ANY depth.
* **`fold_pass_resDesc_m518B`** — for a current-frame subject `M` at a loan spine `R` of the field of
  an unanchored fold `K` (the X1 / X3 shape when `R` crosses a live reservation), every outcome of
  RES-DESC is a pass candidate (X6 `⊥`-wrap, WRAP-V, NORM) or the leftover `Env.PassResLeft_m518B`:
  HID-BELOW-VIEW at an INVISIBLE `K` (VIS-NO-HBV refutes it at a visible one,
  `fold_pass_visNoHbvR_m518B`), or X2 at a crossed reservation whose latest future is not
  forgettable inside (m445C's side condition).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### The (R) candidate as the pass's X6 candidate -/

/-- An (R) candidate of the field at a loan-spine prefix of the current-frame subject's path is the
    pass's X6 `⊥`-wrap candidate (`Env.FoldWrapCandR_m230I.curBotWrap_m461A`'s twin). -/
theorem Env.FoldWrapCandR_m230I.curBotWrap_m518B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {root : Value} {π_b : Path} {Q P S : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {f c : Value} {τ_b : BC.Ty} {f' : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (hπ : π_b.projs = Q ++ .field k :: (P ++ S))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (h : Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs none k f P c τ_b f') :
    Env.FoldCurBotWrap_m326A D Δ Γ Ω root π_b := by
  obtain ⟨hW, hrc, hwc, hforg, hcomp, hτb, hre⟩ := h
  exact ⟨Q, P, S, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, c, τ_b, f', hcur, hπ, hrK, hf, hW, hrc, hwc,
    hcomp, hτb, hforg, fun T_d hT hk' => by simpa only [BC.LftCtx.killOpt] using hre T_d hT hk'⟩



/-! ### The pass's analysis of RES-DESC -/

/-- **(F′) "live image not hidden" is vacuous at the hide** (`Env.foldPass_liveBelowView_vacuous_m246C`
    of `FoldPassRun.lean`, local copy: that file imports this one). -/
theorem Env.foldPass_liveBelowView_vacuous_m518B {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω) (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ a : Lifetime} (hα₀ : Env.FoldHidden γs Ω α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀)) {β : Lifetime}
    (hβ : β ∈ (Γ.kill γs.toFinset).live)
    (hle : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some β) (some a)) : False := by
  obtain ⟨hβΓ, hβγ⟩ := hh.mem_kill_live.mp hβ
  rcases Env.foldPass_liveLe_cases hh hhw hup hγ_up hα₀ (hle.trans haα) with hd | hp | ⟨ζ, hζ, hζh⟩
  · cases hd with
    | emptyDead h => cases h
    | dead h hn =>
        cases h
        exact hn ((Env.hctx_live_mem_iff _ Ω β).mpr (.inl (hh.base_live.mpr hβΓ)))
  · exact hnp hp
  · cases hζ
    rcases hζh with hγ | hh'
    · exact hβγ hγ
    · exact hhw.not_live β hh' (hh.base_live.mpr hβΓ)

/-- **VIS-NO-HBV from NORM-goodness, on the composite** (`Env.visNoHbv_normOK_m460A`'s twin). -/
theorem Env.visNoHbvR_normOK_m518B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} (hHd : ∀ γ, Hd γ → γ ∈ Γh.live) {Α : BC.LftSet} {v : Value}
    {τ : BC.Ty} {P : PathElems} {u : BC.Ty} {a : Lifetime} (hA : BC.NormIdxOK Γh a Α)
    (hτ : ∀ y ∈ τ.lifetimes, ¬ BC.NormBad Γh a (some y)) :
    ¬ Env.HidBelowViewR_m515I D Δ Γh Hd Α v τ P u a :=
  Env.visNoHbvR_core_m515I
    (fun μ hμ γ hγ hγa hγμ => hA μ hμ ⟨γ, hHd γ hγ, hγa, hγμ⟩)
    (fun l hl γ hγ hγa hγl => hτ l hl ⟨γ, hHd γ hγ, hγa, hγl⟩)
    (fun γ hγ hle => BC.LftLiveOpt.not_le_none
      (show BC.LftLiveOpt Γh (some γ) from hHd γ hγ) hle)

/-- **VIS-NO-HBV in the fold pass, on the composite** (`fold_pass_visNoHbv_m460A`'s twin: the
    composite's reached outcome is tracked by the target's lifetimes and the index bound, which is
    all VIS-NO-HBV reads): below a VISIBLE unanchored fold `K`, no HID-BELOW-VIEW through
    reservations. -/
theorem fold_pass_visNoHbvR_m518B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    {Q₀ R : PathElems} {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hP : π_b.projs = Q₀ ++ .field k :: R)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hvQ₀ : root.VisibleAlong Q₀)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {v : Value} {P : PathElems} {u : BC.Ty} :
    ¬ Env.HidBelowViewR_m515I D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) (Env.FoldHidden γs Ω)
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) v
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P u a := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  obtain ⟨r', hvr', hKr', halpha, hlr', hsub'⟩ :=
    fold_pass_wacc_root hh hinv hval hacc₀ hget hcur hrr hnU hP hK hvQ₀
  have hfolds₀ : (ηs, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK)
  have hK₀lf : ∀ y ∈ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := fun y hy =>
    Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmem
      (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' hy))
      (hsub' (Read.toBC_lifetimes_subset hKr' hvr' hy))
  have hfield₀ := Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfolds₀
    hK₀lf hk'
  have hΑ₀ : BC.NormIdxOK (Env.hctx (hideBase Γ γs) Ω) a
      (Value.alphaAt (Env.hctx (hideBase Γ γs) Ω) ∅ root Q₀) := by
    rw [← halpha]
    exact Env.foldPass_alphaAt_normIdxOK_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmem Q₀ hvr'
      hlr' hsub'
  refine Env.visNoHbvR_normOK_m518B (fun γ hγ => ?_) hΑ₀ hfield₀
  rcases hγ with hγs | hγh
  · exact (Env.hctx_live_mem_iff _ Ω γ).mpr
      (.inl (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγs))))
  · exact (Env.hctx_live_mem_iff _ Ω γ).mpr (.inr hγh)

/-- Proof-only (round m518B, RR3): **the leftover of the fold pass's analysis of RES-DESC** at a
    subject `M` read along a loan spine `R` of the field `k` (value `f`) of an unanchored folded
    value `K` read at `Q₀` (the X1 / X3 shape when `R` crosses a live reservation):
    (L1) HID-BELOW-VIEW at `M`'s reached image through the composite (`Env.HidBelowViewR_m515I`,
    `Hd = Env.FoldHidden γs Ω`) below an INVISIBLE `K`;
    (L3) X2 at a crossed reservation (`BC.ResX2_m515I`, with its rebuild) whose latest future is
    not forgettable inside (WRAP-V-RES's remaining side condition, m445C; otherwise
    `Env.resX2WrapV_m518B` — the loan lifetime's liveness is automatic, `Env.resLive_m518B`).
    The Subtype-Bot / Dead-Right node judgements, (S1) included, are all candidates
    (`Env.s1Cand_m518B`). -/
def Env.PassResLeft_m518B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (γs : List Lifetime)
    (Ω : Env) (root : Value) (π_b : Path) : Prop :=
  ∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (f : Value)
    (T_d : BC.TypeDecl),
    π_b.projs = Q₀ ++ .field k :: R ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.LoanSpineAlong false R ∧ D.HasTypeDecl T T_d ∧
    ∃ _hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      (∃ (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        Read f R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
        Env.HidBelowViewR_m515I D Δ.toBC (Env.hctx Γ Ω) (Env.FoldHidden γs Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R
          (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a ∧ ¬ root.VisibleAlong Q₀) ∨
      (∃ (P₁ P₂ : PathElems) (ℓ' : LoanId) (a₀ : Lifetime) (a' : Option Lifetime) (σ_p : BC.Ty)
          (w' : Value) (vis : Bool) (b₀ : Lifetime) (b : Option Lifetime) (σ_f : BC.Ty)
          (σs : List BC.Ty) (t : BC.Ty) (Α' : BC.LftSet),
        R = P₁ ++ .loan :: P₂ ∧ Read f P₁ (.resLoan true ℓ' a₀ a' σ_p w' vis b₀ b σ_f σs) ∧
        BC.ResX2_m515I D Δ.toBC (Env.hctx Γ Ω) a' σ_p w'.toBC b (latestFuture σ_f σs) Α' t ∧
        ¬ BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ true (latestFuture σ_f σs) ∧
        BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t ∧
        ∀ N' f', Write f P₁ N' f' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N'.toBC t →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])

/-- **The fold pass through live reservations** (round m518B, RR3 of R-RES; FP-3 / FP-4 of
    `reports/bc3-wI-m515.md`): for a current-frame subject `M = MB(ℓ, α₀, a, …)` read along a loan
    spine `R` (no activated node) of the field `k` of an unanchored folded value read at `Q₀`, every
    outcome of RES-DESC (`Value.resDesc_of_wf_m515I`) is a pass candidate — the X6 `⊥`-wrap
    (WRAP-MB at the first mutable borrow below a Bot / Dead-Right node, `M` itself at a reached
    Bot / Dead-Right), the fold-field WRAP-V (RightForget at a live region), NORM (the normed `M`
    re-checks through every crossed reservation's congruence) — or the leftover
    `Env.PassResLeft_m518B`. HID-BELOW-VIEW below a VISIBLE `K` is refuted
    (`fold_pass_visNoHbvR_m518B`). -/
theorem fold_pass_resDesc_m518B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    {Q₀ R : PathElems} {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {f : Value}
    (hP : π_b.projs = Q₀ ++ .field k :: R)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hls : f.LoanSpineAlong false R) :
    Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b ∨
      Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs ∨
      root.NormReadyGuarded_m171C D Δ (hideBase Γ γs) Ω π_b.pos
        (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
          a ∈ Ω.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
      Env.PassResLeft_m518B D Δ (hideBase Γ γs) γs Ω root π_b := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  have hlive : ∀ γ ∈ (Env.hctx (hideBase Γ γs) Ω).live,
      BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some γ) (some a) → Env.FoldHidden γs Ω γ := by
    intro γ hγ hle
    rcases (Env.hctx_live_mem_iff _ Ω γ).mp hγ with hb | hhid
    · by_cases hγs : γ ∈ γs
      · exact .inl hγs
      · exact (Env.foldPass_liveBelowView_vacuous_m518B hh hhw hup hγ_up hα₀ hnp haα
          (hh.mem_kill_live.mpr ⟨hh.base_live.mp hb, hγs⟩) hle).elim
    · exact .inr hhid
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: R) := hP ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem) hQ₀
  have hrM : Read vs[k] R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hP] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkv, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  obtain ⟨T_d, hT, hk', hout⟩ := Value.resDesc_of_wf_m515I hD hwfK hkv hls hrM
  have hwfK₀ := hwfK
  obtain ⟨T_d₁, hT₁, -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
  cases hT.unique hT₁
  have hfty : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  set Γh := Env.hctx (hideBase Γ γs) Ω with hΓh
  set τk := (T_d.fieldTypesExists n αs τs (ηs.map some))[k] with hτk
  set Α₀ := Value.alphaAt Γh ∅ root Q₀ with hΑ₀
  /- a node judgement at a loan-spine prefix: always a candidate (WRAP-V, WRAP-MB, WRAP-BOX) -/
  have hnode : ∀ (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet), R = R₁ ++ R₂ →
      Read vs[k] R₁ N →
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨ BC.SubtypeTF.DescTgt_m186B D Δ.toBC τk t) →
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t →
      (∀ N' f', Write vs[k] R₁ N' f' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
        BC.SubtypeTF D Δ.toBC Γh Α₀ f'.toBC τk) →
      Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b ∨
        Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs := by
    intro R₁ R₂ N t Α' hR hrN hDesc hj hrb
    have hls₁ : vs[k].LoanSpineAlong false R₁ := by
      rw [hR] at hls
      exact Value.LoanSpineAlong.prefix_m518B hls
    rcases Env.nodeJCandW_m518B (R₂ := R₂) hwf hhw hget hQ₀ hK (List.getElem?_eq_getElem hkv)
        hls₁ hrN hT hk' hDesc hj hrb with hfwv | ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ |
      ⟨hshape, hnm⟩
    · refine .inr ?_
      rw [hP, hR]
      exact hfwv
    · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK
        (List.getElem?_eq_getElem hkv) hcand)
      rw [hP, hR, hR₂, List.append_assoc]
    · /- (S1): a box between `N` and the first live reservation below it (WRAP-BOX) -/
      obtain ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ := Env.s1Cand_m518B hwf hhw hget hQ₀ hK
        (List.getElem?_eq_getElem hkv) (hR ▸ hls) (hR ▸ hrM) hrN hT hk' hj hshape hrb hnm
      refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK
        (List.getElem?_eq_getElem hkv) hcand)
      rw [hP, hR, hR₂, List.append_assoc]
  /- a node judgement AT `M` (a mutable borrow): never the leftover -/
  have hnodeM : ∀ (t : BC.Ty) (Α' : BC.LftSet),
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨ BC.SubtypeTF.DescTgt_m186B D Δ.toBC τk t) →
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC t →
      (∀ N' f', Write vs[k] R N' f' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
        BC.SubtypeTF D Δ.toBC Γh Α₀ f'.toBC τk) →
      Env.FoldCurBotWrap_m326A D Δ (hideBase Γ γs) Ω root π_b ∨
        Env.FoldWrapVAnyCand_m433A D Δ (hideBase Γ γs) Ω root π_b.projs := by
    intro t Α' hDesc hj hrb
    have hls₁ : vs[k].LoanSpineAlong false R := hls
    rcases Env.nodeJCandW_m518B (R₂ := []) hwf hhw hget hQ₀ hK (List.getElem?_eq_getElem hkv)
        hls₁ hrM hT hk' hDesc hj hrb with hfwv | ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ |
      ⟨-, hnm⟩
    · refine .inr ?_
      rw [hP]
      simpa only [List.append_nil] using hfwv
    · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK
        (List.getElem?_eq_getElem hkv) hcand)
      rw [hP, List.nil_eq_append_iff.mp hR₂ |>.1, List.nil_eq_append_iff.mp hR₂ |>.2]
      simp
    · exact (hnm ⟨[], [], [], ℓ, α₀, some a, τ_p_0, τ_p, w, rfl, .nil, .base rfl rfl⟩).elim
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  rcases hout with ⟨N, t, Α', hrN, hst, htg, hT', hB, hrb⟩ |
    ⟨R₁, R₂, N, t, Α', hR, hrN, hj, htg, hT', hB, hrb⟩ |
    ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, t, Α', hR, hrRL, hx2, htg, hT', hB, hrb⟩
  · /- `M` reached -/
    cases Read.det hrN hrM
    rw [hto] at hst
    rcases BC.SubtypeTF.reachedMBTr_m460A (σ := .mutBorrow (some a : Option Lifetime) τ_p w.toBC)
        (P := []) (τ := t) (Α := Α') _ (Nat.lt_succ_self t.size) hst .refl .nil .refl
        (fun w' σ' hr hw => by cases hr; exact hw) with
      ⟨A, Α'', hjb, hrbb⟩ | ⟨ρ, τ'', Α'', hρ, hkill, hfg, hrbr⟩ |
      ⟨t', Α'', htg', hrb', ⟨⟨β, τ'', rfl, hd⟩, hfB, hcomp⟩⟩ |
      ⟨β, P, C, Α'', hjc, htg', hT'', hB'', hrb'⟩
    · /- reached at a `⊥`: WRAP of `M` -/
      rcases hnodeM (.bot A) Α'' (.inl ⟨A, rfl⟩) (.inl ⟨A, rfl, by rw [hto]; exact hjb⟩)
          (fun N' f' hw hN' => hrb N' f' hw (hrbb _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · /- RightForget at a live region at `M`: WRAP-V of `M` -/
      rcases hnodeM _ Α'' (.inr (.inl ⟨ρ, τ'', rfl⟩))
          (.inr (.inl ⟨ρ, τ'', rfl, hρ, by rw [hto]; exact hkill, by rw [hto]; exact hfg⟩))
          (fun N' f' hw hN' => hrb N' f' hw (hrbr _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · /- SharedBorrow-Dead-Right at `M`: WRAP of `M` -/
      rcases hnodeM _ Α'' (.inr (.inr (htg.trans htg')))
          (.inr (.inr ⟨.inr ⟨β, τ'', rfl, hd⟩, by rw [hto]; exact hfB, by rw [hto]; exact hcomp⟩))
          (fun N' f' hw hN' => hrb N' f' hw (hrb' _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · /- a mutable-borrow target: HID-BELOW-VIEW, Dead-Right, or NORM -/
      have htgM := htg.trans htg'
      have hPwf : P.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp (htgM.1 hD hfty)).2.1
      have hlt : (BC.Ty.mutBorrow β P C).lifetimes ⊆ τk.lifetimes :=
        hT''.lifetimes_subset.trans hT'
      have hBM : BC.LftSet.ArlBound Γh Α₀ τk Α'' := BC.LftSet.ArlBound.trans hB hB'' hT'
      rcases BC.SubtypeTF.reachedCongr_m413B hjc hPwf hlive with hbv | ⟨hβ, hfg, hcomp⟩ | hN
      · by_cases hvis : root.VisibleAlong Q₀
        · exact (fold_pass_visNoHbvR_m518B hh hinv hγ_up hU_vis hAh hAr hval hacc₀ hget hrr hA hnp hnU hcur
            hP hK hvis hk' ⟨β, P, C, Α'', hjc, htgM, hlt, hBM,
              fun N' f' hw hN' => hrb N' f' hw (hrb' _ _ .nil hN'), hbv⟩).elim
        · exact .inr (.inr (.inr ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, φ, vs[k], T_d, hP, hK,
            List.getElem?_eq_getElem hkv, hls, hT, hk', .inl ⟨ℓ, α₀, a, τ_p_0, τ_p, w, hrM,
              ⟨β, P, C, Α'', by rw [hto]; exact hjc, htgM, hlt, hBM,
                fun N' f' hw hN' => hrb N' f' hw (hrb' _ _ .nil hN'), hbv⟩, hvis⟩⟩))
      · rcases hnodeM _ Α'' (.inr (.inr htgM))
            (.inr (.inr ⟨.inl ⟨β, P, C, rfl, hβ⟩, by rw [hto]; exact hfg,
              by rw [hto]; exact hcomp⟩))
            (fun N' f' hw hN' => hrb N' f' hw (hrb' _ _ .nil hN')) with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · /- the NORM of `M` re-checks the field: NORM-ready, guarded in the current frame -/
        obtain ⟨f', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
        refine .inr (.inr (.inl (Value.NormReadyGuarded_m171C.of_cur hcur
          ⟨Q₀, k, R, T, n, αs, θ₀, τs, vs, ηs, none, φ, vs[k], f', false, hP, hK,
            List.getElem?_eq_getElem hkv, hls, (fun h => by cases h),
            fun _ _ _ _ _ _ _ _ _ hle => absurd hle (Nat.not_le_of_lt hcur), hW,
            fun T_d' hT₂ _ => ?_⟩)))
        cases hT.unique hT₂
        simp only [BC.LftCtx.killOpt]
        exact (hrb _ _ hW (hrb' _ _ .nil (by rw [hton]; exact hN))).toSubtype
  · /- a node judgement at a prefix -/
    rcases hnode R₁ R₂ N t Α' hR hrN (.inr (.inr htg)) hj hrb with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · /- X2 at a crossed reservation: WRAP-V-RES when its side conditions hold, else (L3) -/
    have hls₁ : vs[k].LoanSpineAlong false P₁ := by
      rw [hR] at hls
      exact Value.LoanSpineAlong.prefix_m518B hls
    obtain ⟨b', rfl, hb'⟩ := Env.resLive_m518B hwf hget hQ₀ hK (List.getElem?_eq_getElem hkv) hls₁
      hrRL
    by_cases hff : BC.Forgettable D Δ.toBC Γh ∅ true (latestFuture σ_f σs)
    · refine .inr (.inl ?_)
      rw [hP, hR]
      exact Env.resX2WrapV_m518B hwf hhw hget hQ₀ hK (List.getElem?_eq_getElem hkv) hls₁ hrRL hT
        hk' hx2 hrb hx2.recheck BC.LftLe.refl hb' hff
    · exact .inr (.inr (.inr ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, φ, vs[k], T_d, hP, hK,
        List.getElem?_eq_getElem hkv, hls, hT, hk', .inr ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis,
          b₀, some b', σ_f, σs, t, Α', hR, hrRL, hx2, hff, htg, hrb⟩⟩))

end BorrowCheck.LLBCA
