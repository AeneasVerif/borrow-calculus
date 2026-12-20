module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActDefs
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks

/-!
# The End kit across the steps of an End run (round m200B, port of m196C)

Port of investigator m196C's kernel-checked scratch (`reports/bc3-wC-m196.md` cp. 2, cp. 6, plan
round E1; `Tests/M196CKitCarryScratch.lean` of tree `w4`), additive. The record itself,
`Env.EndKit_m196C`, its entry `Env.SimInvariant.endKit_m196C` and the exit
`Env.SimInvariantPending.toSimInvariant_exit_m196C` are in `EndPins.lean`. Here:
- the kill-step half of the kit borrow by borrow (`Env.KitAt_m196C`, `Env.EndKS_m196C`,
  `Env.endKS_iff_m196C`) and its one per-step lemma `Env.EndKS_m196C.step` for the steps that keep
  `Γ^Ω`, the hidden lifetimes and the protected sets (the exit pass and the post-phase walk): a step
  owes the three kill-step facts only at its FRESH live borrows;
- the landing half across the spine-cutting writes, on the bare stored clauses (no
  `Env.SimInvariant` of the source, which no state of an End run has):
  `Env.landingOuter_pin_m196C`, `Env.landingOuter_botWrap_m196C`, `Env.landingOuter_deadWrap_m196C`.
Round m216A: the exit pass carries the kit (rounds E2 / E3): the visibility-free step lemmas
(`Env.VisNS_m216A`, `…stepV_m216A`), the same-fold-write and wrap kernels, and the pins
(`Env.EndKit_m196C.endPins_m216A`) are here; the live steps in `EndKitExit216.lean`. -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The kill-step half, per borrow -/

/-- The kill-step facts (F-OUT2 live half, P2-K, F‴ₕ and, since round m287A, P2-K-H) at ONE live
    mutable borrow (P2-K in its gate-free form P2-K-W since round m278B). -/
def Env.KitAt_m196C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (q : Path)
    (α₀ a : Lifetime) (τ_p : BC.Ty) (w : Value) : Prop :=
  (¬ Ω.InsideFoldedHidingChain q α₀ → Ω.OutsideCurFrame q → ¬ Ω.VisiblePath q →
      α₀ ∈ Ω.hidden.toFinset → α₀ ∈ Env.prot Γ Ω → α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p) ∧
    (¬ Ω.VisiblePath q → Ω.OutsideCurFrame q → α₀ ∈ Ω.hidden.toFinset →
      a ∉ Ω.hidden.toFinset → a ∉ Γ.frozen →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p) ∧
    (¬ Ω.VisiblePath q → a ≠ α₀ →
      ((α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q α₀) ∨
       (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q a)) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p) ∧
    (Ω.OutsideCurFrame q → ¬ Ω.VisiblePath q →
      a ∈ Ω.hidden.toFinset → a ∈ Env.prot Γ Ω → a ∉ Env.frz Γ Ω → a ≠ α₀ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p)

/-- The kill-step half of the kit, borrow by borrow. -/
def Env.EndKS_m196C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Env.KitAt_m196C D Δ Γ Ω q α₀ a τ_p w

/-- It is exactly the KS conjuncts (`Env.SimKitKS`, P2-K-H included since round m287A) and F‴ₕ. -/
theorem Env.endKS_iff_m196C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} :
    Env.EndKS_m196C D Δ Γ Ω ↔
      Env.SimKitKS D Δ Γ [] Ω ∧ Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5 h6
      exact (h q ℓ α₀ a τ0 τp w hr).1 h1 h2 h3 h4 h5 h6
    · intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5
      exact (h q ℓ α₀ a τ0 τp w hr).2.1 h1 h2 h3 h4 h5
    · intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5 h6
      exact (h q ℓ α₀ a τ0 τp w hr).2.2.2 h1 h2 h3 h4 h5 h6
    · intro q ℓ α₀ a τ0 τp w hr h1 h2 h3
      exact (h q ℓ α₀ a τ0 τp w hr).2.2.1 h1 h2 h3
  · rintro ⟨⟨h1, h2, h4⟩, h3⟩ q ℓ α₀ a τ0 τp w hr
    exact ⟨h1 q ℓ α₀ a τ0 τp w hr, h2 q ℓ α₀ a τ0 τp w hr, h3 q ℓ α₀ a τ0 τp w hr,
      h4 q ℓ α₀ a τ0 τp w hr⟩

/-- **The per-step preservation lemma of the kill-step half** (one lemma for every step of an End
    run that keeps `Γ`, the hidden context and the protected sets — every step of the exit pass and
    of the post-phase walk): each live mutable borrow of the target is either KEPT (a borrow of the
    source at the same position with the same signature and the same BC view of its content, not
    more visible and not leaving a fold hiding its chain — `Env.FksFresh`'s notion with
    `Env.PosKept`), or the step supplies the three facts at it (`hstep`'s right disjunct: the
    FRESH borrows). -/
theorem Env.EndKS_m196C.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Env.EndKS_m196C D Δ Γ Ω)
    (hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω) (hhid : Ω₁.hidden = Ω.hidden)
    (hprot : Env.prot Γ Ω₁ = Env.prot Γ Ω)
    (hfrz : Env.frz Γ Ω₁ = Env.frz Γ Ω)
    (hout : ∀ q, Ω₁.OutsideCurFrame q → Ω.OutsideCurFrame q)
    (hstep : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
          (¬ Ω₁.VisiblePath q → ¬ Ω.VisiblePath q) ∧
          (∀ y, Ω.InsideFoldedHidingChain q y → Ω₁.InsideFoldedHidingChain q y)) ∨
        Env.KitAt_m196C D Δ Γ Ω₁ q α₀ a τ_p w) :
    Env.EndKS_m196C D Δ Γ Ω₁ := by
  intro q ℓ α₀ a τ0 τp w hr
  rcases hstep q ℓ α₀ a τ0 τp w hr with ⟨w₀, hr₀, hbc, hvis, hifhc⟩ | hf
  · obtain ⟨k1, k2, k3, k4⟩ := h q ℓ α₀ a τ0 τp w₀ hr₀
    have key : ∀ G, HasType D Δ G ∅ w₀ τp → HasType D Δ G ∅ w τp := by
      intro G ht
      unfold HasType at ht ⊢
      rw [hbc]
      exact ht
    refine ⟨fun h1 h2 h3 h4 h5 h6 => ?_, fun h1 h2 h3 h4 h5 => ?_,
      fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 h5 h6 => ?_⟩
    · rw [hctx]
      exact key _ (k1 (fun hc => h1 (hifhc α₀ hc)) (hout q h2) (hvis h3) (by rwa [hhid] at h4)
        (by rwa [hprot] at h5) (by rwa [hfrz] at h6))
    · rw [hctx]
      exact key _ (k2 (hvis h1) (hout q h2) (by rwa [hhid] at h3) (by rwa [hhid] at h4) h5)
    · rw [hctx]
      exact key _ (k3 (hvis h1) h2
        (h3.imp (fun ⟨ha, hb, hc⟩ => ⟨by rwa [hhid] at ha, by rwa [hprot] at hb, fun hi => hc (hifhc α₀ hi)⟩)
          (fun ⟨ha, hb, hc⟩ => ⟨by rwa [hhid] at ha, by rwa [hprot] at hb, fun hi => hc (hifhc a hi)⟩)))
    · rw [hctx]
      exact key _ (k4 (hout q h1) (hvis h2) (by rwa [hhid] at h3) (by rwa [hprot] at h4)
        (by rwa [hfrz] at h5) h6)
  · exact hf

/-! ### The landing half across the spine-cutting writes of the exit (on the BARE clauses) -/

/-- A pinned mutable borrow cuts every spine, is no landing subject, holds no live reservation and
    is no mutable borrow: the pins of policy P are instances of `Env.landingOuterCut_m98I`. -/
theorem Value.pinnedMB_cut_m196C {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {t₁ t₂ t₃ : BC.Ty} {v : Value} :
    (∀ e Y, ¬ (Value.pinnedMutBorrow ℓ α₀ β t₁ t₂ t₃ v).FoldedSpineAlong (e :: Y)) ∧
      (∀ a, ¬ (Value.pinnedMutBorrow ℓ α₀ β t₁ t₂ t₃ v).LandSubjectAt [] a) ∧
      ¬ (Value.pinnedMutBorrow ℓ α₀ β t₁ t₂ t₃ v).HoldsLiveRes ∧
      ∀ ℓ' α₀' α τ_p_0 τ_p w,
        Value.pinnedMutBorrow ℓ α₀ β t₁ t₂ t₃ v ≠ .mutBorrow ℓ' α₀' α τ_p_0 τ_p w := by
  refine ⟨fun e Y hs => ?_, fun a hx => ?_, id, fun _ _ _ _ _ _ h => by cases h⟩
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp [Value.SoftNode] at h

/-- **Both stored landing clauses across a pin**, from the clauses alone. -/
theorem Env.landingOuter_pin_m196C {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path} {old v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime} {t₁ t₂ t₃ : BC.Ty}
    (hll : Env.LoansLandedOuter D Γ Ω) (hpl : Env.PromiseLandedOuter D Γ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ β t₁ t₂ t₃ v) Ω₁)
    (hH : ∀ a, a ∈ Ω₁.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ Ω₁ ∧ Env.PromiseLandedOuter D Γ Ω₁ :=
  Env.landingOuterCut_m98I hll hpl hr hw Value.pinnedMB_cut_m196C.left Value.pinnedMB_cut_m196C.right.left
    Value.pinnedMB_cut_m196C.right.right.left Value.pinnedMB_cut_m196C.right.right.right hH hA

/-- **Both stored landing clauses across a `⊥`-wrap**, from the clauses alone (m193C's lemma took the
    full invariant of the source, which an End run does not have). -/
theorem Env.landingOuter_botWrap_m196C {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path} {old c : Value}
    {τ : BC.Ty} (hll : Env.LoansLandedOuter D Γ Ω) (hpl : Env.PromiseLandedOuter D Γ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π (.bot (some c) τ) Ω₁)
    (hH : ∀ a, a ∈ Ω₁.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ Ω₁ ∧ Env.PromiseLandedOuter D Γ Ω₁ := by
  refine Env.landingOuterCut_m98I hll hpl hr hw (fun e Y hs => ?_) (fun a hx => ?_) id
    (fun _ _ _ _ _ _ h => by cases h) hH hA
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs
  · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp [Value.SoftNode] at h

/-- **Both stored landing clauses across a dead-right wrap** (mutable or shared), from the clauses. -/
theorem Env.landingOuter_deadWrap_m196C {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path} {old d n : Value}
    (hd : d.DeadWrapOf n) (hll : Env.LoansLandedOuter D Γ Ω) (hpl : Env.PromiseLandedOuter D Γ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π d Ω₁)
    (hH : ∀ a, a ∈ Ω₁.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ Ω₁ ∧ Env.PromiseLandedOuter D Γ Ω₁ := by
  rcases hd with ⟨β, t₁, t₂, rfl⟩ | ⟨β, t, rfl⟩
  · refine Env.landingOuterCut_m98I hll hpl hr hw (fun e Y hs => ?_) (fun a hx => ?_) id
      (fun _ _ _ _ _ _ h => by cases h) hH hA
    · cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hs
    · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
      · cases h
      · cases h
      · cases h
      · simp [Value.SoftNode] at h
  · refine Env.landingOuterCut_m98I hll hpl hr hw (fun e Y hs => ?_) (fun a hx => ?_) id
      (fun _ _ _ _ _ _ h => by cases h) hH hA
    · cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hs
    · rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
      · cases h
      · cases h
      · cases h
      · simp [Value.SoftNode] at h

/-! ### The kill-step half across the exit pass's steps: the two general step lemmas (round m213A)

Port of `Env.EndKS_m209C.stepT` / `.stepR` (`reports/bc3-wC-m209.md` Checkpoint 2, kernel-checked in
`Tests/M209CStatementsScratch.lean` of tree `w4`), stated on `Env.EndKS_m196C` (of which
`Env.EndKS_m209C` was a copy). -/

/-- **The per-step lemma, typing-transfer form** (round m209C, kernel-checked in `Tests/M209CStatementsScratch.lean`; ported in round m213A;
    generalizes `Env.EndKS_m196C.step`, whose kept
    disjunct asks `w.toBC = w₀.toBC`): a live borrow of the target is CARRIED — a borrow of the
    source at the same position and signature whose typings against the promise transfer in every
    killed context of `Γ^Ω`, not more visible, not leaving a fold hiding its chain — or the step
    supplies the kit at it. The crossed borrows of ActLOWER, DEMOTE, WRAP-V, W-DR, of the kept-form
    activated WRAP and of the kept disjunct of the gap forms are carried in this sense. -/
theorem Env.EndKS_m196C.stepT_m209C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Env.EndKS_m196C D Δ Γ Ω)
    (hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω) (hhid : Ω₁.hidden = Ω.hidden)
    (hprot : Env.prot Γ Ω₁ = Env.prot Γ Ω)
    (hfrz : Env.frz Γ Ω₁ = Env.frz Γ Ω)
    (hout : ∀ q, Ω₁.OutsideCurFrame q → Ω.OutsideCurFrame q)
    (hstep : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
          (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
            HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) ∧
          (¬ Ω₁.VisiblePath q → ¬ Ω.VisiblePath q) ∧
          (∀ y, Ω.InsideFoldedHidingChain q y → Ω₁.InsideFoldedHidingChain q y)) ∨
        Env.KitAt_m196C D Δ Γ Ω₁ q α₀ a τ_p w) :
    Env.EndKS_m196C D Δ Γ Ω₁ := by
  intro q ℓ α₀ a τ0 τp w hr
  rcases hstep q ℓ α₀ a τ0 τp w hr with ⟨w₀, hr₀, key, hvis, hifhc⟩ | hf
  · obtain ⟨k1, k2, k3, k4⟩ := h q ℓ α₀ a τ0 τp w₀ hr₀
    refine ⟨fun h1 h2 h3 h4 h5 h6 => ?_, fun h1 h2 h3 h4 h5 => ?_,
      fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 h5 h6 => ?_⟩
    · rw [hctx]
      exact key _ (k1 (fun hc => h1 (hifhc α₀ hc)) (hout q h2) (hvis h3) (by rwa [hhid] at h4)
        (by rwa [hprot] at h5) (by rwa [hfrz] at h6))
    · rw [hctx]
      exact key _ (k2 (hvis h1) (hout q h2) (by rwa [hhid] at h3) (by rwa [hhid] at h4) h5)
    · rw [hctx]
      exact key _ (k3 (hvis h1) h2
        (h3.imp (fun ⟨ha, hb, hc⟩ => ⟨by rwa [hhid] at ha, by rwa [hprot] at hb, fun hi => hc (hifhc α₀ hi)⟩)
          (fun ⟨ha, hb, hc⟩ => ⟨by rwa [hhid] at ha, by rwa [hprot] at hb, fun hi => hc (hifhc a hi)⟩)))
    · rw [hctx]
      exact key _ (k4 (hout q h1) (hvis h2) (by rwa [hhid] at h3) (by rwa [hprot] at h4)
        (by rwa [hfrz] at h5) h6)
  · exact hf

/-- **The per-step lemma, relocation form** (round m209C; ported in round m213A) (the borrows a `⊥`-wrap, a dead wrap or a WRAP-V moves
    below its new node, and every carried borrow): the source borrow may sit at another path `q₀`;
    the gates of the target position imply those of the source position, the visibility one only
    for a hidden initial lifetime (a borrow visible in the source and buried by the step has an
    initial lifetime that is not hidden in an outer frame, `outer_frozen`). -/
theorem Env.EndKS_m196C.stepR_m209C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Env.EndKS_m196C D Δ Γ Ω)
    (hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω) (hhid : Ω₁.hidden = Ω.hidden)
    (hprot : Env.prot Γ Ω₁ = Env.prot Γ Ω)
    (hfrz : Env.frz Γ Ω₁ = Env.frz Γ Ω)
    (hstep : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (∃ q₀ w₀, EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
          (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
            HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) ∧
          (¬ Ω₁.VisiblePath q → α₀ ∈ Ω.hidden.toFinset ∨ a ∈ Ω.hidden.toFinset → ¬ Ω.VisiblePath q₀) ∧
          (∀ y, Ω.InsideFoldedHidingChain q₀ y → Ω₁.InsideFoldedHidingChain q y) ∧
          (Ω₁.OutsideCurFrame q → Ω.OutsideCurFrame q₀)) ∨
        Env.KitAt_m196C D Δ Γ Ω₁ q α₀ a τ_p w) :
    Env.EndKS_m196C D Δ Γ Ω₁ := by
  intro q ℓ α₀ a τ0 τp w hr
  rcases hstep q ℓ α₀ a τ0 τp w hr with ⟨q₀, w₀, hr₀, key, hvis, hifhc, hout⟩ | hf
  · obtain ⟨k1, k2, k3, k4⟩ := h q₀ ℓ α₀ a τ0 τp w₀ hr₀
    refine ⟨fun h1 h2 h3 h4 h5 h6 => ?_, fun h1 h2 h3 h4 h5 => ?_,
      fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 h5 h6 => ?_⟩
    · have h4' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h4
      rw [hctx]
      exact key _ (k1 (fun hc => h1 (hifhc α₀ hc)) (hout h2) (hvis h3 (.inl h4')) h4'
        (by rwa [hprot] at h5) (by rwa [hfrz] at h6))
    · have h3' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h3
      rw [hctx]
      exact key _ (k2 (hvis h1 (.inl h3')) (hout h2) h3' (by rwa [hhid] at h4) h5)
    · have hor : α₀ ∈ Ω.hidden.toFinset ∨ a ∈ Ω.hidden.toFinset :=
        h3.imp (fun ⟨ha, _, _⟩ => by rwa [hhid] at ha) (fun ⟨ha, _, _⟩ => by rwa [hhid] at ha)
      rw [hctx]
      exact key _ (k3 (hvis h1 hor) h2
        (h3.imp (fun ⟨ha, hb, hc⟩ => ⟨by rwa [hhid] at ha, by rwa [hprot] at hb, fun hi => hc (hifhc α₀ hi)⟩)
          (fun ⟨ha, hb, hc⟩ => ⟨by rwa [hhid] at ha, by rwa [hprot] at hb, fun hi => hc (hifhc a hi)⟩)))
    · have h3' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h3
      rw [hctx]
      exact key _ (k4 (hout h1) (hvis h2 (.inr h3')) h3' (by rwa [hprot] at h4)
        (by rwa [hfrz] at h5) h6)
  · exact hf

/-! ### Phases 2 and 3 of an End run: the kill-step half (round m213A)

Port of round m209C's fork-1 scratch (`reports/bc3-wC-m209.md` Checkpoint 1,
`Tests/M209CT1PhaseScratch.lean` of tree `w4`, kernel-checked there): the three kill-step facts
across the closing End (`Env.EndLifetimes`) and the closing drop of the hidden dead shared loans,
with no row and no residue. -/

/-- The kill-step facts of the End kit at `held = []` (KS-a, KS-b, F‴ₕ; since round m287A also
    P2-K-H, the twin of KS-a at a hidden view). -/
def Env.KS3_m209C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  Env.OuterProtKillForms D Δ Γ Ω ∧ Env.FksViewKillProt D Δ Γ Ω ∧
    Env.FksViewHidUnprot_m112D D Δ Γ Ω ∧ Env.OuterProtKillFormsH_m281I D Δ Γ Ω

/-! ### Phase 2: the closing End (`Γ.endLifetimes Α` is `Γ.kill Α` by definition) -/

theorem Env.EndLifetimes.chain_subset_m209C {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') (α₀ : Lifetime) : ∀ y ∈ Env.chain Ω α₀,
      y ∈ Env.chain Ω' α₀ := by
  intro y hy
  have step : ∀ {a b}, Env.ChainStep Ω a b → Env.ChainStep Ω' a b := fun hab =>
    ⟨hend.mem_anchors.mpr ⟨hab.left, Finset.mem_union_right _ (List.mem_toFinset.mpr hab.right)⟩,
      (hend.mem_hidden _).mpr hab.right⟩
  have ht := Env.mem_chain.mp hy
  refine Env.mem_chain.mpr ?_
  clear hy
  induction ht with
  | single h => exact .single (step h)
  | tail _ h ih => exact ih.tail (step h)

/-- **One borrow across the closing End, any killed lifetime**: the generic core of
    `Env.ReorgInvariant.outerCurKillSteps_endLifetimes` / `…frozenKillStepsPreWrap_endLifetimes`. -/
theorem Env.ReorgInvariant.killForm_endLifetimes_m209C {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω')
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hr : EnvRead Ω' π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ (σ_p_0 σ_p : BC.Ty) (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α σ_p_0 σ_p w) ∧
      ∀ κ : Lifetime, HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some κ)) ∅ w σ_p →
        HasType D Δ ((Env.hctx (Γ.endLifetimes Alpha) Ω').killOpt (some κ)) ∅ w' τ_p := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  have hK : Env.hctx (Γ.endLifetimes Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
    id (Env.EndLifetimes.hctx_eq hend)
  obtain ⟨src, hsrc, hendv⟩ := Env.EndLifetimes.read_right hend hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  refine ⟨σ_p_0, σ_p, w, hsrc, fun κ hty => ?_⟩
  rw [hK]
  obtain ⟨Α, hwb⟩ := hinv.wellFormed.readValue_hctx hsrc
  obtain ⟨-, -, -, hcw, hpw⟩ := hwb
  have hcbw := (hcw.weak hD).toBCWF
  set Ξ := Env.hctx (Γ.kill Alpha) Ω
  obtain ⟨τ_w, hendw⟩ := BC.Ty.exists_endLifetimes hD Ξ w.toBC hcbw
  have hsubw : BC.Subtype D Δ.toBC Ξ ∅ w'.toBC τ_w :=
    Value.EndLifetimes.toBCSubtype hD hendc hcbw.toL hcbw.closed hendw
  have hctx := (BC.EndCtx.refl Ξ).kill (some κ)
  have hk : BC.Ctx.Le (Ξ.killOpt (Ξ.endLft (some κ))) (Ξ.killOpt (some κ)) := by
    by_cases hd : BC.LftDead Ξ (some κ)
    · rw [show Ξ.endLft (some κ) = none from if_pos hd]
      exact BC.Ctx.Le.kill_self Ξ (some κ)
    · rw [show Ξ.endLft (some κ) = some κ from if_neg hd]
      exact BC.Ctx.Le.refl _
  exact BC.Subtype.trans (hsubw.mono (BC.Ctx.Le.kill_self Ξ (some κ)))
    ((BC.Subtype.endLifetimesCtx hD hctx hty hcbw hendw hendp hpw.closed).mono hk)

/-- **The three kill-step facts across the closing End** (phase 2), from the facts in the killed
    context at the end of the checked run. No row, no residue. -/
theorem Env.KS3_m209C.endLifetimes {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env} (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (h : Env.KS3_m209C D Δ (Γ.kill Alpha) Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Env.KS3_m209C D Δ (Γ.endLifetimes Alpha) Ω' := by
  obtain ⟨hA, hB, hF, hH⟩ := h
  have hhid : Ω'.hidden = Ω.hidden := Env.EndLifetimes.hidden_eq hend
  have hanc : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors := fun ⟨_, _⟩ hp => (hend.mem_anchors.mp hp).left
  have hPle : ∀ G : BC.LftCtx, Env.prot G Ω' ⊆ Env.prot G Ω := fun G =>
    Env.prot_mono_of_anchors subset_rfl hanc
  have hPge : Env.prot (Γ.kill Alpha) Ω ⊆ Env.prot (Γ.kill Alpha) Ω' := hend.prot_subset
  have hFge : Env.frz (Γ.kill Alpha) Ω ⊆ Env.frz (Γ.kill Alpha) Ω' :=
    hend.reach_subset (Γ.kill Alpha).frozenLive
  have hnv : ∀ π, ¬ Ω'.VisiblePath π → ¬ Ω.VisiblePath π := fun π h h' =>
    h ((hend.visiblePath_iff π).mpr h')
  have hfold : ∀ π α₀, ¬ Ω'.InsideFoldedHidingChain π α₀ → ¬ Ω.InsideFoldedHidingChain π α₀ := by
    intro π α₀ h hc
    refine h ?_
    obtain ⟨η, hη, hi⟩ := hc.exists_hiding
    exact (hend.insideFoldedHiding hi).toChain (hη.imp id (hend.chain_subset_m209C α₀ η))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π ℓ α₀ a τ0 τp w' hr h1 h2 h3 h4 h5 h6
    obtain ⟨σ0, σp, w, hsrc, key⟩ := hinv.killForm_endLifetimes_m209C hend hr
    refine key α₀ (hA π ℓ α₀ a σ0 σp w hsrc (hfold π α₀ h1) ((hend.outsideCurFrame_iff π).mp h2)
      (hnv π h3) (by rwa [hhid] at h4) (hPle _ h5) fun hc => h6 ?_)
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ (hFge hc)
  · intro π ℓ α₀ a τ0 τp w' hr h1 h2 h3 h4 h5
    obtain ⟨σ0, σp, w, hsrc, key⟩ := hinv.killForm_endLifetimes_m209C hend hr
    exact key a (hB π ℓ α₀ a σ0 σp w hsrc (hnv π h1) ((hend.outsideCurFrame_iff π).mp h2)
      (by rwa [hhid] at h3) (by rwa [hhid] at h4) h5)
  · intro π ℓ α₀ a τ0 τp w' hr h1 h2 h3
    obtain ⟨σ0, σp, w, hsrc, key⟩ := hinv.killForm_endLifetimes_m209C hend hr
    exact key a (hF π ℓ α₀ a σ0 σp w hsrc (hnv π h1) h2
      (h3.imp (fun ⟨ha, hb, hc⟩ => ⟨by rwa [hhid] at ha, fun hp => hb (hPge hp), hfold π α₀ hc⟩)
        (fun ⟨ha, hb, hc⟩ => ⟨by rwa [hhid] at ha, fun hp => hb (hPge hp), hfold π a hc⟩)))
  · /- round m287A: P2-K-H, as KS-a (`reports/bc3-wC-m283.md` cp. 4) -/
    intro π ℓ α₀ a τ0 τp w' hr h1 h2 h3 h4 h5 h6
    obtain ⟨σ0, σp, w, hsrc, key⟩ := hinv.killForm_endLifetimes_m209C hend hr
    exact key a (hH π ℓ α₀ a σ0 σp w hsrc ((hend.outsideCurFrame_iff π).mp h1) (hnv π h2)
      (by rwa [hhid] at h3) (hPle _ h4) (fun hc => h5 (hFge hc)) h6)

/-! ### Phase 3: the closing drop of the hidden dead shared loans -/

/-- **One borrow of the dropped environment is a borrow of the source**, with the same BC view of
    its content, not more visible, in the same frame and not leaving a fold hiding a chain. The
    generic core of `Env.FrozenKillStepsV1.dropDeadHidden` / `Env.OuterCurKillSteps.dropDeadHidden`. -/
theorem Env.read_mutBorrow_dropDeadHidden_m209C {Ω : Env} {p : Nat} {Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {c : Value}
    (hr : EnvRead Ω.dropDeadHidden ⟨p, Q⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p c)) :
    ∃ (Q' : PathElems) (c' : Value), EnvRead Ω ⟨p, Q'⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') ∧
      c.toBC = c'.toBC ∧
      (¬ Ω.dropDeadHidden.VisiblePath ⟨p, Q⟩ → ¬ Ω.VisiblePath ⟨p, Q'⟩) ∧
      (Ω.dropDeadHidden.OutsideCurFrame ⟨p, Q⟩ → Ω.OutsideCurFrame ⟨p, Q'⟩) ∧
      (∀ a, ¬ Ω.dropDeadHidden.InsideFoldedHidingChain ⟨p, Q⟩ a →
        ¬ Ω.InsideFoldedHidingChain ⟨p, Q'⟩ a) := by
  have hanc : ∀ q, q ∈ Ω.dropDeadHidden.anchors ↔ q ∈ Ω.anchors := by
    intro q
    simp only [Env.anchors, Env.folds_dropDeadHidden]
  have hhid : ∀ a, a ∈ Ω.dropDeadHidden.hidden ↔ a ∈ Ω.hidden := by
    intro a
    rw [Env.hidden_dropDeadHidden]
  have hC : ∀ α₀, Env.chain Ω.dropDeadHidden α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hgetD : Ω.dropDeadHidden.bindings[p]? = some (b, r.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbr]
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' ∧ c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a w =>
          cases vis with
          | false =>
            cases a with
            | none => exact absurd rfl (hx ℓ' w)
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  refine ⟨Q', c', .base hlr hr', hcc, ?_, ?_, ?_⟩
  · rintro hnv ⟨x, v, hv, hvis⟩
    rw [hbr] at hv
    cases hv
    exact hnv ⟨x, r.dropDeadHidden, hgetD, hcorr.visibleAlong_iff.mp hvis⟩
  · intro h₁
    unfold Env.OutsideCurFrame at h₁ ⊢
    simpa using h₁
  · intro a hfold hc
    refine hfold ?_
    obtain ⟨η, hη, hi⟩ := hc.exists_hiding
    obtain ⟨v, hv, hiv⟩ := Env.insideFoldedHiding_iff_along_lookup.mp hi
    rw [hlr] at hv
    cases hv
    exact Env.InsideFoldedHiding.toChain (Env.insideFoldedHiding_iff_along_lookup.mpr
      ⟨_, hl, hcorr.insideFoldedHidingAlong hiv⟩) (by rw [hC]; exact hη)

/-- **The three kill-step facts across the closing drop** (phase 3). No row, no residue. -/
theorem Env.KS3_m209C.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.KS3_m209C D Δ Γ Ω) : Env.KS3_m209C D Δ Γ Ω.dropDeadHidden := by
  obtain ⟨hA, hB, hF, hH⟩ := h
  have hanc : ∀ q, q ∈ Ω.dropDeadHidden.anchors ↔ q ∈ Ω.anchors := by
    intro q
    simp only [Env.anchors, Env.folds_dropDeadHidden]
  have hP : ∀ G : BC.LftCtx, Env.prot G Ω.dropDeadHidden = Env.prot G Ω := fun G =>
    Env.prot_congr_perm rfl hanc
  have hZ : Env.frz Γ Ω.dropDeadHidden = Env.frz Γ Ω :=
    Env.frz_congr_perm_cE2 hanc
  have hty : ∀ {K : BC.LftCtx} {c c' : Value} {τ : BC.Ty}, c.toBC = c'.toBC →
      HasType D Δ K ∅ c' τ → HasType D Δ K ∅ c τ := by
    intro K c c' τ hcc hk
    unfold HasType at hk ⊢
    rwa [hcc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h1 h2 h3 h4 h5 h6
    obtain ⟨Q', c', hr', hcc, hnv, hout, hfold⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
    simp only [Env.hidden_dropDeadHidden, hP, hZ] at h4 h5 h6
    simp only [Env.hctx_dropDeadHidden]
    exact hty hcc (hA ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hfold α₀ h1) (hout h2) (hnv h3) h4 h5 h6)
  · rintro ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h1 h2 h3 h4 h5
    obtain ⟨Q', c', hr', hcc, hnv, hout, -⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
    simp only [Env.hidden_dropDeadHidden] at h3 h4
    simp only [Env.hctx_dropDeadHidden]
    exact hty hcc (hB ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hnv h1) (hout h2) h3 h4 h5)
  · rintro ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h1 h2 h3
    obtain ⟨Q', c', hr', hcc, hnv, -, hfold⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
    simp only [Env.hctx_dropDeadHidden]
    exact hty hcc (hF ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hnv h1) h2
      (h3.imp (fun ⟨ha, hb, hc⟩ => ⟨by simpa [Env.hidden_dropDeadHidden] using ha,
          by simpa [hP] using hb, hfold α₀ hc⟩)
        (fun ⟨ha, hb, hc⟩ => ⟨by simpa [Env.hidden_dropDeadHidden] using ha,
          by simpa [hP] using hb, hfold a hc⟩)))
  · rintro ⟨p, Q⟩ ℓ α₀ a τ0 τp c hr h1 h2 h3 h4 h5 h6
    obtain ⟨Q', c', hr', hcc, hnv, hout, -⟩ := Env.read_mutBorrow_dropDeadHidden_m209C hr
    simp only [Env.hidden_dropDeadHidden, hP, hZ] at h3 h4 h5
    simp only [Env.hctx_dropDeadHidden]
    exact hty hcc (hH ⟨p, Q'⟩ ℓ α₀ a τ0 τp c' hr' (hout h1) (hnv h2) h3 h4 h5 h6)

/-- **Phases 2 and 3 composed**: the kill-step half of the End kit at the start of the post-phase
    walk, from the three facts in the killed context at the end of the checked run. -/
theorem Env.KS3_m209C.endExit {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω_f Ω : Env} {Ω'_r : BC.Env} (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (h : Env.KS3_m209C D Δ (Γ.kill Alpha) Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω) :
    Env.SimKitKS D Δ (Γ.endLifetimes Alpha) [] Ω.dropDeadHidden ∧
      Env.FksViewHidUnprot_m112D D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden := by
  obtain ⟨hA, hB, hF, hH⟩ := (h.endLifetimes hinvf hend).dropDeadHidden
  exact ⟨⟨by simpa only [Env.consAnonList_nil] using hA,
    by simpa only [Env.consAnonList_nil] using hB,
    by simpa only [Env.consAnonList_nil] using hH⟩, hF⟩


/-! ### E3 (round m213A): the typing-transfer step lemma at a position-keeping step

A start of round E3 of `reports/bc3-wC-m209.md` (exit pass only): `Env.EndKS_m196C.stepT_m209C`
with its context, hidden, protection, frozen-reach, frame and position side conditions discharged
from `Env.CascadePos` (which every step of the live cascade has, `Env.ExitCascadeStep.pos`). What
is left at a step is exactly the per-borrow classification `hstep`: a borrow of the target is a
borrow of the source at the same position and signature whose typings transfer in every killed
context of `Γ^Ω` (the kept and the crossed borrows of a kept-form step,
`Env.ActCrossKeptT_m131A`), or the step supplies the kit at it (the fresh borrows). -/

/-- **The kill-step half of the End kit across a position-keeping step** (`Env.CascadePos`). -/
theorem Env.EndKS_m196C.cascadePos_m213A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Env.EndKS_m196C D Δ Γ Ω) (hp : Env.CascadePos Ω Ω₁)
    (hstep : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
          ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
            HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) ∨
        Env.KitAt_m196C D Δ Γ Ω₁ q α₀ a τ_p w) :
    Env.EndKS_m196C D Δ Γ Ω₁ := by
  have hanc : ∀ q, q ∈ Ω₁.anchors ↔ q ∈ Ω.anchors := fun q => by rw [hp.anchors]
  have hch : ∀ a, Env.chain Ω a = Env.chain Ω₁ a :=
    Env.chain_congr_perm (fun x => by rw [hp.hidden]) fun q => by rw [hp.anchors]
  refine h.stepT_m209C
    (Env.hctx_congr (fun x => by rw [hp.hidden]) (fun q => by rw [hp.anchors]) hp.upEq)
    hp.hidden (Env.prot_congr_perm rfl hanc)
    (Env.frz_congr_perm_cE2 hanc) (fun q ho => ?_) fun q ℓ α₀ a τ0 τp w hr => ?_
  · unfold Env.OutsideCurFrame at ho ⊢
    rw [← hp.curLen]
    exact ho
  · rcases hstep q ℓ α₀ a τ0 τp w hr with ⟨w₀, hr₀, key⟩ | hf
    · exact .inl ⟨w₀, hr₀, key, hp.invisible q, fun y hi =>
        Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη) (hp.hide q) hi⟩
    · exact .inr hf

/-- **A kept-form crossing gives the transfer `cascadePos_m213A` asks** at a crossed borrow, in the
    source's context (`Env.ActCrossKeptT_m131A` at the trivial class, read at `Γ^Ω`): the form both
    outer activated rewrites record since round G0. -/
theorem Env.ActCrossKeptT_m131A.transfer_m213A {Δ : TyVarCtx} {Ξ : BC.LftCtx} {c c' : Value}
    {P P₁ P₂ : PathElems} (h : Env.ActCrossKeptT_m131A D Δ Ξ (fun _ _ => True) c c' P)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hP : P = P₁ ++ .deref :: P₂) (hr : Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hr' : Read c' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∀ b : Option Lifetime, HasType D Δ (Ξ.killOpt b) ∅ w τ_p → HasType D Δ (Ξ.killOpt b) ∅ w' τ_p :=
  h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' trivial

/-! ### Round m216A: the kill-step half across a step, the visibility gate discharged

A borrow that a step makes invisible (a pin, a `⊥`-wrap) is no subject of the three kill-step
facts: at a visible position a live borrow with a hidden initial lifetime has it protected
(`hidden_pinned` with pins pending: a visible unprotected hidden initial lifetime is a dead borrow's),
and in an outer frame its initial lifetime is frozen or frozen-reached and its view frozen
(`outer_frozen`, `hidden_wf`). So the per-step lemmas below ask no visibility condition. -/

/-- **A visible live borrow is no subject of the kill-step facts** (proof-side). -/
def Env.VisNS_m216A (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Ω.VisiblePath q →
    a ∉ Ω.hidden.toFinset ∧
    (α₀ ∈ Ω.hidden.toFinset →
      α₀ ∈ Env.prot Γ Ω ∧ (Ω.OutsideCurFrame q → α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω ∧ a ∈ Γ.frozen))

/-- `Env.VisNS_m216A` from the FKS-free part of `sim_inv` with pins pending. -/
theorem Env.SimInvariantCore.visNS_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariantCore D Δ Γ Ω) : Env.VisNS_m216A Γ Ω := by
  intro q ℓ α₀ a τ0 τp w hr hvis
  obtain ⟨x, v, hb, hva⟩ := hvis
  obtain ⟨b', v', hb', hrv⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  have ha : a ∈ v.toBC.lifetimes :=
    Read.toBC_lifetimes_subset hrv hva (by simp [Value.toBC, BC.Ty.lifetimes])
  have hanh : a ∉ Ω.hidden.toFinset := fun hah => by
    have h0 := h.hiddenWf.2.2.1 x v (List.mem_of_getElem? hb)
    have hin : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes := Finset.mem_inter.mpr ⟨hah, ha⟩
    rw [h0] at hin
    exact Finset.notMem_empty a hin
  refine ⟨hanh, fun hh => ⟨?_, fun ho => ?_⟩⟩
  · by_contra hnp
    obtain ⟨-, ℓ', τ1, τ2, v', he⟩ := h.hiddenPinnedPending q _ hr ⟨x, v, hb, hva⟩ α₀
      (by simp [Value.ownInitLfts]) (List.mem_toFinset.mp hh) hnp
    cases he
  · have hfz : Env.OuterFrozen Γ Ω := by
      simpa only [Env.consAnonList_nil] using h.core.outerFrozen
    have hsub := hfz x v (Env.mem_outFrames_of_ge ho hb)
    have hα : α₀ ∈ v.initLfts := Read.initLfts_of_visible hrv hva
    have hα' : α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω := hsub (Finset.mem_union_right _ hα)
    have ha' : a ∈ Γ.frozen ∪ Env.frz Γ Ω := hsub (Finset.mem_union_left _ ha)
    refine ⟨hα', ?_⟩
    rcases Finset.mem_union.mp ha' with h1 | h1
    · exact h1
    · exact absurd (Env.frz_subset_hidden Γ Ω h1) hanh

/-- **The kill-step kit (KS-a, KS-b, P2-K-H) across a step**, the visibility gate discharged by
    `Env.VisNS_m216A`: every live outer borrow of the target with a hidden initial or view lifetime
    comes from a borrow of the source (`q₀`) whose typings transfer in every killed context, not
    leaving a fold hiding its chain, in an outer frame. -/
theorem Env.SimKitKS.stepV_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Env.SimKitKS D Δ Γ [] Ω) (hV : Env.VisNS_m216A Γ Ω)
    (hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω) (hhid : Ω₁.hidden = Ω.hidden)
    (hprot : Env.prot Γ Ω₁ = Env.prot Γ Ω)
    (hfrz : Env.frz Γ Ω₁ = Env.frz Γ Ω)
    (hstep : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Ω₁.OutsideCurFrame q →
      (α₀ ∈ Ω.hidden.toFinset ∨ a ∈ Ω.hidden.toFinset) →
      ∃ q₀ w₀, EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
        (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) ∧
        (Ω.InsideFoldedHidingChain q₀ α₀ → Ω₁.InsideFoldedHidingChain q α₀) ∧
        Ω.OutsideCurFrame q₀) :
    Env.SimKitKS D Δ Γ [] Ω₁ := by
  have hA : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.outerProtKillForms
  have hB : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.fksViewKillProt
  have hA₁ : Env.OuterProtKillForms D Δ Γ Ω₁ := by
    intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5 h6
    have h4' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h4
    obtain ⟨q₀, w₀, hr₀, key, hifhc, hout⟩ := hstep q ℓ α₀ a τ0 τp w hr h2 (.inl h4')
    have h6' : α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω := by rwa [hfrz] at h6
    have hnv : ¬ Ω.VisiblePath q₀ := fun hv =>
      h6' (((hV q₀ ℓ α₀ a τ0 τp w₀ hr₀ hv).2 h4').2 hout).1
    rw [hctx]
    exact key _ (hA q₀ ℓ α₀ a τ0 τp w₀ hr₀ (fun hc => h1 (hifhc hc)) hout hnv h4'
      (by rwa [hprot] at h5) h6')
  have hB₁ : Env.FksViewKillProt D Δ Γ Ω₁ := by
    intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5
    have h3' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at h3
    obtain ⟨q₀, w₀, hr₀, key, -, hout⟩ := hstep q ℓ α₀ a τ0 τp w hr h2 (.inl h3')
    have hnv : ¬ Ω.VisiblePath q₀ := fun hv =>
      h5 (((hV q₀ ℓ α₀ a τ0 τp w₀ hr₀ hv).2 h3').2 hout).2
    rw [hctx]
    exact key _ (hB q₀ ℓ α₀ a τ0 τp w₀ hr₀ hnv hout h3' (by rwa [hhid] at h4) h5)
  have hH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.outerProtKillFormsH
  have hH₁ : Env.OuterProtKillFormsH_m281I D Δ Γ Ω₁ := by
    intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5 h6
    have h3' : a ∈ Ω.hidden.toFinset := by rwa [hhid] at h3
    obtain ⟨q₀, w₀, hr₀, key, -, hout⟩ := hstep q ℓ α₀ a τ0 τp w hr h1 (.inr h3')
    have hnv : ¬ Ω.VisiblePath q₀ := fun hv =>
      (hV q₀ ℓ α₀ a τ0 τp w₀ hr₀ hv).1 h3'
    rw [hctx]
    exact key _ (hH q₀ ℓ α₀ a τ0 τp w₀ hr₀ hout hnv h3' (by rwa [hprot] at h4)
      (by rwa [hfrz] at h5) h6)
  exact ⟨by simpa only [Env.consAnonList_nil] using hA₁,
    by simpa only [Env.consAnonList_nil] using hB₁,
    by simpa only [Env.consAnonList_nil] using hH₁⟩

/-- **F‴ₕ across a step**, the visibility gate discharged by `Env.VisNS_m216A` (the twin of
    `Env.SimKitKS.stepV_m216A` at the gate of F‴ₕ: hidden and unprotected, any frame). -/
theorem Env.FksViewHidUnprot_m112D.stepV_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hV : Env.VisNS_m216A Γ Ω)
    (hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω) (hhid : Ω₁.hidden = Ω.hidden)
    (hprot : Env.prot Γ Ω₁ = Env.prot Γ Ω)
    (hstep : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ((α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω)) →
      ∃ q₀ w₀, EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
        (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) ∧
        (∀ y, Ω.InsideFoldedHidingChain q₀ y → Ω₁.InsideFoldedHidingChain q y)) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω₁ := by
  intro q ℓ α₀ a τ0 τp w hr _ hne hnp
  have hgate : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω) ∨
      (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω) :=
    hnp.imp (fun ⟨h1, h2, _⟩ => ⟨by rwa [hhid] at h1, by rwa [hprot] at h2⟩)
      (fun ⟨h1, h2, _⟩ => ⟨by rwa [hhid] at h1, by rwa [hprot] at h2⟩)
  obtain ⟨q₀, w₀, hr₀, key, hifhc⟩ := hstep q ℓ α₀ a τ0 τp w hr hgate
  have hnv : ¬ Ω.VisiblePath q₀ := fun hv => by
    rcases hgate with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact h2 ((hV q₀ ℓ α₀ a τ0 τp w₀ hr₀ hv).2 h1).1
    · exact (hV q₀ ℓ α₀ a τ0 τp w₀ hr₀ hv).1 h1
  rw [hctx]
  exact key _ (h q₀ ℓ α₀ a τ0 τp w₀ hr₀ hnv hne
    (hnp.imp (fun ⟨h1, h2, h3⟩ => ⟨by rwa [hhid] at h1, by rwa [hprot] at h2, fun hc => h3 (hifhc α₀ hc)⟩)
      (fun ⟨h1, h2, h3⟩ => ⟨by rwa [hhid] at h1, by rwa [hprot] at h2, fun hc => h3 (hifhc a hc)⟩)))

/-! ### Round m468A: the kill-step facts across a write keeping the children and the hiding folds

`Value.SameFoldK_m468A` is what the per-borrow classification of a write
(`EnvWrite.step_K_m468A`, formerly `EnvWrite.sameFold_step_m216A`) reads of the written node: the
same children, and a fold hiding `β` written as a fold hiding `β`. Every `Value.SameFold` write is
one (`Value.SameFold.toK_m468A`), and so is NUNFOLD (`Value.sameFoldK_unfold_m468A`: the folded
node hides nothing), which is no `Value.SameFold` write (`reports/bc3-wC-m467.md` cp. 5). -/

/-- Proof-only (round m468A): the written node keeps the children, and a fold hiding `β` is
    written as a fold hiding `β`. -/
structure Value.SameFoldK_m468A (old new : Value) : Prop where
  child : ∀ e, new.childAt e = old.childAt e
  foldOld : ∀ T n αs τs υs ηs ζ φ, old = .adt T n false αs τs υs ηs ζ φ → ∀ β ∈ ηs,
    ∃ T' n' αs' τs' υs' ηs' ζ' φ', new = .adt T' n' false αs' τs' υs' ηs' ζ' φ' ∧ β ∈ ηs'

theorem Value.SameFold.toK_m468A {old new : Value} (h : old.SameFold new) :
    old.SameFoldK_m468A new :=
  ⟨h.child, fun T n αs τs υs ηs ζ φ ho β hβ => by
    obtain ⟨T', n', αs', τs', ζ', φ', hn⟩ := h.foldOld T n αs τs υs ηs ζ φ ho
    exact ⟨T', n', αs', τs', υs, ηs, ζ', φ', hn, hβ⟩⟩

/-- NUNFOLD's node keeps the children and hides nothing (round m468A). -/
theorem Value.sameFoldK_unfold_m468A {T : String} {n : Nat} {h : AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {φ : Bool} :
    (Value.adt T n false (some h) τs vs [] none φ).SameFoldK_m468A
      (.adt T n true none τs vs [] none false) :=
  ⟨fun e => Value.childAt_adt_any_m468A e, fun _ _ _ _ _ _ _ _ ho β hβ => by
    simp only [Value.adt.injEq] at ho
    obtain ⟨-, -, -, -, -, -, rfl, -, -⟩ := ho
    simp at hβ⟩

/-- The folded ancestors hiding a lifetime of a position strictly below the written node are kept
    forward (the `Value.SameFoldK_m468A` twin of the forward half of
    `EnvWrite.insideFoldedHiding_below_sameFold`). -/
theorem EnvWrite.insideFoldedHiding_below_K_m468A {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameFoldK_m468A new)
    (e : PathElem) (S : PathElems) {α₀ : Lifetime}
    (h : Ω.InsideFoldedHiding (π ++ (e :: S)) α₀) : Ω'.InsideFoldedHiding (π ++ (e :: S)) α₀ := by
  have hr' : EnvRead Ω' π new := hw.read_written
  have hself := hw.insideFoldedHiding_iff π (fun e' S' h' => by
    have h'' : π.projs = π.projs ++ e' :: S' := congrArg Path.projs h'
    simp at h'') (α₀ := α₀)
  rcases h.append_cases hr with h | ⟨a, e', S', r, hT, hra, hf⟩
  · exact (hself.mpr h).append _
  · cases a with
    | nil =>
        obtain ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ := hf
        have hn := Read.det hra (.base rfl rfl)
        obtain ⟨T', n', αs', τs', υs', ηs', ζ', φ', hnew, hη'⟩ :=
          hs.foldOld _ _ _ _ _ _ _ _ hn.symm α₀ hη
        rw [hT]
        exact Env.InsideFoldedHiding.of_read hr' (.base rfl rfl)
          ⟨T', n', αs', τs', υs', ηs', ζ', φ', hnew, hη'⟩
    | cons a₀ a' =>
        rw [hT]
        exact Env.InsideFoldedHiding.of_read hr' ((Read.cons_of_childAt_m468A hs.child).mpr hra) hf

/-! ### Round m216A: a write of a node with the same fold data (pins, LOWER, NORM, ActNORM,
ActLOWER, DEMOTE): where the borrows of the target come from -/

/-- (round m468A: the `Value.SameFoldK_m468A` form of `sameFold_mutBorrow_cases_m216A`) **A mutable borrow after a write of a node with the same fold data**: the written node itself,
    a borrow of the source at the same position with the same content (away from the write or
    below it), or a crossed borrow, whose content is the source's with the node written below. -/
theorem EnvWrite.mutBorrow_cases_K_m468A {Ω Ω₁ : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFoldK_m468A new) {q : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hq : EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∨ EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∨
      ∃ w₀ S, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ π = q ++ (.deref :: S) ∧
        Write w₀ S new w := by
  rcases hw.read_cases hq with ⟨-, h₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, old_q, hold, hwq⟩
  · exact .inr (.inl h₀)
  · cases S with
    | nil => exact .inl (Read.det (.base rfl rfl) hn)
    | cons e S' =>
        obtain ⟨p, P⟩ := π
        exact .inr (.inl (EnvRead.append hr ((Read.cons_of_childAt_m468A hs.child).mp hn)))
  · obtain ⟨e, S₁, rfl⟩ := List.exists_cons_of_ne_nil hSne
    obtain ⟨w₀, rfl, hwu, rfl⟩ := Write.cons_inv_mutBorrow hwq
    exact .inr (.inr ⟨w₀, S₁, hold, hS, hwu⟩)

/-- **A mutable borrow after a write of a node with the same fold data**: the written node itself,
    a borrow of the source at the same position with the same content (away from the write or
    below it), or a crossed borrow, whose content is the source's with the node written below. -/
theorem EnvWrite.sameFold_mutBorrow_cases_m216A {Ω Ω₁ : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFold new) {q : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hq : EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∨ EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∨
      ∃ w₀ S, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ π = q ++ (.deref :: S) ∧
        Write w₀ S new w :=
  EnvWrite.mutBorrow_cases_K_m468A hr hw hs.toK_m468A hq

/-- (round m468A: the `Value.SameFoldK_m468A` form of `insideFoldedHiding_fwd_sameFold_m216A`) The folded ancestors hiding a lifetime are kept forward by a write of a node with the same
    fold data, at every position. -/
theorem EnvWrite.insideFoldedHiding_fwd_K_m468A {Ω Ω₁ : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFoldK_m468A new) (q : Path)
    (β : Lifetime) (h : Ω.InsideFoldedHiding q β) : Ω₁.InsideFoldedHiding q β := by
  by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
  · obtain ⟨e, S, rfl⟩ := hb
    exact hw.insideFoldedHiding_below_K_m468A hr hs e S h
  · exact (hw.insideFoldedHiding_iff q fun e S h' => hb ⟨e, S, h'⟩).mpr h

/-- The folded ancestors hiding a lifetime are kept forward by a write of a node with the same
    fold data, at every position. -/
theorem EnvWrite.insideFoldedHiding_fwd_sameFold_m216A {Ω Ω₁ : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFold new) (q : Path)
    (β : Lifetime) (h : Ω.InsideFoldedHiding q β) : Ω₁.InsideFoldedHiding q β :=
  EnvWrite.insideFoldedHiding_fwd_K_m468A hr hw hs.toK_m468A q β h

/-- (round m468A: the `Value.SameFoldK_m468A` form of `sameFold_step_m216A`) **The per-borrow classification `Env.SimKitKS.stepV_m216A` / `…FksViewHidUnprot_m112D.stepV_m216A`
    ask, at a write of a node with the same fold data** that is no live mutable borrow (`hnew`), in
    a class `G` of borrows: every borrow of the target in the class is kept, or crossed with a
    transfer (`hcross`, the step's crossing clause on the class). -/
theorem EnvWrite.step_K_m468A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFoldK_m468A new)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (G : Path → Lifetime → Lifetime → Prop)
    (hcross : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      π = q ++ (.deref :: S) → Write w₀ S new w → G q α₀ a →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p)
    (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hq : EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hG : G q α₀ a) :
    ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) ∧
      (∀ y, Ω.InsideFoldedHidingChain q y → Ω₁.InsideFoldedHidingChain q y) := by
  have hifhc : ∀ y, Ω.InsideFoldedHidingChain q y → Ω₁.InsideFoldedHidingChain q y := fun y =>
    Env.InsideFoldedHidingChain.transport
      (fun η hη => by rwa [Env.chain_congr_perm (fun x => by rw [hhid]) hanc y])
      (hw.insideFoldedHiding_fwd_K_m468A hr hs q)
  rcases hw.mutBorrow_cases_K_m468A hr hs hq with he | h₀ | ⟨w₀, S, h₀, hπ, hW⟩
  · exact absurd he (hnew _ _ _ _ _ _)
  · exact ⟨w, h₀, fun _ h => h, hifhc⟩
  · exact ⟨w₀, h₀, hcross q ℓ α₀ a τ_p_0 τ_p w₀ w S hq h₀ hπ hW hG, hifhc⟩

/-- **The per-borrow classification `Env.SimKitKS.stepV_m216A` / `…FksViewHidUnprot_m112D.stepV_m216A`
    ask, at a write of a node with the same fold data** that is no live mutable borrow (`hnew`), in
    a class `G` of borrows: every borrow of the target in the class is kept, or crossed with a
    transfer (`hcross`, the step's crossing clause on the class). -/
theorem EnvWrite.sameFold_step_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFold new)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (G : Path → Lifetime → Lifetime → Prop)
    (hcross : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      π = q ++ (.deref :: S) → Write w₀ S new w → G q α₀ a →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p)
    (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hq : EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hG : G q α₀ a) :
    ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) ∧
      (∀ y, Ω.InsideFoldedHidingChain q y → Ω₁.InsideFoldedHidingChain q y) :=
  EnvWrite.step_K_m468A hr hw hs.toK_m468A hhid hanc hnew G hcross q ℓ α₀ a τ_p_0 τ_p w hq hG

/-- (round m468A: the `Value.SameFoldK_m468A` form of `endKS_sameFold_m216A`) **The kill-step half of the End kit across a write of a node with the same fold data** that
    keeps the hidden lifetimes and the anchor pairs, given the crossing transfer at the outer
    borrows with a hidden initial or view lifetime (`hcrossKS`) and at the borrows with a hidden
    unprotected one (the hypothesis of the F‴ₕ conjunct). -/
theorem Env.endKS_K_m468A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {old new : Value} (hks : Env.SimKitKS D Δ Γ [] Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hV : Env.VisNS_m216A Γ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFoldK_m468A new)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hcrossKS : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      π = q ++ (.deref :: S) → Write w₀ S new w →
      Ω.OutsideCurFrame q ∧ (α₀ ∈ Ω.hidden.toFinset ∨ a ∈ Ω.hidden.toFinset) →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.SimKitKS D Δ Γ [] Ω₁ ∧
      ((∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
        (S : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        π = q ++ (.deref :: S) → Write w₀ S new w →
        ((α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω) ∨
          (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω)) →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) →
        Env.FksViewHidUnprot_m112D D Δ Γ Ω₁) := by
  have hU : Ω₁.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, hE⟩ := hw; rw [hE, Env.upConstraints_update]
  have hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω := Env.hctx_congr (fun x => by rw [hhid]) hanc hU
  have hprot : ∀ G : BC.LftCtx, Env.prot G Ω₁ = Env.prot G Ω := fun G =>
    Env.prot_congr_perm rfl hanc
  have hlen : Ω₁.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hout : ∀ q, Ω₁.OutsideCurFrame q → Ω.OutsideCurFrame q := fun q ho => by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hlen]
    exact ho
  refine ⟨hks.stepV_m216A hV hctx hhid (hprot Γ)
      (Env.frz_congr_perm_cE2 hanc) fun q ℓ α₀ a τ0 τp w hq ho hh => ?_,
    fun hcrossF => hfv.stepV_m216A hV hctx hhid (hprot Γ) fun q ℓ α₀ a τ0 τp w hq hg => ?_⟩
  · obtain ⟨w₀, h₀, key, hifhc⟩ := hw.step_K_m468A hr hs hhid hanc hnew
      (fun q α₀ a => Ω.OutsideCurFrame q ∧ (α₀ ∈ Ω.hidden.toFinset ∨ a ∈ Ω.hidden.toFinset))
      hcrossKS q ℓ α₀ a τ0 τp w hq ⟨hout q ho, hh⟩
    exact ⟨q, w₀, h₀, key, hifhc α₀, hout q ho⟩
  · obtain ⟨w₀, h₀, key, hifhc⟩ := hw.step_K_m468A hr hs hhid hanc hnew
      (fun _ α₀ a => (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω))
      hcrossF q ℓ α₀ a τ0 τp w hq hg
    exact ⟨q, w₀, h₀, key, hifhc⟩

/-- **The kill-step half of the End kit across a write of a node with the same fold data** that
    keeps the hidden lifetimes and the anchor pairs, given the crossing transfer at the outer
    borrows with a hidden initial or view lifetime (`hcrossKS`) and at the borrows with a hidden
    unprotected one (the hypothesis of the F‴ₕ conjunct). -/
theorem Env.endKS_sameFold_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {old new : Value} (hks : Env.SimKitKS D Δ Γ [] Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hV : Env.VisNS_m216A Γ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFold new)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hcrossKS : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      π = q ++ (.deref :: S) → Write w₀ S new w →
      Ω.OutsideCurFrame q ∧ (α₀ ∈ Ω.hidden.toFinset ∨ a ∈ Ω.hidden.toFinset) →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.SimKitKS D Δ Γ [] Ω₁ ∧
      ((∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
        (S : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        π = q ++ (.deref :: S) → Write w₀ S new w →
        ((α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω) ∨
          (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω)) →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) →
        Env.FksViewHidUnprot_m112D D Δ Γ Ω₁) :=
  Env.endKS_K_m468A hks hfv hV hr hw hs.toK_m468A hhid hanc hnew hcrossKS

/-- A position visible after a write of a node with the same fold data was visible before. -/
theorem EnvWrite.visiblePath_back_sameFold_m216A {Ω Ω₁ : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁) (hs : old.SameFold new) (q : Path)
    (hv : Ω₁.VisiblePath q) : Ω.VisiblePath q := by
  by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
  · obtain ⟨e, S, rfl⟩ := hb
    obtain ⟨h1, h2⟩ := (hw.visiblePath_append (e :: S)).mp hv
    exact (hr.visiblePath_append (e :: S)).mpr ⟨h1, hs.visibleAlong h2⟩
  · exact (hw.visiblePath_iff q fun e S h' => hb ⟨e, S, h'⟩).mp hv

/-- **`Env.VisNS_m216A` across a write of a node with the same fold data** keeping the hidden
    lifetimes and the anchor pairs (the pins of policy P thread it). -/
theorem Env.VisNS_m216A.sameFold {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path} {old new : Value}
    (h : Env.VisNS_m216A Γ Ω) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω₁)
    (hs : old.SameFold new) (hhid : Ω₁.hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :
    Env.VisNS_m216A Γ Ω₁ := by
  have hlen : Ω₁.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  intro q ℓ α₀ a τ0 τp w hq hvis
  have hvis₀ := hw.visiblePath_back_sameFold_m216A hr hs q hvis
  obtain ⟨w₀, h₀⟩ : ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) := by
    rcases hw.sameFold_mutBorrow_cases_m216A hr hs hq with he | h₀ | ⟨w₀, S, h₀, -, -⟩
    · exact absurd he (hnew _ _ _ _ _ _)
    · exact ⟨w, h₀⟩
    · exact ⟨w₀, h₀⟩
  obtain ⟨hanh, hα⟩ := h q ℓ α₀ a τ0 τp w₀ h₀ hvis₀
  refine ⟨by rwa [hhid], fun hh => ?_⟩
  have hh' : α₀ ∈ Ω.hidden.toFinset := by rwa [hhid] at hh
  obtain ⟨hp, ho⟩ := hα hh'
  rw [Env.prot_congr_perm rfl hanc, Env.frz_congr_perm_cE2 hanc]
  refine ⟨hp, fun ho₁ => ho ?_⟩
  unfold Env.OutsideCurFrame at ho₁ ⊢
  rw [← hlen]
  exact ho₁

/-- A pin writes a node with the same fold data as the dead borrow it pins. -/
theorem Value.SameFold.pin_m216A (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
    (τ_p_0 τ_p τ_c : BC.Ty) (w : Value) :
    (Value.mutBorrow ℓ α₀ β τ_p_0 τ_p w).SameFold
      (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c w) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  visible e _ h := by cases e with | _ => simp [Value.visibleChildAt] at h
  upToFolded e _ h := by cases e with | _ => simp [Value.upToFoldedChildAt] at h
  revealable e _ h := by
    cases e with | _ => simp [Value.revealableChildAt, Value.upToFoldedChildAt] at h
  foldNew _ _ _ _ _ _ _ _ h := by cases h
  foldOld _ _ _ _ _ _ _ _ h := by cases h

/-- **The kill-step half of the End kit and `Env.VisNS_m216A` are kept by the pins of policy P**:
    the pin keeps the BC view of every borrow crossing it (`Write.toBC_congr`: a pinned borrow
    converts as the dead borrow it pins), and the pinned borrow is dead. No row. -/
theorem Env.endKS_pinStable_m216A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env.PinStable Γ (fun Ω => (Env.SimKitKS D Δ Γ [] Ω ∧ Env.FksViewHidUnprot_m112D D Δ Γ Ω) ∧
      Env.VisNS_m216A Γ Ω) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hk
  obtain ⟨⟨hks, hfv⟩, hV⟩ := hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hrr
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p =>
    (EnvWrite.anchors_perm_of_anchorList_eq hw hr
      (by simp only [Value.anchorList, Value.folds])).mem_iff
  have hs := Value.SameFold.pin_m216A ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c
  have hnew : ∀ ℓ' a₀ a τ0 τp w,
      Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c ≠ .mutBorrow ℓ' a₀ (some a) τ0 τp w :=
    fun _ _ _ _ _ _ he => by cases he
  have hto : ∀ (w₀ w : Value) (S : PathElems),
      Write w₀ S (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) w →
      Read w₀ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → w.toBC = w₀.toBC := fun w₀ w S hW hR =>
    Write.toBC_congr hW hR (by simp [Value.toBC])
  have hcross : ∀ (q : Path) (ℓ' : LoanId) (a₀ a : Lifetime) (τ0 τp : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead Ω q (.mutBorrow ℓ' a₀ (some a) τ0 τp w₀) →
      π = q ++ (.deref :: S) → Write w₀ S (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) w →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τp →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τp := by
    intro q ℓ' a₀ a τ0 τp w₀ w S hq hπ hW b ht
    have hR : Read w₀ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
      obtain ⟨p, Q⟩ := q
      subst hπ
      obtain ⟨m, hm, hmS⟩ := EnvRead.split (π₀ := Q) (π₁ := .deref :: S) hr
      cases EnvRead.det hm hq
      obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hmS
      simp only [Value.childAt] at hc
      cases hc
      exact hcS
    unfold HasType at ht ⊢
    rw [hto w₀ w S hW hR]
    exact ht
  have hs₂ := Env.endKS_sameFold_m216A hks hfv hV hr hw hs hhid hanc hnew
    (fun q ℓ' a₀ a τ0 τp w₀ w S _ hq hπ hW _ => hcross q ℓ' a₀ a τ0 τp w₀ w S hq hπ hW)
  exact ⟨⟨hs₂.1, hs₂.2 fun q ℓ' a₀ a τ0 τp w₀ w S _ hq hπ hW _ =>
      hcross q ℓ' a₀ a τ0 τp w₀ w S hq hπ hW⟩,
    hV.sameFold hr hw hs hhid hanc hnew⟩

/-! ### Round m216A: a wrap (a `⊥`-wrap, a dead wrap): the borrows below the new node move -/

/-- **The kill-step half of the End kit across a wrap at `π`** (the WRAP's `⊥(some c)`, W-DR's dead
    borrow), from its read-back (`hback`, the shape of `EnvWrite.insertBot_back` /
    `EnvWrite.insertDW_back`: a borrow of the target below the new node is the source's borrow one
    step up, a fold hiding a lifetime there still hides it; any other is the source's, kept or
    crossed) and the crossing transfer on the outer gate (`hcrossKS`); F‴ₕ given the transfer on
    its gate (the hypothesis of the second conjunct). Round m224B: the step below the new node is
    any path element `e₁` (`.bot` for the wraps, `.loan` for WRAP-V's `VML`). -/
theorem Env.endKS_wrapBack_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {new : Value} {e₁ : PathElem} (hks : Env.SimKitKS D Δ Γ [] Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hV : Env.VisNS_m216A Γ Ω) (hw : EnvWrite Ω π new Ω₁)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors)
    (hback : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w' : Value), EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      (∃ T', q = π ++ (e₁ :: T') ∧
        EnvRead Ω (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
        (∀ a, Ω.InsideFoldedHiding (π ++ T') a → Ω₁.InsideFoldedHiding q a)) ∨
      ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
        ∃ w, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ new w')))
    (hcrossKS : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
      (S : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      π = q ++ (.deref :: S) → Write w₀ S new w →
      Ω.OutsideCurFrame q ∧ (α₀ ∈ Ω.hidden.toFinset ∨ a ∈ Ω.hidden.toFinset) →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p)
    :
    Env.SimKitKS D Δ Γ [] Ω₁ ∧
      ((∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
        (S : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        π = q ++ (.deref :: S) → Write w₀ S new w →
        ((α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω) ∨
          (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω)) →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) →
        Env.FksViewHidUnprot_m112D D Δ Γ Ω₁) := by
  have hU : Ω₁.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, hE⟩ := hw; rw [hE, Env.upConstraints_update]
  have hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω := Env.hctx_congr (fun x => by rw [hhid]) hanc hU
  have hprot : ∀ G : BC.LftCtx, Env.prot G Ω₁ = Env.prot G Ω := fun G =>
    Env.prot_congr_perm rfl hanc
  have hlen : Ω₁.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hch : ∀ y, ∀ η ∈ Env.chain Ω y, η ∈ Env.chain Ω₁ y := fun y η hη => by
    rwa [Env.chain_congr_perm (fun x => by rw [hhid]) hanc y]
  /- the classification, at any gate `G` the crossing transfer serves -/
  have key : ∀ (G : Path → Lifetime → Lifetime → Prop),
      (∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value)
        (S : PathElems), EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        π = q ++ (.deref :: S) → Write w₀ S new w → G q α₀ a →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) →
      ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        (∀ q₀, q₀.pos = q.pos → G q₀ α₀ a) →
        ∃ q₀ w₀, q₀.pos = q.pos ∧ EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
          (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
            HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) ∧
          (∀ y, Ω.InsideFoldedHidingChain q₀ y → Ω₁.InsideFoldedHidingChain q y) := by
    intro G hcross q ℓ α₀ a τ0 τp w hq hG
    rcases hback q ℓ α₀ (some a) τ0 τp w hq with ⟨T', rfl, h₀, hIFH⟩ |
      ⟨hnb, w₀, h₀, rfl | ⟨P₂, hπ, hW⟩⟩
    · exact ⟨π ++ T', w, rfl, h₀, fun _ h => h, fun y =>
        Env.InsideFoldedHidingChain.transport (hch y) (fun β h => hIFH β h)⟩
    · exact ⟨q, w, rfl, h₀, fun _ h => h, fun y =>
        Env.InsideFoldedHidingChain.transport (hch y)
          (fun β h => (hw.insideFoldedHiding_iff q hnb).mpr h)⟩
    · exact ⟨q, w₀, rfl, h₀, hcross q ℓ α₀ a τ0 τp w₀ w P₂ hq h₀ hπ hW (hG q rfl), fun y =>
        Env.InsideFoldedHidingChain.transport (hch y)
          (fun β h => (hw.insideFoldedHiding_iff q hnb).mpr h)⟩
  have hout : ∀ q q₀ : Path, q₀.pos = q.pos → Ω₁.OutsideCurFrame q → Ω.OutsideCurFrame q₀ :=
    fun q q₀ hp ho => by
      unfold Env.OutsideCurFrame at ho ⊢
      rw [hp, ← hlen]
      exact ho
  refine ⟨hks.stepV_m216A hV hctx hhid (hprot Γ)
      (Env.frz_congr_perm_cE2 hanc) fun q ℓ α₀ a τ0 τp w hq ho hh => ?_,
    fun hcrossF => hfv.stepV_m216A hV hctx hhid (hprot Γ) fun q ℓ α₀ a τ0 τp w hq hg => ?_⟩
  · obtain ⟨q₀, w₀, hp, h₀, hk, hifhc⟩ := key
      (fun q α₀ a => Ω.OutsideCurFrame q ∧ (α₀ ∈ Ω.hidden.toFinset ∨ a ∈ Ω.hidden.toFinset))
      hcrossKS q ℓ α₀ a τ0 τp w hq fun q₀ hp => ⟨hout q q₀ hp ho, hh⟩
    exact ⟨q₀, w₀, h₀, hk, hifhc α₀, hout q q₀ hp ho⟩
  · obtain ⟨q₀, w₀, -, h₀, hk, hifhc⟩ := key
      (fun _ α₀ a => (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω))
      hcrossF q ℓ α₀ a τ0 τp w hq fun _ _ => hg
    exact ⟨q₀, w₀, h₀, hk, hifhc⟩

/-! ### Round m216A: the End kit along the exit pass

The exit pass (`end_pins_exit_carry_with`: the pins of policy P, then the live steps of
`Env.ExitLiveStepCarryE_m115I`) carries `Env.EndKit_m196C` from its start, where it is read from the
rows `Env.SimKitOpen.bridge` / `fksVA` (`end_pins_exit_carry_of`), to its end. Here: the pins. -/

/-- **Both stored landing clauses are kept by the pins of policy P** (`Env.landingOuter_pin_m196C`
    on the pin's write; the pin keeps the hidden lifetimes and the anchor pairs). -/
theorem Env.landingPair_pinStable_m216A (D : BC.DeclCtx) (Γ : BC.LftCtx) :
    Env.PinStable Γ (fun Ω => Env.LoansLandedOuter D Γ Ω ∧ Env.PromiseLandedOuter D Γ Ω) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw (.base hl hrr) (by simp only [Value.hidden])
  have hanc : Ω'.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw (.base hl hrr)
      (by simp only [Value.anchorList, Value.folds])
  exact Env.landingOuter_pin_m196C hk.1 hk.2 (.base hl hrr) hw (fun a => by rw [hhid])
    (fun p => hanc.mem_iff)

/-- **`Env.CurHiddenPinned2V` is kept by the pins of policy P** (each pin writes a pinning
    blocker `.pinnedMutBorrow`). -/
theorem Env.curHiddenPinned2V_pinStable (Γ : BC.LftCtx) :
    Env.PinStable Γ (Env.CurHiddenPinned2V Γ) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hp2V
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hhid : Ω'.hidden = Ω.hidden :=
    EnvWrite.hidden_eq hw (.base hl hrr) (by simp only [Value.hidden])
  have hanc : Ω'.anchors.Perm Ω.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw (.base hl hrr)
      (by simp only [Value.anchorList, Value.folds])
  exact hp2V.writeBlocker hw (fun _ => by simp [Value.PinBlocks]) (by intros; simp)
    (fun a => by rw [hhid]) (fun p => hanc.mem_iff)

/-- **The End kit across the pins of policy P** (`end_pins_outer`, `end_pins_dead_pending`, the
    exit PIN; any run of pins, `hpin`), from the FKS-free part of `sim_inv` at the run's source
    (for `Env.VisNS_m216A`): landing and promise by `Env.landingPair_pinStable_m216A`, the kill-step
    half and F‴ₕ by `Env.endKS_pinStable_m216A`. No row, no residue. -/
theorem Env.EndKit_m196C.endPins_m216A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (hk : Env.EndKit_m196C D Δ Γ Ω) (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hpin : ∀ K : Env → Prop, Env.PinStable Γ K → K Ω → K Ω₁) : Env.EndKit_m196C D Δ Γ Ω₁ :=
  have hl := hpin _ (Env.landingPair_pinStable_m216A D Γ)
    ⟨hk.loansLandedOuter, hk.promiseLandedOuter⟩
  have hs := hpin _ (Env.endKS_pinStable_m216A D Δ Γ)
    ⟨⟨hk.simKitKS, hk.fksViewHidUnprot⟩, hcore.visNS_m216A⟩
  ⟨hl.1, hl.2, hs.1.1, hs.1.2, hpin _ (Env.curHiddenPinned2V_pinStable Γ) hk.curHiddenPinned2V⟩

end BorrowCheck.LLBCA

end
