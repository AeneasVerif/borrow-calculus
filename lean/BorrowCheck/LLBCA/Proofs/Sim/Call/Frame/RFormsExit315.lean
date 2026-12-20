module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFormsPin315
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndKitExit216
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersExitPass252

/-!
# The gated reach-tracked forms along the End exit's pass (round m315B, R2-rest of
`reports/bc3-wI-m311.md`)

`Env.RFormsGE_m315B` (`Env.RFormsG_m297A`) across every step of the exit pass, for a reach-tracked
selection `S` of hidden lifetimes whose borrows are unexposed (P3-N at the family `S`, depth `0`,
which the step contract carries for every family):
* **no visible V2 source**: a visible position is exposed (`Value.exposedMB_of_visible_m315B`), so
  an unexposed subject is never visible (`Env.TrackedUnexposed.notVisible_m315B`); hence the
  "visible V2 source buried by an exit `⊥`-wrap" of `reports/bc3-wA-m302.md` cp. 3 does not occur,
  and no step needs the blocker `Env.killStep_forgetBlocked_m279I` (the pins of policy P and DEMOTE,
  which also hide their content from the visible paths, are covered the same way);
* the per-step lemma `Env.RFormsGE_m315B.stepV_m315B` (`Env.RFormsG_m297A.stepV_m302A`, verbatim);
* the step shapes: a write of a node with the same fold data (`sameFold_m315B`,
  `inContent_m315B`) and a wrap (`wrapBack_m315B`), with the crossing transfer of the KS twins
  (`Env.endKS_sameFold_m216A`, `Env.endKS_inContent_m216A`, `Env.endKS_wrapBack_m216A`);
* the exit steps: `cascadeStep_m315B` (LOWER, NORM, ActNORM, ActLOWER, DEMOTE), `exitCascade_m315B`,
  `exitWrap_m315B`, `exitWrapV_m315B`, `exitWrapDR_m315B`, `pinStable_m315B`; the crossing facts are
  those `EndKitExit216.lean` reads.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}
/-- (round m468A: the `Value.SameFoldK_m468A` form of `inContent_m315B`) **The gated forms across a rewrite of one node in a container's content** (the twin of
    `Env.endKS_inContent_m216A`'s KS half, the same premises). -/
theorem Env.RFormsGE_m315B.inContent_K_m468A {Γ : BC.LftCtx} {k : Nat} {S H : Finset Lifetime} {Ω : Env}
    {i : Nat} {root out K K' c c' old new : Value} {Q P : PathElems} {e₀ : PathElem}
    (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hl : Ω.lookup i = some root) (hK : Read root Q K)
    (hwK : Write root Q K' out) (hct : K.IsContentContainer) (hc : K.childAt e₀ = some c)
    (hc' : K'.childAt e₀ = some c') (hrc : Read c P old) (hwK₁ : Write K (e₀ :: P) new K')
    (hs : old.SameFoldK_m468A new) (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hclKS : Ω.curFrame.bindings.length ≤ i →
      ∀ (S' S₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value),
        P = S' ++ .deref :: S₂ → Read c S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read c' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w₀ S₂ new w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) (Ω.update i out) := by
  have hl₁ : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hK' : Read out Q K' := Write.readback hwK
  have hr : EnvRead Ω ⟨i, Q ++ e₀ :: P⟩ old :=
    .base hl (hK.append (Read.cons_iff.mpr ⟨c, hc, hrc⟩))
  have hw : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ new (Ω.update i out) :=
    .base hl (Write.append hK hwK₁ hwK) rfl
  refine h.sameFold_K_m468A hU hSh hr hw hs hhid hanc hnew
    fun q ℓ α₀ a τ0 τp w₀ w S₂ hq h₀ hπ hW ⟨ho, _⟩ b ht => ?_
  rcases hw.crossedInContent_m216A hl hK hct hq h₀ hπ with he | ⟨S', rfl, hP⟩
  · unfold HasType at ht ⊢
    rw [he]
    exact ht
  · have hfr : Ω.curFrame.bindings.length ≤ i := ho
    exact hclKS hfr S' S₂ ℓ α₀ a τ0 τp w₀ w hP (EnvRead.inContent_m216A hl hK hc h₀)
      (EnvRead.inContent_m216A hl₁ hK' hc' hq) hW b ht

/-- **The gated forms across a rewrite of one node in a container's content** (the twin of
    `Env.endKS_inContent_m216A`'s KS half, the same premises). -/
theorem Env.RFormsGE_m315B.inContent_m315B {Γ : BC.LftCtx} {k : Nat} {S H : Finset Lifetime} {Ω : Env}
    {i : Nat} {root out K K' c c' old new : Value} {Q P : PathElems} {e₀ : PathElem}
    (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hl : Ω.lookup i = some root) (hK : Read root Q K)
    (hwK : Write root Q K' out) (hct : K.IsContentContainer) (hc : K.childAt e₀ = some c)
    (hc' : K'.childAt e₀ = some c') (hrc : Read c P old) (hwK₁ : Write K (e₀ :: P) new K')
    (hs : old.SameFold new) (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hnew : ∀ ℓ α₀ a τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hclKS : Ω.curFrame.bindings.length ≤ i →
      ∀ (S' S₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₀ w : Value),
        P = S' ++ .deref :: S₂ → Read c S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read c' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Write w₀ S₂ new w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) (Ω.update i out) :=
  Env.RFormsGE_m315B.inContent_K_m468A h hU hSh hl hK hwK hct hc hc' hrc hwK₁ hs.toK_m468A hhid hanc hnew hclKS

/-! ### The exit pass -/

/-- **The gated forms across a step of the End exit's live cascade** (the KS half of
    `Env.EndKit_m196C.cascadeStep_m216A`, the same crossing facts: LOWER's header subtyping, NORM's
    outer zero crossing, ActNORM's kept form, ActLOWER's transfer, DEMOTE's crossing record). -/
theorem Env.RFormsGE_m315B.cascadeStep_m315B {Γ : BC.LftCtx} {k : Nat} {S H : Finset Lifetime}
    {Ω Ω' : Env} (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hcore : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hst : Env.ExitCascadeStep D Δ Γ Ω Ω') :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω' := by
  obtain ⟨-, -, -, -, -, hhid, hanc, -, -⟩ := Env.ExitCascadeStep.facts hcore hpre hst
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := hst
  rotate_right 1
  · rcases hAB with hAB | hAB
    rotate_right 1
    · /- round m552A: ActLOWER-BA (SYNC-A's container, ActLOWER-B's node), current frame -/
      obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, β, τ_p, τ_f, τ'_p, τ'_f, c₁, hget, hrK, hwK, hs,
        hc, -, hrc, hwP, -, -, hwu, hcur, -, rfl⟩ := hAB.pos
      obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
      have hc' : (u.actSet c').childAt .loan = some c' := by
        cases u with
        | activatedResBorrow => simp [Value.actSet, Value.childAt]
        | activatedResLoan => simp [Value.actSet, Value.childAt]
        | _ => simp [Value.actStored] at hs
      exact h.inContent_m315B (e₀ := .loan) hU hSh (by simp [Env.lookup, hget]) hrK hwK hctK hc
        hc' hrc hwu (Value.SameFold.arbStored_m512A a τ_p β τ_f τ'_p τ'_f c₁) hhid hanc'
        (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
    /- round m512A: ActLOWER-B (fold field, current frame) -/
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, a, β, τ_p, τ_f, τ'_p, τ'_f,
        c, f', hget, hcur, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hAB
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    exact h.inContent_m315B (e₀ := .field k) (c' := f') hU hSh (by simp [Env.lookup, hget]) hrK
      hwK (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget' rfl rfl hwP)
      (Value.SameFold.arbStored_m512A _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
  rotate_right 1
  · /- round m483A: ActNRAISE (SYNC-A's container, NRAISE's node), current frame -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, hget, hrK, hwK,
      hs, hc, -, hrc, hwP, -, -, hwu, hcur, -, rfl⟩ := hAR.pos
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    exact h.inContent_m315B (e₀ := .loan) hU hSh (by simp [Env.lookup, hget]) hrK hwK hctK hc hc'
      hrc hwu (Value.SameFold.adtHeaderTy_m335A _ _ _ _ _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
  rotate_right 2
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hi, -, -, -, -, -, -, hin, hrAll, hwAll, -,
      rfl⟩ := hAM.pos_m475B
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hr : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c := .base hl hrAll
    have hww : EnvWrite Ω ⟨i, Q ++ [.loan]⟩ (.shrLoan true ℓ ρ c) (Ω.update i out) :=
      .base hl hwAll rfl
    refine h.wrapBack_m315B hU hSh hww hhid hanc' (EnvWrite.matBack_m475B hin hr hww)
      fun q ℓ' α₀ a' τ0 τp w₀ w S hq h₀ hπ hW ⟨ho, _⟩ b' ht => ?_
    exfalso
    unfold Env.OutsideCurFrame at ho
    rw [show q.pos = i from (congrArg Path.pos hπ).symm] at ho
    omega
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, hcur, -, rfl⟩ := hNU
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    exact h.inContent_K_m468A (e₀ := .field k) (c' := f') hU hSh (by simp [Env.lookup, hget]) hrK
      hwK (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget' rfl rfl hwP)
      Value.sameFoldK_unfold_m468A hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
  · /- round m477A: ActNUNFOLD (SYNC-A's container, NUNFOLD's node) -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, hd, τs, vs, φ, hget, hrK, hwK, hs,
      hc, -, hrc, hwP, -, -, hwu, -, -, hcur, -, rfl⟩ := hAU.pos
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    exact h.inContent_K_m468A (e₀ := .loan) hU hSh (by simp [Env.lookup, hget]) hrK hwK hctK hc
      hc' hrc hwu Value.sameFoldK_unfold_m468A hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
  rotate_right 3
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
      hrK, hwK, hs, hc, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := hAD
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact h.inContent_m315B (e₀ := .loan) hU hSh (by simp [Env.lookup, hget]) hrK hwK hctK hc hc'
      hrc hwu (Value.SameFold.demote ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun _ S' S₂ ℓ' α₀' a' τ0 τp w₀ _ hPe hr₀ _ _ =>
        absurd hr₀ (fun hr₁ => hP.noMbAbove hPe (List.cons_ne_nil _ _) hr₁ ℓ' α₀' (some a') τ0 τp w₀ rfl)
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, -, hrK, hwK, hs, hc, hwfK, -,
      hrc, hwP, -, -, -, rfl⟩ := hAH
    have hD : D.WellFormed := by
      have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
        simpa only [Env.consAnonList_nil] using hcore.core.wellFormedAndLive
      exact hwfL.declsWf
    have hwc : c.WeakWellFormed D Δ := (Value.actStored_wellFormed hs hc hwfK).weak hD
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact h.inContent_m315B (e₀ := .loan) hU hSh (by simp [Env.lookup, hget]) hrK hwK hctK hc hc'
      hrc hwu (Value.SameFold.hide_m356B ℓ γ w) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun _ S' S₂ ℓ' α₀' a' τ0 τp w₀ w' hPe hr₀ _ hW b ht => by
        subst hPe
        exact Write.hideCross_m408C hrc hr₀ hW hwc _ ht
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, hget, hrK, hwK, hs,
      hc, -, hrc, hwP, -, -, hwu, hcur, -, rfl⟩ := hSA.pos
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    exact h.inContent_m315B (e₀ := .loan) hU hSh (by simp [Env.lookup, hget]) hrK hwK hctK hc hc'
      hrc hwu (Value.SameFold.arlFuture a τ_p τ_c β τ_f τ'_f c₁) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, hT₁, hcomp, -, -, -, -,
      rfl⟩ := hL
    have htr : ∀ (S' S₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w₀ w : Value), P = S' ++ .deref :: S₂ →
        Read vs[k] S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
        Read f' S' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        Write w₀ S₂ (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) w →
        ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p := by
      intro S' S₂ ℓ α₀ a τ0 τp w₀ w hP hr₀ _ hW b ht
      have hrS : Read w₀ S₂ (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) := by
        rw [hP] at hrc
        obtain ⟨m, hm, hmS⟩ := Read.split hrc
        obtain rfl := Read.det hm hr₀
        obtain ⟨c₁, hc₁, hrc₁⟩ := Read.cons_iff.mp hmS
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        exact hrc₁
      unfold HasType at ht ⊢
      have hvw₀ : w₀.VariantsWf D Δ.toBC :=
        (((((hcore.core.wellFormedAndLive.toWellFormed.variantsWf.root
          (show Ω.lookup i = some root by simp [Env.lookup, hget])).read hrK).child (e := .field k)
          (by simp [Value.childAt, hk'])).read hr₀).child (e := .deref) rfl)
      exact BC.Subtype.trans (Write.subtype_back_le hW hrS
        (Value.lowerHeader_subtype_back_m224B hT₁ hlen₁ hcomp b) hvw₀ ∅) ht
    have hget'' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    exact h.inContent_m315B (e₀ := .field k) (c' := f') hU hSh (by simp [Env.lookup, hget]) hrK
      hwK (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget'' rfl rfl hwP)
      (Value.SameFold.adtHeader _ _ _ _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun _ => htr
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, hout, rfl⟩ := hN
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    exact h.inContent_m315B (e₀ := .field k) (c' := f') hU hSh (by simp [Env.lookup, hget]) hrK
      hwK (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget' rfl rfl hwP)
      (Value.SameFold.mutBorrow ℓ α₀ α none τ_p_0 τ_p w) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun ho S' S₂ ℓ' α₀' a' τ0 τp w₀ _ hP hr₀ _ _ =>
        absurd hr₀ ((hout.1 ho).1 S' S₂ ℓ' α₀' (some a') τ0 τp w₀ hP)
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, hout, rfl⟩ := hA
    obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
    have hc' : (u.actSet c').childAt .loan = some c' := by
      cases u with
      | activatedResBorrow => simp [Value.actSet, Value.childAt]
      | activatedResLoan => simp [Value.actSet, Value.childAt]
      | _ => simp [Value.actStored] at hs
    obtain ⟨-, -, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact h.inContent_m315B (e₀ := .loan) hU hSh (by simp [Env.lookup, hget]) hrK hwK hctK hc hc'
      hrc hwu (Value.SameFold.mutBorrow ℓ α₀ α none τ_p_0 τ_p w) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun ho S' S₂ ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ hr₁ _ =>
        (hout.1 ho).2.2.2.transfer_m213A hP hr₀ hr₁
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, ⟨-, hout⟩, -, rfl⟩ := hAL
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    exact h.inContent_m315B (e₀ := .field k) (c' := f') hU hSh (by simp [Env.lookup, hget]) hrK
      hwK (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget' rfl rfl hwP)
      (Value.SameFold.arlFuture a τ_p τ_c β τ_f τ'_f c) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun ho S' S₂ ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ _ hW b ht =>
        (hout.1 ho).1 S' S₂ ℓ' α₀' (some a') τ0 τp w₀ w' hP hr₀ hW _ ht
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, hcr, -, -, -, -, rfl⟩ := hDm
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    exact h.inContent_m315B (e₀ := .field k) (c' := f') hU hSh (by simp [Env.lookup, hget]) hrK
      hwK (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget' rfl rfl hwP)
      (Value.SameFold.demote ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he)
      fun _ S' S₂ ℓ' α₀' a' τ0 τp w₀ w' hP hr₀ _ hW b ht =>
        hcr S' S₂ ℓ' α₀' (some a') τ0 τp w₀ w' hP hr₀ hW _ ht
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk', P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, hcur, -,
      rfl⟩ := hNR
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk'
    exact h.inContent_m315B (e₀ := .field k) (c' := f') hU hSh (by simp [Env.lookup, hget]) hrK
      hwK (by simp [Value.IsContentContainer]) (by simp [Value.childAt, hk'])
      (by simp [Value.childAt, hk']) hrc (.fieldAdt rfl hget' rfl rfl hwP)
      (Value.SameFold.adtHeaderTy_m335A _ _ _ _ _ _ _ _ _ _ _) hhid hanc'
      (fun _ _ _ _ _ _ he => by cases he) fun ho => absurd ho (Nat.not_le.mpr hcur)

/-- The hidden lifetimes and the anchor pairs along the End exit's live cascade. -/
theorem Env.exitCascade_hidAnc_m315B {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hcore : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω) :
    Ω₁.hidden = Ω.hidden ∧ Ω₁.anchors = Ω.anchors := by
  induction hch with
  | refl => exact ⟨rfl, rfl⟩
  | tail hch' hs ih =>
      obtain ⟨-, hcm, hpm⟩ := Env.exitCascade_pos hch' hcore hpre
      obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := Env.ExitCascadeStep.facts hcm hpm hs
      exact ⟨hhid.trans ih.1, hanc.trans ih.2⟩

/-- **The gated forms along the End exit's live cascade** (the context is kept: the hidden
    lifetimes and the anchor pairs are; P3-N at the family `S` by `Env.exitCascade_tuN_m243A`). -/
theorem Env.RFormsGE_m315B.exitCascade_m315B {Γ : BC.LftCtx} {k : Nat} {S H : Finset Lifetime}
    {Ω Ω₁ : Env} (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hcore : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω) :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω₁ := by
  induction hch with
  | refl => exact h
  | @tail Ω₂ Ω₃ hch' hs ih =>
      obtain ⟨hpos₂, hcm, hpm⟩ := Env.exitCascade_pos hch' hcore hpre
      obtain ⟨hhid₂, hanc₂⟩ := Env.exitCascade_hidAnc_m315B hch' hcore hpre
      have hctx : Env.hctx Γ Ω₂ = Env.hctx Γ Ω :=
        Env.hctx_congr (fun x => by rw [hhid₂]) (fun p => by rw [hanc₂]) hpos₂.upEq
      have ih' : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω₂) Ω₂ := by rw [hctx]; exact ih
      have h₃ := ih'.cascadeStep_m315B (Env.exitCascade_tuN_m243A hch' _ _ hU)
        (fun x hx => by rw [hhid₂]; exact hSh x hx) hcm hpm hs
      rwa [hctx] at h₃

/-- **The gated forms across the End exit's terminal `⊥`-WRAP** (the KS half of
    `Env.EndKit_m196C.exitWrap_m216A`: the borrows below the wrapped node move one `bot` down, a
    crossed borrow above the content container keeps its BC view, inside it the field arm crosses
    no mutable borrow and an outer activated arm records the kept form). -/
theorem Env.RFormsGE_m315B.exitWrap_m315B {Γ : BC.LftCtx} {k : Nat} {S H : Finset Lifetime}
    {Ω Ω' : Env} (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hcore : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hw : Env.ExitWrapStep D Δ Γ Ω Ω') :
    Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω' := by
  obtain ⟨-, -, -, -, -, hhid, hanc, -, -, -⟩ := hw.facts hcore hpre
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  obtain ⟨i, root, out, Q, K, K', e₀, P, c, c', old, τ_b, hl, hK, hwKr, hct, hc, hc', hrc, hwK₁,
      rfl, hcr⟩ : ∃ (i : Nat) (root out : Value) (Q : PathElems) (K K' : Value) (e₀ : PathElem)
      (P : PathElems) (c c' old : Value) (τ_b : BC.Ty),
      Ω.lookup i = some root ∧ Read root Q K ∧ Write root Q K' out ∧ K.IsContentContainer ∧
      K.childAt e₀ = some c ∧ K'.childAt e₀ = some c' ∧ Read c P old ∧
      Write K (e₀ :: P) (.bot (some old) τ_b) K' ∧ Ω' = Ω.update i out ∧
      ((∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
          ¬ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ∨
        Env.ActCrossKC_m233A D Δ Γ Ω i c c' P ⟨i, Q ++ e₀ :: P⟩) := by
    rcases hw with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -,
        hrc, hwP, -, -, -, -, -, -, -, -, -, hkept, rfl⟩ |
      ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -, hrK,
        hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, hnc, rfl⟩ |
      ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, hcur, -, hrK,
        hwK, -, ⟨-, hrc, hwP, -⟩, -, -, hcf, rfl⟩
    · obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
      have hc' : (u.actSet c').childAt .loan = some c' := by
        cases u with
        | activatedResBorrow => simp [Value.actSet, Value.childAt]
        | activatedResLoan => simp [Value.actSet, Value.childAt]
        | _ => simp [Value.actStored] at hs
      obtain ⟨-, -, -, hwu, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
      exact ⟨i, root, out, Q, u, u.actSet c', .loan, P, c, c', n, τ_b,
        by simp [Env.lookup, hget], hrK, hwK, hctK, hc, hc', hrc, hwu, rfl, .inr hkept⟩
    · have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
      exact ⟨i, root, out, Q, .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ,
        .adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ, .field k, P, vs[k], f', c, τ_b,
        by simp [Env.lookup, hget], hrK, hwK, by simp [Value.IsContentContainer],
        by simp [Value.childAt, hk], by simp [Value.childAt, hk], hrc,
        .fieldAdt rfl hget' rfl rfl hwP, rfl,
        .inl fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP => hnc P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP⟩
    · have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
      exact ⟨i, root, out, Q, .adt T n false (some (αs, θ₀)) τs vs ηs ζ φ,
        .adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ, .field k, P, vs[k], f', c, τ_b,
        by simp [Env.lookup, hget], hrK, hwK, by simp [Value.IsContentContainer],
        by simp [Value.childAt, hk], by simp [Value.childAt, hk], hrc,
        .fieldAdt rfl hget' rfl rfl hwP, rfl, .inr ⟨fun h => absurd h hcur, fun _ => .inr hcf⟩⟩
  have hl₁ : (Ω.update i out).lookup i = some out := Env.lookup_update_self hl
  have hK' : Read out Q K' := Write.readback hwKr
  have hrAll : Read root (Q ++ e₀ :: P) old := hK.append (Read.cons_iff.mpr ⟨c, hc, hrc⟩)
  have hr : EnvRead Ω ⟨i, Q ++ e₀ :: P⟩ old := .base hl hrAll
  have hww : EnvWrite Ω ⟨i, Q ++ e₀ :: P⟩ (.bot (some old) τ_b) (Ω.update i out) :=
    .base hl (Write.append hK hwK₁ hwKr) rfl
  have hpos : ∀ (q : Path) (S₂ : PathElems), (⟨i, Q ++ e₀ :: P⟩ : Path) = q ++ (.deref :: S₂) →
      q.pos = i := fun q S₂ h => (congrArg Path.pos h).symm
  refine h.wrapBack_m315B hU hSh hww hhid hanc'
    (fun q ℓ α₀ α τ0 τp w' hq => (Call.EnvWrite.insertBot_back hr hww hq).imp
      (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id)
    fun q ℓ α₀ a τ0 τp w₀ w S₂ hq h₀ hπ hW ⟨ho, _⟩ b ht => ?_
  rcases hww.crossedInContent_m216A hl hK hct hq h₀ hπ with he | ⟨S', rfl, hP⟩
  · unfold HasType at ht ⊢
    rw [he]
    exact ht
  · have hr₀ : Read c S' (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) :=
      EnvRead.inContent_m216A hl hK hc h₀
    have hr₁ : Read c' S' (.mutBorrow ℓ α₀ (some a) τ0 τp w) :=
      EnvRead.inContent_m216A hl₁ hK' hc' hq
    have hfr : Ω.curFrame.bindings.length ≤ i := by
      unfold Env.OutsideCurFrame at ho
      rw [hpos _ S₂ hπ] at ho
      exact ho
    rcases hcr with hnc | hkc
    · exact absurd hr₀ (hnc S' S₂ ℓ α₀ (some a) τ0 τp w₀ hP)
    · exact (hkc.1 hfr).transfer_m213A hP hr₀ hr₁ b ht

/-- **The gated forms across WRAP-V** (the KS half of `Env.EndKit_m196C.exitWrapV_m224B`: the
    borrows below move one `loan` down, a crossed borrow keeps its BC view or, in an outer frame,
    transfers its typing, `Env.WrapVCrossOk`). -/
theorem Env.RFormsGE_m315B.exitWrapV_m315B {Γ : BC.LftCtx} {k : Nat} {S H : Finset Lifetime}
    {Ω Ω' : Env} (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hwv : Env.ExitWrapVStep D Δ Γ Ω Ω') : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω' := by
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  rcases hwv with hwv | hwv
  swap
  · /- round m350B: the fold-field arm (current frame): every gated crossed borrow is outer -/
    obtain ⟨i, x, root, out, W, N, ρ, τ_N, hfr, hget, hrAll, hwAll, rfl⟩ := hwv.envWrite
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hr : EnvRead Ω ⟨i, W⟩ N := .base hl hrAll
    have hww : EnvWrite Ω ⟨i, W⟩ (.virtualMutLoan ρ ρ N τ_N []) (Ω.update i out) :=
      .base hl hwAll rfl
    refine h.wrapBack_m315B hU hSh hww hhid hanc'
      (fun q ℓ α₀ α τ0 τp w' hq => (EnvWrite.insertVml_back hr hww hq).imp
        (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id)
      fun q ℓ α₀ a τ0 τp w₀ w S₂ hq h₀ hπ hW ⟨ho, _⟩ b ht => ?_
    rcases hfr with ⟨hcur, -⟩ | ⟨-, -, -, hck⟩
    · /- current frame: the gated borrow is outer, absurd -/
      exfalso
      unfold Env.OutsideCurFrame at ho
      rw [show q.pos = i from (congrArg Path.pos hπ).symm] at ho
      omega
    · /- outer frame: every crossed borrow keeps its content's BC view -/
      unfold HasType at ht ⊢
      rw [hck q S₂ ℓ α₀ (some a) τ0 τp w₀ w h₀ hπ hW]
      exact ht
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -, hrc,
    hwP, -, -, -, -, -, -, -, -, htup, rfl⟩ := hwv
  obtain ⟨hcrs, -, -, -⟩ := htup
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hr : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ n := .base hl hrAll
  have hww : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩ (.virtualMutLoan ρ ρ n τ_N []) (Ω.update i out) :=
    .base hl hwAll rfl
  refine h.wrapBack_m315B hU hSh hww hhid hanc'
    (fun q ℓ α₀ α τ0 τp w' hq => (EnvWrite.insertVml_back hr hww hq).imp
      (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id)
    fun q ℓ α₀ a τ0 τp w₀ w S₂ hq h₀ hπ hW ⟨ho, _⟩ b ht => ?_
  rcases hww.crossedInContent_m216A hl hrK hctK hq h₀ hπ with he | ⟨S', rfl, hP⟩
  · unfold HasType at ht ⊢
    rw [he]
    exact ht
  · have hr₀ : Read c S' (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) :=
      EnvRead.inContent_m216A hl hrK hc h₀
    rcases hcrs with hcrs | ⟨hcur, -⟩
    swap
    · /- round m350B: (CF) in the current frame: the gated borrow is outer, absurd -/
      exfalso
      unfold Env.OutsideCurFrame at ho
      exact absurd ho (Nat.not_le.mpr hcur)
    obtain ⟨-, hct⟩ := hcrs S' (.deref :: S₂) hP (List.cons_ne_nil _ _) ℓ α₀ (some a) τ0 τp w₀
      hr₀
    rcases hct with hcur | hT
    · exact absurd ho hcur
    · exact hT S₂ w hP hW _ (BC.Ctx.Le.kill_self _ b) ht

/-- **The gated forms across a W-DR step** (the KS half of `Env.EndKit_m196C.exitWrapDR_m216A`: the
    borrows below move one `bot` down; a crossed borrow keeps its BC view or carries its typing by
    the gate; the current-frame arm crosses no outer borrow). -/
theorem Env.RFormsGE_m315B.exitWrapDR_m315B {Γ : BC.LftCtx} {k : Nat} {S H : Finset Lifetime}
    {Ω Ω' : Env} (h : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω)
    (hU : Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω) (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hwd : Env.ExitWrapDRStepG D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) : Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω' := by
  have hD : D.WellFormed := hcore.core.wellFormedAndLive.declsWf
  have hanc' : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  rcases hwd.2 with hg | ⟨π, n, d, hr, hw, hdw, -, -, hcur, -⟩
  swap
  · refine h.wrapBack_m315B hU hSh hw hhid hanc'
      (fun q ℓ α₀ α τ0 τp w' hq => (EnvWrite.insertDW_back hdw hr hw hq).imp
        (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id)
      fun q ℓ α₀ a τ0 τp w₀ w S₂ hq h₀ hπ hW ⟨ho, _⟩ => ?_
    have hp : π.pos = q.pos := by rw [hπ]; rfl
    refine absurd ?_ hcur
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [hp]
  obtain ⟨π, n, d, hr, hw, hdw⟩ := hwd.1.deadWrite_m216A
  refine h.wrapBack_m315B hU hSh hw hhid hanc'
    (fun q ℓ α₀ α τ0 τp w' hq => (EnvWrite.insertDW_back hdw hr hw hq).imp
      (fun ⟨T', h1, h2, h3, _⟩ => ⟨T', h1, h2, h3⟩) id)
    fun q ℓ α₀ a τ0 τp w₀ w S₂ hq h₀ hπ hW _ b ht => ?_
  by_cases hkept : ∃ w₁, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ0 τp w₁) ∧ w.toBC = w₁.toBC
  · obtain ⟨w₁, h₁, he⟩ := hkept
    obtain ⟨p, Q⟩ := q
    cases EnvRead.det h₀ h₁
    unfold HasType at ht ⊢
    rw [he]
    exact ht
  · exact (hg π n d hr hw hdw q ℓ α₀ (some a) τ0 τp w w₀ S₂ hq h₀ hπ hW hkept b ht).hasType hD


end BorrowCheck.LLBCA

end
