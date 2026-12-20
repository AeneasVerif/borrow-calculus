module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkFFVge605
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCov466
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.FFNormHide603

/-!
# FF-NORM in the post-phase walk: the readers' cases (round m605B)

`reports/bc3-wB-m605.md`. The readers of the walk's sixth kind (`Env.PostWalkStepFF_m605B`) that need
the fields' VGE: the trigger cover (`Env.TrigCov_m466B`) is kept — a subject inside the rewritten fold
is one of the old fold at the same position (pin path, pinnability and IFR position going back across
the VGE), its (R) carried by the fields' interface; a subject outside it keeps its content's BC view; the
visible nodes above every subject are at or above the fold, with their BC views kept.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## A fold and its fields as a tuple -/

theorem Value.pinAlong_adt_tuple_m605B {T : String} {n : Nat} {c : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {e : PathElem} {R : PathElems} :
    (Value.adt T n c hd τs vs ηs ζ φ).PinAlong (e :: R) ↔ (Value.tuple vs).PinAlong (e :: R) := by
  cases e with
  | field i => exact Iff.rfl
  | deref | loan | bot | var | cycle | ifThenElse => exact Iff.rfl

theorem Value.revealableAlong_adt_tuple_m605B {T : String} {n : Nat} {c : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {e : PathElem} {R : PathElems} :
    (Value.adt T n c hd τs vs ηs ζ φ).RevealableAlong (e :: R) ↔
      (Value.tuple vs).RevealableAlong (e :: R) := by
  cases e with
  | field i => exact Iff.rfl
  | deref | loan | bot | var | cycle | ifThenElse => exact Iff.rfl

/-- A tuple blocks no pinning. -/
theorem Value.tuple_not_pinBlocks_m605B {H : Lifetime → Prop} {vs : List Value} :
    ¬ (Value.tuple vs).PinBlocks H := by
  simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- The pinnability of a path strictly below a fold: the fold's own hiding, and the path in its
    fields as a tuple. -/
theorem Value.pinnableAlong_adt_iff_m605B {H : Lifetime → Prop} {T : String} {n : Nat}
    {c : Bool} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {e : PathElem} {R : PathElems} :
    (Value.adt T n c hd τs vs ηs ζ φ).PinnableAlong H (e :: R) ↔
      ¬ (Value.adt T n c hd τs vs ηs ζ φ).PinBlocks H ∧ (Value.tuple vs).PinnableAlong H (e :: R) := by
  constructor
  · intro h
    refine ⟨h [] e R _ rfl (.base rfl rfl), fun P₁ e₁ P₂ y hP hy hb => ?_⟩
    cases P₁ with
    | nil =>
        obtain rfl := Read.det hy (.base rfl rfl)
        exact Value.tuple_not_pinBlocks_m605B hb
    | cons e₂ P₁ => exact h (e₂ :: P₁) e₁ P₂ y hP (Value.read_adt_tuple_m605B.mpr hy) hb
  · rintro ⟨h0, h⟩ P₁ e₁ P₂ y hP hy hb
    cases P₁ with
    | nil =>
        obtain rfl := Read.det hy (.base rfl rfl)
        exact h0 hb
    | cons e₂ P₁ => exact h (e₂ :: P₁) e₁ P₂ y hP (Value.read_adt_tuple_m605B.mp hy) hb

/-- Two folds with the same hidden list block the same pinning. -/
theorem Value.pinBlocks_adt_fields_m605B {H : Lifetime → Prop} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (h : (Value.adt T n false hd τs vs' ηs ζ φ).PinBlocks H) :
    (Value.adt T n false hd τs vs ηs ζ φ).PinBlocks H := by
  simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using h

/-- An IFR position of the fields as a tuple is one of the fold (the tuple is no fold, so the IFR's
    fold lies strictly below). -/
theorem Value.ifrAlong_adt_of_tuple_m605B {α₀ : Lifetime} {T : String} {n : Nat} {c : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {P : PathElems} (h : (Value.tuple vs).IFRAlong_m471B α₀ P) :
    (Value.adt T n c hd τs vs ηs ζ φ).IFRAlong_m471B α₀ P := by
  obtain ⟨A, k, S, Tau, m, hd', τs', υs, ηs', ζ', φ', υ, hP, hA, hrA, hη, hυ, hS⟩ := h
  cases A with
  | nil => cases hrA.det (.base rfl rfl)
  | cons e A =>
      exact ⟨e :: A, k, S, Tau, m, hd', τs', υs, ηs', ζ', φ', υ, hP,
        Value.revealableAlong_adt_tuple_m605B.mpr hA, Value.read_adt_tuple_m605B.mpr hrA, hη, hυ, hS⟩

/-- **An IFR position of the rewritten fold is one of the old fold** (round m605B): at the fold itself,
    by the fields' VGE (visible there, or IFR below an in-place unfold); strictly below it, by the IFR
    position of the fields as a tuple (`Value.VGE_m123D.ifrAlong_back_m605B`). -/
theorem Value.ifrAlong_fold_back_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx} {A : BC.LftSet}
    {α₀ : Lifetime} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {U : PathElems}
    (hv : Value.VGE_m123D D Δ Γh A (.tuple vs) (.tuple vs'))
    (h : (Value.adt T n false hd τs vs' ηs ζ φ).IFRAlong_m471B α₀ U) :
    (Value.adt T n false hd τs vs ηs ζ φ).IFRAlong_m471B α₀ U := by
  obtain ⟨A₀, k, S, Tau, m, hd', τs', υs, ηs', ζ', φ', υ, hP, hA, hrA, hη, hυ, hS⟩ := h
  cases A₀ with
  | nil =>
      cases hrA.det (.base rfl rfl)
      rcases hv.childRel (.field k) with ⟨-, hn⟩ | ⟨A₁, x, x₁, hx, hx₁, hvx⟩
      · simp only [Value.childAt] at hn
        rw [hυ] at hn
        cases hn
      · simp only [Value.childAt] at hx hx₁
        rw [hυ] at hx₁
        cases hx₁
        rcases hvx.visibleAlong_back_m605B α₀ S hS with hS₀ | hI
        · exact ⟨[], k, S, T, n, hd, τs, vs, ηs, ζ, φ, x, hP, Value.revealableAlong_nil _,
            .base rfl rfl, hη, hx, hS₀⟩
        · rw [hP]
          refine Value.ifrAlong_join_m471B (Q := [.field k])
            (Value.revealableAlong_cons.mpr ⟨x, ?_, Value.revealableAlong_nil x⟩)
            (Read.cons_iff.mpr ⟨x, by simpa [Value.childAt] using hx, .base rfl rfl⟩) hI
          simpa [Value.revealableChildAt, Value.upToFoldedChildAt] using hx
  | cons e A₁ =>
      have hT : (Value.tuple vs').IFRAlong_m471B α₀ U :=
        ⟨e :: A₁, k, S, Tau, m, hd', τs', υs, ηs', ζ', φ', υ, hP,
          Value.revealableAlong_adt_tuple_m605B.mp hA, Value.read_adt_tuple_m605B.mp hrA, hη, hυ, hS⟩
      exact Value.ifrAlong_adt_of_tuple_m605B (hv.ifrAlong_back_m605B hT)

/-! ## The trigger cover across FF-NORM -/

namespace Env.PostWalkStepFF_m605B

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}

/-- **Every IFR subject after FF-NORM is one before** (round m605B), at the same position, the visible
    nodes above it carried with their BC views, its (R) carried forwards: inside the rewritten fold by
    the fields' interface (`Value.LeafRel_m531A.mb`) with its pin path, pinnability and IFR position
    going back across the fields' VGE; outside it, with its content's BC view kept. -/
theorem subjBack_m605B (hs : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    {π : Path} {x' : String} {root' : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hs' : Env.TrigSubj_m466B Γ Ω' π x' root' ℓ α₀ α τ_p_0 τ_p w')
    (hifr' : Ω'.InsideFoldedRevealable_m140D π α₀) :
    ∃ (x : String) (root w : Value), Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w ∧
      Ω.InsideFoldedRevealable_m140D π α₀ ∧ Env.VisCarry_m537 root root' π.projs ∧
      (HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p) := by
  obtain ⟨i, x₀, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, hi, hfs, hr, hw, -, hvge,
    hlr, -, -, -, -, -, rfl⟩ := hs
  have hbc : (Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC := by simp [Value.toBC]
  have hop : ∀ e, (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).visibleChildAt e = none :=
    Value.visibleChildAt_fold_m605B
  have hop' : ∀ e,
      (Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ).visibleChildAt e = none :=
    Value.visibleChildAt_fold_m605B
  have hK'mb : ∀ ℓ α₀ α τ_p_0 τ_p w,
      Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w :=
    fun _ _ _ _ _ _ he => by cases he
  obtain ⟨hcur, hget', hrr, hpa, hal, hα₀, hα₀p⟩ := hs'
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p
  rw [hhid α₀] at hα₀
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  have hget'' := hget'
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    have hifrV' := (Env.ifr_iff_m471B hget'').mp hifr'
    by_cases hext : ∃ U, π.projs = Q ++ U
    · /- the subject inside the rewritten fold -/
      obtain ⟨U, hU⟩ := hext
      have hπe : π = ⟨π.pos, Q ++ U⟩ := by
        obtain ⟨p, P⟩ := π
        simp only at hU
        rw [hU]
      rw [hU] at hrr hpa hal hifrV'
      rw [hπe]
      have hrb : Read out Q (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ) := hw.readback
      obtain ⟨m, hm, hmU⟩ := Read.split hrr
      obtain rfl := Read.det hm hrb
      obtain ⟨hrvQ', hifrK'⟩ := Value.ifrAlong_opaque_split_m471B hifrV' hrb hop' (by
        rintro rfl
        exact hK'mb _ _ _ _ _ _ (Read.det (.base rfl rfl) hmU))
      cases U with
      | nil => exact absurd (Read.det (.base rfl rfl) hmU) (hK'mb _ _ _ _ _ _)
      | cons e U =>
          obtain ⟨w, h1, htr⟩ := hlr.mb (e :: U) ℓ α₀ (some α) τ_p_0 τ_p w'
            (Value.read_adt_tuple_m605B.mp hmU)
          have h1' : Read (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (e :: U)
              (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := Value.read_adt_tuple_m605B.mpr h1
          have h2 : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).PinAlong (e :: U) :=
            Value.pinAlong_adt_tuple_m605B.mpr (hvge.pinAlong_back_m605B (e :: U)
              (Value.pinAlong_adt_tuple_m605B.mp (hpa.append_left hrb)))
          have h3 : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).PinnableAlong
              (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) (e :: U) := by
            obtain ⟨hb0, hT⟩ := Value.pinnableAlong_adt_iff_m605B.mp (hal.drop hrb)
            exact Value.pinnableAlong_adt_iff_m605B.mpr
              ⟨fun hb => hb0 (by simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using hb),
                hvge.pinnableAlong_back_m605B hT⟩
          have h4 := Value.ifrAlong_fold_back_m605B hvge hifrK'
          have hpaQ : root.PinAlong Q := Value.FoldedSpineAlong.pinAlong_m471B Q hfs
          have hpinQ := Write.pinnable_self_back_m471B hw hr hal.prefix_m471B
          have hrvQ : root.RevealableAlong Q :=
            (hw.revealableAlong_iff Q (fun e S he => by
              have := congrArg List.length he
              simp at this)).mp hrvQ'
          refine ⟨x₀, root, w, ⟨hcur', hget₀, Read.append hr h1', h2.append_read hpaQ hr,
              Value.PinnableAlong.append hpinQ hr h3, hα₀, hα₀p⟩,
            (Env.ifr_iff_m471B (π := ⟨π.pos, Q ++ e :: U⟩) hget₀).mpr
              (Value.ifrAlong_join_m471B hrvQ hr h4), ?_, (htr none τ_p).1⟩
          /- a visible prefix of a path through the fold is at or above it -/
          intro Q₀ R₀ n₀ hPQ hvis hrn
          have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := by
            intro e S hQS
            rw [hQS] at hvis
            obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hr _).mp hvis
            obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvK
            rw [hop e] at hc
            cases hc
          obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m471B hw hr hbc hQ₀ hrn
          exact ⟨n', (hw.visibleAlong_iff Q₀ hQ₀).mpr hvis, hrn', hnn⟩
    · /- the subject outside: unchanged, or crossed above the fold (same BC view) -/
      have hS : ∀ U, π.projs ≠ Q ++ U := fun U hU => hext ⟨U, hU⟩
      obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hr hS hrr
      obtain ⟨w, rfl, hwrel⟩ := Value.WrapRel.mutBorrow_back
        (nt := .adt T n false (some (αs, θ₀)) τs vs' ηs none φ)
        (v_a := .adt T n false (some (αs, θ₀)) τs vs ηs none φ)
        (hrel.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hK'mb rfl
      have hifrV := Write.revPos_nonext_m471B hw hr hS α₀ false hifrV'
      refine ⟨x₀, root, w, ⟨hcur', hget₀, hm₀, hw.pinAlong_back hpa hS,
          Write.pinnable_nonext_back_m471B hw hr hS hal, hα₀, hα₀p⟩,
        (Env.ifr_iff_m471B hget₀).mpr hifrV, ?_, HasType.toBC_eq_m471B (hwrel.toBC_eq hbc)⟩
      intro Q₀ R₀ n₀ hPQ hvis hrn
      have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := fun e S hQS =>
        hS (e :: S ++ R₀) (by rw [hPQ, hQS]; simp)
      have hQ₀' : ∀ U, Q₀ ≠ Q ++ U := fun U hU => hS (U ++ R₀) (by rw [hPQ, hU]; simp)
      obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m471B hw hr hbc hQ₀ hrn
      exact ⟨n', (hw.visibleAlong_nonext hQ₀').mpr hvis, hrn', hnn⟩
  · have hget₀ : Ω.bindings[π.pos]? = some (.named x', root') := by
      rwa [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact ⟨x', root', w', ⟨hcur', hget₀, hrr, hpa, hal, hα₀, hα₀p⟩,
      (Env.ifr_iff_m471B hget₀).mpr ((Env.ifr_iff_m471B hget'').mp hifr'),
      Env.VisCarry_m537.refl _ _, id⟩

/-- **FF-NORM keeps the trigger cover** (round m605B): a subject after the step is one before
    (`subjBack_m605B`); its (R) is carried forwards, its cover (the visible nodes above it) too. -/
theorem trigCov_m605B (hs : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (h : Env.TrigCov_m466B D Δ Γ Ω) : Env.TrigCov_m466B D Δ Γ Ω' := by
  intro π x' root' ℓ α₀ α τ_p_0 τ_p w' hs' hifr'
  obtain ⟨x, root, w, hs₀, hifr, hg, hR⟩ := hs.subjBack_m605B hhid hanc hs' hifr'
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨_, _, _, rfl⟩ := hs.update
    rfl
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω := Env.hctx_congr hhid hanc hu
  rcases h π x root ℓ α₀ α τ_p_0 τ_p w hs₀ hifr with hR₀ | ⟨hgv, hrv⟩
  · exact .inl (hR hR₀)
  · rw [hK]
    exact .inr ⟨hg.gvis hgv, hg.rvis hrv⟩

end Env.PostWalkStepFF_m605B

/-! ## The fold's own data across the rewrite -/

/-- The folds of the rewritten fold are the old fold's up to folds hiding nothing (the fields'
    interface, `Value.LeafRel_m531A.folds`; the fold itself keeps its hidden list and anchor). -/
theorem Value.folds_fold_of_tuple_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (h : Value.LeafRel_m531A D Δ Γh (.tuple vs) (.tuple vs')) :
    ∃ (L L' M : List (List Lifetime × Option Lifetime)),
      (Value.adt T n false hd τs vs ηs ζ φ).folds.Perm (L ++ M) ∧
      (Value.adt T n false hd τs vs' ηs ζ φ).folds.Perm (L' ++ M) ∧
      (∀ f ∈ L, f.1 = []) ∧ ∀ f ∈ L', f.1 = [] := by
  obtain ⟨L, L', M, h1, h2, h3, h4⟩ := h.folds
  refine ⟨L, L', (ηs, ζ) :: M, ?_, ?_, h3, h4⟩
  · simp only [Value.folds] at h1 ⊢
    exact (h1.cons _).trans List.perm_middle.symm
  · simp only [Value.folds] at h2 ⊢
    exact (h2.cons _).trans List.perm_middle.symm

namespace Env.PostWalkStepFF_m605B

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}

/-- **FF-NORM keeps the context with the hidden lifetimes** (any base context): the folds are kept up
    to folds hiding nothing (`EnvWrite.hctx_eq_nil_m531A`). -/
theorem hctx_eq (hs : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') (Γ' : BC.LftCtx) :
    Env.hctx Γ' Ω' = Env.hctx Γ' Ω := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, -, -, hrK, hwK, -, -, hlr, -,
    -, -, -, -, rfl⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact EnvWrite.hctx_eq_nil_m531A (π := ⟨i, Q⟩) (.base hl hwK rfl) (.base hl hrK)
    (Value.folds_fold_of_tuple_m605B hlr)

/-- **FF-NORM keeps the rest of the End-exit kit** (the sixth case of `Env.ExitKitRest.walkStable`;
    round m590A's `Env.ExitKit.ffNormWrite_m590A` at any hidden list): a pinned borrow of the new fold is
    one of the old fold's fields with the same content; the anchors of the fields are kept; a
    forget-flagged fold of the new fold is one of the old fold's, the new fold itself included (it has
    the old fold's flag and hidden list). -/
theorem kitRest (hs : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') (hk : Env.ExitKitRest D Δ Γ Ω) :
    Env.ExitKitRest D Δ Γ Ω' := by
  have hK := hs.hctx_eq Γ
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, -, -, hrK, hwK, -, -, hh, -,
    -, -, -, -, rfl⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ)
      (Ω.update i out) := .base hl hwK rfl
  have hpc := hk.pmbAnchorsHidden.envRead hr
  refine ⟨hk.pmbAnchorsHidden.envWrite hw hr (by rw [hK]) ?_ (fun _ hd => ?_),
    Env.PhiFoldExists.envWrite_reads hk.phiFoldExists hw ?_⟩
  · intro R ℓ α₀ β τ_p_0 τ_p τ_c u hq hα
    cases R with
    | nil => cases hq.det (.base rfl rfl)
    | cons e R =>
        obtain ⟨τ_c₀, hy₀⟩ := hh.pmb (e :: R) ℓ α₀ β τ_p_0 τ_p τ_c u
          (Value.read_adt_tuple_m605B.mp hq)
        exact hpc (e :: R) ℓ α₀ β τ_p_0 τ_p τ_c₀ u (Value.read_adt_tuple_m605B.mpr hy₀) hα
  · have ha := (hh.anchors (Env.hctx Γ Ω)).1
    simp only [Value.AnchorsDead] at hd ha ⊢
    exact ⟨hd.1, ha hd.2⟩
  · intro R T' m cons hdr τs' vs'' ηs' ζ hq
    cases R with
    | nil =>
        cases hq.det (.base rfl rfl)
        exact hk.phiFoldExists hr
    | cons e R =>
        have hy₀ := hh.phi (e :: R) T' m cons hdr τs' vs'' ηs' ζ (Value.read_adt_tuple_m605B.mp hq)
        exact hk.phiFoldExists (π := ⟨i, Q ++ e :: R⟩)
          (.base hl (hrK.append (Value.read_adt_tuple_m605B.mpr hy₀)))

/-- **The reserved borrows of the new fold are the old fold's** (their initial lifetimes kept: the
    fields' interface, `Value.LeafRel_m531A.rb`), so the node form `Value.RbEqOn` goes across. -/
theorem rbEqOn_m605B {H : List Lifetime} {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs vs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {Γh : BC.LftCtx} (hh : Value.LeafRel_m531A D Δ Γh (.tuple vs) (.tuple vs'))
    (h : (Value.adt T n false hd τs vs ηs ζ φ).RbEqOn H) :
    (Value.adt T n false hd τs vs' ηs ζ φ).RbEqOn H := by
  intro R res ℓ α₀ α τ_p τs₁ β₀ β τ_f_0 τ_f hq hα
  cases R with
  | nil => cases hq.det (.base rfl rfl)
  | cons e R =>
      obtain ⟨τs₀, hy₀⟩ := hh.rb (e :: R) res ℓ α₀ α τ_p τs₁ β₀ β τ_f_0 τ_f
        (Value.read_adt_tuple_m605B.mp hq)
      exact h (e :: R) res ℓ α₀ α τ_p τs₀ β₀ β τ_f_0 τ_f (Value.read_adt_tuple_m605B.mpr hy₀) hα

end Env.PostWalkStepFF_m605B

/-! ## Existence -/

/-- **FF-NORM exists at every headed, unanchored fold read along a folded spine of a current-frame named
    binding whose fields are not typed at `∅`** (round m605B; `Value.ffNormH_m603B` at the fold's index,
    well-formedness by `Value.WellFormed.read_at_spine`, the fields' hidden lifetimes live in `Env.hctx`;
    validity by `Value.VGE_m123D.valid`). -/
theorem Env.postWalkStepFF_exists_m605B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hnl : ¬ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedFieldsLocal D Δ
      (Env.hctx Γ Ω)) :
    ∃ Ω', Env.PostWalkStepFF_m605B D Δ Γ Ω Ω' := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hHL : ∀ k (hk : k < vs.length), vs[k].HiddenLive (Env.hctx Γ Ω) := fun k hk η hη => by
    have hEk : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
      .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
    exact (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEk.hidden_subset η hη))
  obtain ⟨vs', htup, hsub, -, hloc, hwf', hlr, hrider⟩ := Value.ffNormH_m603B hD hwfK hHL
  obtain ⟨out, hwK⟩ := read_write_exists hrK (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ)
  have half : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes
      (Env.hctx Γ Ω) → (Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ).AllValidLifetimes
      (Env.hctx Γ Ω) := fun h0 => by
    simp only [Value.AllValidLifetimes] at h0 ⊢
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1,
      htup.valid (Γ' := Env.hctx Γ Ω) (show (Value.tuple vs).AllValidLifetimes (Env.hctx Γ Ω) from
        h0.2.2.2.2)⟩
  exact ⟨_, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, hcur, hQ, hrK, hwK, hnl,
    htup, hlr, hsub, hloc, hwf', half, hrider, rfl⟩

end BorrowCheck.LLBCA

end
