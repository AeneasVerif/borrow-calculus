module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkMeasureArl
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkCover437
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineCross
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinDescend456
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkFF605

/-!
# The walk's cover across every post-phase walk step and every step of the live cascade
(rounds m463B / m605B / m620A; round m628A: the widened G_vis-only cover)

`reports/bc3-wB-m463.md`; round m628A (P5c-H, R-b of `reports/bc3-wI-m626.md`): the cover
`Env.WalkCov_m437A` is G_vis only, for the widened subject class (no `Value.ArlFml_m456A`), and its
carries are m626I's kernel-checked ones (`Tests/M626IGCovScratch.lean`, ported, names of the tree):

* W, DRG, ARL-LIFT, RAISE-DR, FF-NORM rewrite ONE opaque anchor `K` into `K'` with the same BC
  view (`Env.WalkCov_m437A.anchor_m463B`) with the WEAK subject correspondence
  (`Value.SubjBack_m463B`: same `α₀`, same view, any content, any path inside `K` — no class, a
  crossed subject keeps its header); AWc writes at an invisible position
  (`Env.WalkCov_m437A.awc_m463B`); RC-W's realized content has no subject
  (`Env.WalkCov_m437A.rcw_m620A`); `Env.WalkCov_m437A.postWalkStep_m463B` (seven kinds).
* the fifteen kinds of the live cascade (`Env.ExitCascadeStep.cov_m437A`): every kind but ActMAT
  is a one-node rewrite (`Env.WalkCov_m437A.foldRewrite` / `actRewrite`, no `hF`); ActMAT
  (kind 11) is the anchor carry at the visible activated reserved loan with the path-shift
  correspondence `Value.subjBack_mat_m628A`.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Generic facts -/

/-- A folded spine is a pin path. -/
theorem Value.FoldedSpineAlong.pinAlong_m463B : ∀ (P : PathElems) {v : Value},
    v.FoldedSpineAlong P → v.PinAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      cases v with
      | box w =>
          cases e with
          | deref => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcP⟩ := h
              exact ⟨c, hc, Value.FoldedSpineAlong.pinAlong_m463B P hcP⟩
          | _ => exact h.elim
      | adt T n cons hd τs vs ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcP⟩ := h
              exact ⟨c, hc, Value.FoldedSpineAlong.pinAlong_m463B P hcP⟩
          | _ => exact h.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcP⟩ := h
              exact ⟨c, hc, Value.FoldedSpineAlong.pinAlong_m463B P hcP⟩
          | _ => exact h.elim
      | fakeMutLoan _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | shrLoan _ _ _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | resLoan res _ _ _ _ w =>
          cases res with
          | true =>
              cases e with
              | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
              | _ => exact h.elim
          | false => simp [Value.FoldedSpineAlong] at h
      | activatedResLoan _ _ _ _ _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | activatedResBorrow _ _ _ _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | ifThenElse _ _ w _ _ =>
          cases e with
          | ifThenElse => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
        | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow
        | cyclicResLoan | bot | fnPtr => simp [Value.FoldedSpineAlong] at h

/-- A pinnable prefix of the target of a write at `P` is a pinnable prefix of the source (the
    nodes strictly above `P` keep their heads, `Write.head_cons`). -/
theorem Write.pinnable_self_back_m463B {c c' old nt : Value} {P : PathElems} {H : Lifetime → Prop}
    (hw : Write c P nt c') (hr : Read c P old) (h : c'.PinnableAlong H P) :
    c.PinnableAlong H P := by
  intro P₁ e P₂ y hP hy hb
  have hQ₁ : ∀ U, P₁ ≠ P ++ U := fun U hU => by
    have := congrArg List.length hP
    rw [hU] at this
    simp at this
  obtain ⟨y', hy', hrel⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
  refine h P₁ e P₂ y' hP hy' ?_
  rcases hrel with rfl | ⟨T, hPT, hwT, -⟩
  · exact hb
  · cases T with
    | nil => exact (hQ₁ [] (by simp [hPT])).elim
    | cons e₁ T => exact ((Write.head_cons hwT).1 _).mpr hb

/-- A pinnable path of the target of a write not extending the write position is one of the
    source. -/
theorem Write.pinnable_nonext_back_m463B {c c' old nt : Value} {P U : PathElems}
    {H : Lifetime → Prop} (hw : Write c P nt c') (hr : Read c P old) (hU : ∀ T, U ≠ P ++ T)
    (h : c'.PinnableAlong H U) : c.PinnableAlong H U := by
  intro P₁ e P₂ y hP₁ hy hb
  have hQ₁ : ∀ T, P₁ ≠ P ++ T := fun T hT => hU (T ++ e :: P₂) (by rw [hP₁, hT]; simp)
  obtain ⟨y', hy', hrel⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
  refine h P₁ e P₂ y' hP₁ hy' ?_
  rcases hrel with rfl | ⟨T, hPT, hwT, -⟩
  · exact hb
  · cases T with
    | nil => exact (hQ₁ [] (by simp [hPT])).elim
    | cons e₁ T => exact ((Write.head_cons hwT).1 _).mpr hb

/-- The prefix of a pinnable path is pinnable. -/
theorem Value.PinnableAlong.prefix_m463B {H : Lifetime → Prop} {v : Value} {P U : PathElems}
    (h : v.PinnableAlong H (P ++ U)) : v.PinnableAlong H P :=
  fun P₁ e P₂ y hP hy => h P₁ e (P₂ ++ U) y (by rw [hP]; simp) hy

/-- A folded ADT value has no visible child. -/
theorem Value.visibleChildAt_fold_m463B {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (e : PathElem) : (Value.adt T n false hd τs vs ηs ζ φ).visibleChildAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl

/-- An activated reserved borrow has no visible child. -/
theorem Value.visibleChildAt_arb_m463B {a β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value}
    (e : PathElem) : (Value.activatedResBorrow a τ_p β τ_f c).visibleChildAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl

/-- **The anchor and result of a RAISE-DR chain are opaque, and the result is no activated
    reserved loan** (a fold, or an activated reserved borrow). -/
theorem Value.RaiseDR_m385I.shape_m463B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' : Value} {P : PathElems} {C : Value}
    (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    (∀ e, K.visibleChildAt e = none) ∧ (∀ e, K'.visibleChildAt e = none) ∧
      ∀ a τ_p τ_c β τ_f y, K' ≠ .activatedResLoan a τ_p τ_c β τ_f y := by
  cases h with
  | leafDR | step =>
      exact ⟨Value.visibleChildAt_fold_m463B, Value.visibleChildAt_fold_m463B,
        fun _ _ _ _ _ _ he => by cases he⟩
  | arbLeaf | arbStep | arbLeafA =>
      exact ⟨Value.visibleChildAt_arb_m463B, Value.visibleChildAt_arb_m463B,
        fun _ _ _ _ _ _ he => by cases he⟩

/-- A node at a position not strictly extending the written position keeps its BC view when the
    written node keeps its own. -/
theorem Write.read_fwd_bc_m463B {root out K K' n : Value} {Q Q₀ : PathElems}
    (hw : Write root Q K' out) (hr : Read root Q K) (hbc : K'.toBC = K.toBC)
    (hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S) (hn : Read root Q₀ n) :
    ∃ n', Read out Q₀ n' ∧ n'.toBC = n.toBC := by
  by_cases hq : Q₀ = Q
  · subst hq
    obtain rfl := Read.det hn hr
    exact ⟨K', hw.readback, hbc⟩
  · have hS : ∀ T, Q₀ ≠ Q ++ T := fun T hT => by
      cases T with
      | nil => exact hq (by simpa using hT)
      | cons e S => exact hQ₀ e S hT
    obtain ⟨n', hn', hrel⟩ := Write.read_fwd_nonext hw hr hS hn
    rcases hrel with rfl | ⟨T, -, hwT, hrT⟩
    · exact ⟨n', hn', rfl⟩
    · exact ⟨n', hn', Write.toBC_congr hwT hrT hbc⟩

variable {D : BC.DeclCtx}

/-! ## The walk's carry: an opaque-anchor rewrite with the WEAK subject correspondence -/

/-- **The weak subject correspondence** (`Value.SubjBack_m463B` without the class and with the
    content free): every view-carrying mutable borrow at a pin path of `nt`, pinnable for `H`, has
    one with the same initial lifetime and view at a pin path of `old`, pinnable for `H`. -/
def Value.SubjBack_m463B (old nt : Value) : Prop :=
  ∀ (T : PathElems) (H : Lifetime → Prop) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Read nt T (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → nt.PinAlong T →
    nt.PinnableAlong H T →
    ∃ (T₀ : PathElems) (ℓ₀ : LoanId) (σ₀ σ : BC.Ty) (w₀ : Value),
      Read old T₀ (.mutBorrow ℓ₀ α₀ (some α) σ₀ σ w₀) ∧ old.PinAlong T₀ ∧ old.PinnableAlong H T₀

/-- **The widened cover across the rewrite of one opaque anchor keeping its BC view**
    (`Env.WalkCov_m437A.anchor_m463B` without the class: a subject inside `K'` has a corresponded
    subject inside `K`, whose visible dead-good node lies at or above `K`; a subject outside is the
    source's, its content possibly crossed). -/
theorem Env.WalkCov_m437A.anchor_m463B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out K K' : Value}
    {Q : PathElems} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root)) (hpQ : root.PinAlong Q)
    (hr : Read root Q K) (hw : Write root Q K' out) (hbc : K'.toBC = K.toBC)
    (hop : ∀ e, K.visibleChildAt e = none) (hop' : ∀ e, K'.visibleChildAt e = none)
    (hsb : Value.SubjBack_m463B K K')
    (hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  have hK'mb : ∀ ℓ α₀ α τ_p_0 τ_p w, K' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w he
    have h0 := hop' .deref
    rw [he] at h0
    cases h0
  have hKmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w he
    have h0 := hop .deref
    rw [he] at h0
    cases h0
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv⟩ := hs
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p hαp
  rw [hhid α₀] at hα₀
  rw [hhid α] at hα
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    by_cases hext : ∃ U, π.projs = Q ++ U
    · /- the subject inside the rewritten anchor: a corresponded subject inside `K` -/
      obtain ⟨U, hU⟩ := hext
      rw [hU] at hrr hpa hal
      have hrb : Read out Q K' := hw.readback
      obtain ⟨m, hm, hmU⟩ := Read.split hrr
      obtain rfl := Read.det hm hrb
      obtain ⟨U₀, ℓ₀, σ₀, σ, w₀, h1, h2, h3⟩ := hsb U _ ℓ α₀ α τ_p_0 τ_p w' hmU
        (hpa.append_left hrb) (hal.drop hrb)
      have hpinQ := Write.pinnable_self_back_m463B hw hr hal.prefix_m463B
      have hU₀ne : U₀ ≠ [] := by
        rintro rfl
        exact hKmb _ _ _ _ _ _ (Read.det (.base rfl rfl) h1)
      have hnv₀ : ¬ root.VisibleAlong (Q ++ U₀) := fun hv => by
        obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hr U₀).mp hv
        cases U₀ with
        | nil => exact hU₀ne rfl
        | cons e U₁ =>
            obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvK
            rw [hop e] at hc
            cases hc
      obtain ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩ := h ⟨π.pos, Q ++ U₀⟩ x₀ root ℓ₀ α₀ α σ₀ σ w₀
        ⟨hcur', hnE, hget₀, Read.append hr h1, h2.append_read hpQ hr,
          Value.PinnableAlong.append hpinQ hr h3, hα₀, hα₀p, hα, hαp, hnv₀⟩
      have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := fun e S hQS => by
        rw [hQS] at hvis
        obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hr _).mp hvis
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvK
        rw [hop e] at hc
        cases hc
      obtain ⟨X, hQX⟩ : ∃ X, Q = Q₀ ++ X := by
        rcases List.append_eq_append_iff.mp hPQ with ⟨a', hQa, -⟩ | ⟨c', hQc, -⟩
        · cases a' with
          | nil => exact ⟨[], by simpa using hQa.symm⟩
          | cons e S => exact (hQ₀ e S hQa).elim
        · exact ⟨c', hQc⟩
      obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m463B hw hr hbc hQ₀ hrn
      exact ⟨Q₀, X ++ U, n', by rw [hU, hQX, List.append_assoc],
        (hw.visibleAlong_iff Q₀ hQ₀).mpr hvis, hrn', hnn ▸ hdg⟩
    · /- the subject outside: unchanged, or crossed above the anchor -/
      have hS : ∀ U, π.projs ≠ Q ++ U := fun U hU => hext ⟨U, hU⟩
      obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hr hS hrr
      obtain ⟨w, rfl, -⟩ := Value.WrapRel.mutBorrow_back (nt := K') (v_a := K)
        (hrel.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hK'mb rfl
      have hnv₀ : ¬ root.VisibleAlong π.projs := fun hv => hnv ((hw.visibleAlong_nonext hS).mpr hv)
      obtain ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩ := h π x₀ root ℓ α₀ α τ_p_0 τ_p w
        ⟨hcur', hnE, hget₀, hm₀, hw.pinAlong_back hpa hS,
          Write.pinnable_nonext_back_m463B hw hr hS hal, hα₀, hα₀p, hα, hαp, hnv₀⟩
      have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := fun e S hQS =>
        hS (e :: S ++ R₀) (by rw [hPQ, hQS]; simp)
      have hQ₀' : ∀ U, Q₀ ≠ Q ++ U := fun U hU => hS (U ++ R₀) (by rw [hPQ, hU]; simp)
      obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m463B hw hr hbc hQ₀ hrn
      exact ⟨Q₀, R₀, n', hPQ, (hw.visibleAlong_nonext hQ₀').mpr hvis, hrn', hnn ▸ hdg⟩
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv⟩

/-! ### The weak correspondences of the walk kinds (class-free twins of m463B's) -/

theorem Value.subjBack_block_m463B {old nt : Value} (hb : ∀ H, nt.PinBlocks H)
    (hm : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) : Value.SubjBack_m463B old nt := by
  intro T H ℓ α₀ α τ_p_0 τ_p w hrd _ hpin
  cases T with
  | nil => exact absurd (Read.det hrd (.base rfl rfl)).symm (hm _ _ _ _ _ _)
  | cons e T => exact (hpin [] e T nt rfl (.base rfl rfl) (hb H)).elim

/-- A write at a pin path carries the correspondence of the written node (a subject crossed by the
    write keeps its header; no class reasoning). -/
theorem Value.subjBack_write_m463B {c c' old nt : Value} {P : PathElems}
    (hw : Write c P nt c') (hr : Read c P old) (hpP : c.PinAlong P)
    (hnt : Value.SubjBack_m463B old nt) : Value.SubjBack_m463B c c' := by
  intro U H ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin
  by_cases hext : ∃ T, U = P ++ T
  · obtain ⟨T, rfl⟩ := hext
    have hrb : Read c' P nt := hw.readback
    obtain ⟨m, hm, hmT⟩ := Read.split hrd
    obtain rfl := Read.det hm hrb
    obtain ⟨T₀, ℓ₀, σ₀, σ, w₀, h1, h2, h3⟩ :=
      hnt T H ℓ α₀ α τ_p_0 τ_p w hmT (hpa.append_left hrb) (hpin.drop hrb)
    exact ⟨P ++ T₀, ℓ₀, σ₀, σ, w₀, Read.append hr h1, h2.append_read hpP hr,
      Value.PinnableAlong.append (Write.pinnable_self_back_m463B hw hr hpin.prefix_m463B) hr h3⟩
  · have hU : ∀ T, U ≠ P ++ T := fun T hT => hext ⟨T, hT⟩
    obtain ⟨m, hm, hrel⟩ := Write.read_back_nonext hw hr hU hrd
    have hpa₀ := hw.pinAlong_back hpa hU
    have hpin₀ := Write.pinnable_nonext_back_m463B hw hr hU hpin
    rcases hrel with rfl | ⟨T, hPT, hwT, -⟩
    · exact ⟨U, ℓ, τ_p_0, τ_p, w, hm, hpa₀, hpin₀⟩
    · cases T with
      | nil => exact (hU [] (by simp [hPT])).elim
      | cons e T' =>
          obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwT
          exact ⟨U, ℓ, τ_p_0, τ_p, w₀, hm, hpa₀, hpin₀⟩


theorem Value.LoanSpineAlong.pin_m628A {act : Bool} {v : Value} {P : PathElems} (h : v.LoanSpineAlong act P) :
    v.PinAlong P :=
  Value.FoldedSpineAlong.pinAlong_m463B P (Value.LoanSpineAlong.foldedSpine P h)

/-- An ARL wrap (the `arl` leaf of W / ARL-LIFT): its subjects are the wrapped node's. -/
theorem Value.subjBack_arl_m463B {N : Value} {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty} :
    Value.SubjBack_m463B N (.activatedResLoan α' τ_p' τ_c' β' X N) := by
  intro T H ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin
  cases T with
  | nil => cases Read.det hrd (.base rfl rfl)
  | cons e T =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrd
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨d, hd, hpd⟩ := Value.pinAlong_cons.mp hpa
          simp only [Value.pinChildAt, Option.some.injEq] at hd
          subst hd
          exact ⟨T, ℓ, τ_p_0, τ_p, w, hcr, hpd, hpin.cons_inv rfl⟩
      | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.childAt] at hc

theorem Value.subjBack_wrap1_m463B {old nt d : Value} {e : PathElem}
    (hpc : ∀ e' c, nt.pinChildAt e' = some c → e' = e ∧ c = d)
    (hch : ∀ e' c, nt.childAt e' = some c → e' = e ∧ c = d)
    (hm : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hd : Value.SubjBack_m463B old d) : Value.SubjBack_m463B old nt := by
  intro T H ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin
  cases T with
  | nil => exact absurd (Read.det hrd (.base rfl rfl)).symm (hm _ _ _ _ _ _)
  | cons e' T =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrd
      obtain ⟨rfl, rfl⟩ := hch e' c hc
      obtain ⟨d', hd', hpd⟩ := Value.pinAlong_cons.mp hpa
      obtain ⟨-, rfl⟩ := hpc e' d' hd'
      exact hd T H ℓ α₀ α τ_p_0 τ_p w hcr hpd (hpin.cons_inv hc)

theorem Value.subjBack_shrWrap_m463B {old nt : Value} (h : Value.SubjBack_m463B old nt) :
    ∀ L : List (LoanId × Option Lifetime), Value.SubjBack_m463B old (Value.shrWrap_m117C L nt)
  | [] => h
  | (ℓ, γ) :: L =>
      Value.subjBack_wrap1_m463B (e := .loan)
        (fun e' c hc => by
          cases e' with
          | loan =>
              simp only [Value.shrWrap_m117C, Value.pinChildAt, Option.some.injEq] at hc
              exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | ifThenElse | field _ =>
              simp [Value.shrWrap_m117C, Value.pinChildAt] at hc)
        (fun e' c hc => by
          cases e' with
          | loan =>
              simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hc
              exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | ifThenElse | field _ =>
              simp [Value.shrWrap_m117C, Value.childAt] at hc)
        (fun _ _ _ _ _ _ he => by simp [Value.shrWrap_m117C] at he)
        (Value.subjBack_shrWrap_m463B h L)

theorem Value.subjBack_adtField_m463B {T : String} {n : Nat} {cons : Bool} {hd : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {f' : Value} (hf : Value.SubjBack_m463B vs[k] f') :
    Value.SubjBack_m463B (.adt T n cons hd τs vs ηs ζ φ) (.adt T n cons hd τs' (vs.set k f') ηs ζ φ) := by
  intro U H ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin
  cases U with
  | nil => cases Read.det hrd (.base rfl rfl)
  | cons e U =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrd
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          obtain ⟨d', hd', hpd⟩ := Value.pinAlong_cons.mp hpa
          simp only [Value.pinChildAt] at hd'
          rw [hc] at hd'
          cases hd'
          have hnb : ¬ (Value.adt T n cons hd τs vs ηs ζ φ).PinBlocks H := by
            have h0 := hpin [] (.field j) U _ rfl (.base rfl rfl)
            simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using h0
          have hpinc : c.PinnableAlong H U := hpin.cons_inv (by simpa [Value.childAt] using hc)
          have hpre : ∀ (y : Value), Read (Value.adt T n cons hd τs vs ηs ζ φ) [.field j] y →
              (Value.adt T n cons hd τs vs ηs ζ φ).PinnableAlong H [.field j] :=
            fun _ _ P₁ e P₂ y hP hy => by
              cases P₁ with
              | nil =>
                  cases Read.det hy (.base rfl rfl)
                  exact hnb
              | cons q P₁ => simp at hP
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk, Option.some.injEq] at hc
            subst hc
            obtain ⟨T₀, ℓ₀, σ₀, σ, w₀, h1, h2, h3⟩ := hf U H ℓ α₀ α τ_p_0 τ_p w hcr hpd hpinc
            have hrk : Read (.adt T n cons hd τs vs ηs ζ φ) [.field j] vs[j] :=
              Read.cons_iff.mpr ⟨vs[j], by simp [Value.childAt, hk], .base rfl rfl⟩
            exact ⟨.field j :: T₀, ℓ₀, σ₀, σ, w₀,
              Read.cons_iff.mpr ⟨vs[j], by simp [Value.childAt, hk], h1⟩,
              ⟨vs[j], by simp [Value.pinChildAt, hk], h2⟩,
              Value.PinnableAlong.append (Q := [.field j]) (hpre _ hrk) hrk h3⟩
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hc
            have hrk : Read (.adt T n cons hd τs vs ηs ζ φ) [.field j] c :=
              Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, .base rfl rfl⟩
            exact ⟨.field j :: U, ℓ, τ_p_0, τ_p, w,
              Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hcr⟩,
              ⟨c, by simpa [Value.pinChildAt] using hc, hpd⟩,
              Value.PinnableAlong.append (Q := [.field j]) (hpre _ hrk) hrk hpinc⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

theorem Value.subjBack_arb_m463B {a β : Option Lifetime} {τ_p τ_p' τ_f τ_f' : BC.Ty}
    {c c' : Value} (hf : Value.SubjBack_m463B c c') :
    Value.SubjBack_m463B (.activatedResBorrow a τ_p β τ_f c) (.activatedResBorrow a τ_p' β τ_f' c') := by
  intro U H ℓ α₀ α τ_p_0 τ_p₀ w hrd hpa hpin
  cases U with
  | nil => cases Read.det hrd (.base rfl rfl)
  | cons e U =>
      obtain ⟨d, hd, hcr⟩ := Read.cons_iff.mp hrd
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          obtain ⟨d', hd', hpd⟩ := Value.pinAlong_cons.mp hpa
          simp only [Value.pinChildAt, Option.some.injEq] at hd'
          subst hd'
          obtain ⟨T₀, ℓ₀, σ₀, σ, w₀, h1, h2, h3⟩ :=
            hf U H ℓ α₀ α τ_p_0 τ_p₀ w hcr hpd (hpin.cons_inv rfl)
          have hrk : Read (.activatedResBorrow a τ_p β τ_f c) [.loan] c := Read.arbLoan_m428B
          refine ⟨.loan :: T₀, ℓ₀, σ₀, σ, w₀, Read.cons_iff.mpr ⟨c, rfl, h1⟩, ⟨c, rfl, h2⟩, ?_⟩
          exact Value.PinnableAlong.append (Q := [.loan])
            (fun P₁ e P₂ y hP hy => by
              cases P₁ with
              | nil =>
                  cases Read.det hy (.base rfl rfl)
                  simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
              | cons q P₁ => simp at hP) hrk h3
      | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.childAt] at hd

/-- W chains (class-free). -/
theorem Value.RaiseWrap.subjBack_m463B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' c : Value} {P : PathElems} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : Value.SubjBack_m463B K K' := by
  induction h with
  | leafBot hk _ _ _ _ hP hrc hwP =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwP hrc (Value.LoanSpineAlong.pin_m628A hP)
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)))
  | leafVml hk _ _ _ _ hP hrc hwP =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwP hrc (Value.LoanSpineAlong.pin_m628A hP)
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)))
  | leafRes hk _ _ _ _ hP hrc hwP =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwP hrc (Value.LoanSpineAlong.pin_m628A hP)
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)))
  | leafArl hk _ _ _ _ hP hrc hwP =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwP hrc (Value.LoanSpineAlong.pin_m628A hP) Value.subjBack_arl_m463B)
  | step hk _ _ _ _ hR hrK _ hwR _ _ _ ih =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwR hrK (Value.LoanSpineAlong.pin_m628A hR) ih)

/-- RAISE-DR chains (class-free). -/
theorem Value.RaiseDR_m385I.subjBack_m463B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' : Value} {P : PathElems} {C : Value}
    (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) : Value.SubjBack_m463B K K' := by
  induction h with
  | leafDR hk _ _ _ _ hP hrC hwP =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwP hrC (Value.LoanSpineAlong.pin_m628A hP)
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)))
  | step hk _ _ _ _ hR hrK _ hwR _ ih =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwR hrK (Value.LoanSpineAlong.pin_m628A hR) ih)
  | arbLeaf _ _ _ hP hrC hwP =>
      exact Value.subjBack_arb_m463B (Value.subjBack_write_m463B hwP hrC (Value.LoanSpineAlong.pin_m628A hP)
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)))
  | arbStep _ _ _ hR hrK _ hwR _ ih =>
      exact Value.subjBack_arb_m463B (Value.subjBack_write_m463B hwR hrK (Value.LoanSpineAlong.pin_m628A hR) ih)
  | arbLeafA _ _ _ _ hP hrC hleaf hwP =>
      exact Value.subjBack_arb_m463B (Value.subjBack_write_m463B hwP hrC (Value.LoanSpineAlong.pin_m628A hP)
        (Value.subjBack_block_m463B hleaf.pinBlocks hleaf.ne_mb))

/-- FF-NORM (class-free: the fields' VGE keeps every mutable borrow's header). -/
theorem Value.subjBack_fold_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx} {A : BC.LftSet} {T : String}
    {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hv : Value.VGE_m123D D Δ Γh A (.tuple vs) (.tuple vs')) :
    Value.SubjBack_m463B (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) := by
  intro P H ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin
  cases P with
  | nil => cases hrd.det (.base rfl rfl)
  | cons e₁ P₁ =>
      obtain ⟨A', y, hry, hvy⟩ := Value.VGE_m123D.read_back (e₁ :: P₁) hv
        (Value.read_adt_tuple_m605B.mp hrd)
      obtain ⟨A'', w₀, rfl, -⟩ := Value.VGE_m123D.inv_mutBorrow hvy
      refine ⟨e₁ :: P₁, ℓ, τ_p_0, τ_p, w₀, Value.read_adt_tuple_m605B.mpr hry,
        Value.pinAlong_adt_tuple_m605B.mpr (hv.pinAlong_back_m605B (e₁ :: P₁)
          (Value.pinAlong_adt_tuple_m605B.mp hpa)), ?_⟩
      obtain ⟨hb0, hT⟩ := Value.pinnableAlong_adt_iff_m605B.mp hpin
      exact Value.pinnableAlong_adt_iff_m605B.mpr
        ⟨fun hb => hb0 (Value.pinBlocks_adt_fields_m605B (vs := vs') hb),
          hv.pinnableAlong_back_m605B hT⟩

/-- **The widened cover across an AWc step** (`awc_m463B` without the class: a crossed subject keeps
    its header; the write position is invisible, so every visible node keeps its BC view). -/
theorem Env.WalkCov_m437A.awc_m463B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hs : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨-, πw, n, d, hrn, hwd, hdw, -, hnvw, -, -, -⟩ := hs
  obtain ⟨root₀, out, hl, hwr, rfl⟩ : ∃ root₀ out, Ω.lookup πw.pos = some root₀ ∧
      Write root₀ πw.projs d out ∧ Ω' = Ω.update πw.pos out := by
    cases hwd with
    | base hl hwr he => exact ⟨_, _, hl, hwr, he⟩
  have hrn₀ : Read root₀ πw.projs n := (EnvRead.root_iff_m380A hl).mp hrn
  obtain ⟨b, hgetb⟩ : ∃ b, Ω.bindings[πw.pos]? = some (b, root₀) := by
    simp only [Env.lookup] at hl
    obtain ⟨⟨b, r⟩, hbr, hr⟩ := Option.map_eq_some_iff.mp hl
    simp only at hr
    subst hr
    exact ⟨b, hbr⟩
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hsubj
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv⟩ := hsubj
  have hP : Env.prot Γ (Ω.update πw.pos out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update πw.pos out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update πw.pos out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p hαp
  rw [hhid α₀] at hα₀
  rw [hhid α] at hα
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  rw [Env.bindings_update Ω πw.pos out hgetb] at hget'
  by_cases hπi : π.pos = πw.pos
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hgetb).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x, root₀) := hπi ▸ hgetb
    have hinv : ∀ (Q₀ : PathElems) (n₀ : Value), root₀.VisibleAlong Q₀ → Read root₀ Q₀ n₀ →
        ∃ n', Read out Q₀ n' ∧ n'.toBC = n₀.toBC ∧ out.VisibleAlong Q₀ := by
      intro Q₀ n₀ hvis hrn₀'
      have hQ₀ : ∀ U, Q₀ ≠ πw.projs ++ U := fun U hU => by
        rw [hU] at hvis
        obtain ⟨hv₁, -⟩ := (Read.visibleAlong_append hrn₀ U).mp hvis
        exact hnvw ⟨x, root₀, hπi ▸ hget₀, hv₁⟩
      obtain ⟨n', hn', hrel⟩ := Write.read_fwd_nonext hwr hrn₀ hQ₀ hrn₀'
      refine ⟨n', hn', ?_, (hwr.visibleAlong_nonext hQ₀).mpr hvis⟩
      rcases hrel with rfl | ⟨T, hWT, hwT, -⟩
      · rfl
      · by_cases hvs : n₀.VisibleAlong T
        · exact absurd ⟨x, root₀, hπi ▸ hget₀,
            by rw [hWT]; exact (Read.visibleAlong_append hrn₀' T).mpr ⟨hvis, hvs⟩⟩ hnvw
        · exact Write.toBC_invisible_m437A hwT hvs
    have hSn : ∀ U, π.projs ≠ πw.projs ++ U := Value.ActLeaf_m452I.nonext_m507A hdw hwr hrr hal
    have hpa₀ : root₀.PinAlong π.projs := hwr.pinAlong_back hpa hSn
    have hal₀ := Write.pinnable_nonext_back_m463B hwr hrn₀ hSn hal
    have hnv₀ : ¬ root₀.VisibleAlong π.projs := fun hv => hnv ((hwr.visibleAlong_nonext hSn).mpr hv)
    have hgv : Env.CovAt_m437A D Δ (Env.hctx Γ Ω) root₀ π.projs →
        Env.CovAt_m437A D Δ (Env.hctx Γ Ω) out π.projs := by
      rintro ⟨Q₀, R₀, n₀, hPQ, hvis, hrn', hdg⟩
      obtain ⟨n', hn', hnn, hvis'⟩ := hinv Q₀ n₀ hvis hrn'
      exact ⟨Q₀, R₀, n', hPQ, hvis', hn', hnn ▸ hdg⟩
    obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hwr hrn₀ hSn hrr
    rcases hrel with rfl | ⟨S, hS, hwo, -⟩
    · exact hgv (h π x root₀ ℓ α₀ α τ_p_0 τ_p w'
        ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀⟩)
    · cases S with
      | nil => exact (hSn [] (by simp [hS])).elim
      | cons e S' =>
          obtain ⟨w₀, hw₀, -, -⟩ := Write.cons_inv_mutBorrow hwo
          rw [hw₀] at hm₀
          exact hgv (h π x root₀ ℓ α₀ α τ_p_0 τ_p w₀
            ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀⟩)
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv⟩

/-! ## The exit cascade (kinds 1–15) under the widened cover -/

/-- ActMAT's weak correspondence: a subject below the materialized shared loan is the content's
    (m555C's "path-shift carry" for kind 11). -/
theorem Value.subjBack_mat_m628A {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {ℓ : LoanId}
    {ρ : Option Lifetime} {c : Value} :
    Value.SubjBack_m463B (.activatedResLoan a τ_p τ_c β τ_f c)
      (.activatedResLoan a τ_p τ_c β τ_f (.shrLoan true ℓ ρ c)) := by
  intro T H ℓ' α₀ α τ_p_0 τ_p' w hrd hpa hpin
  cases T with
  | nil => cases Read.det hrd (.base rfl rfl)
  | cons e T =>
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hrd
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          obtain ⟨d', hd', hpd⟩ := Value.pinAlong_cons.mp hpa
          simp only [Value.pinChildAt, Option.some.injEq] at hd'
          subst hd'
          have hpin' : (Value.shrLoan true ℓ ρ c).PinnableAlong H T := hpin.cons_inv rfl
          cases T with
          | nil => cases Read.det hdr (.base rfl rfl)
          | cons e₂ T =>
              obtain ⟨d₂, hd₂, hd₂r⟩ := Read.cons_iff.mp hdr
              cases e₂ with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hd₂
                  subst hd₂
                  obtain ⟨d₃, hd₃, hpd₃⟩ := Value.pinAlong_cons.mp hpd
                  simp only [Value.pinChildAt, Option.some.injEq] at hd₃
                  subst hd₃
                  have hrk : Read (.activatedResLoan a τ_p τ_c β τ_f c) [.loan] c :=
                    Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩
                  refine ⟨.loan :: T, ℓ', τ_p_0, τ_p', w, Read.cons_iff.mpr ⟨c, rfl, hd₂r⟩,
                    ⟨c, rfl, hpd₃⟩, ?_⟩
                  exact Value.PinnableAlong.append (Q := [.loan])
                    (fun P₁ e P₂ y hP hy => by
                      cases P₁ with
                      | nil =>
                          cases Read.det hy (.base rfl rfl)
                          simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
                      | cons q P₁ => simp at hP) hrk (hpin'.cons_inv rfl)
              | var | deref | cycle | bot | ifThenElse | field _ =>
                  simp [Value.childAt] at hd₂
      | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.childAt] at hd

/-- **The widened cover across every step of the live cascade** (all fifteen kinds; ActMAT by the
    opaque-anchor carry and `Value.subjBack_mat_m628A`; every other kind by `Env.WalkCov_m437A.rewriteB_m468A`, with NO `hF`
    obligation and NO class lemma — `covHF_m437A`, `actDemote_noSubj_m437A`,
    `toBC_hidden_subtype_visible`, `BC.LftComp.of_deadToEmpty_rev_m437A`, `arlFml_back_*`,
    `arlFml_not_mat_m475B`, ActNUNFOLD's `hnf` all unused). -/
theorem Env.ExitCascadeStep.cov_m437A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hst : Env.ExitCascadeStep D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := hst
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      vs₁, ηs₁, φ₁, T_d₁, -, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      rfl⟩ := hL
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_foldHeader_m437A.toB_m468A hhid hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hN
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_mbView_m437A.toB_m468A hhid hanc
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
    exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_mbView_m437A.toB_m468A hhid hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, rfl⟩ := hAL
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_arlFuture_m437A.toB_m468A hhid hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, rfl⟩ := hDm
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_dres_m437A.toB_m468A hhid hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -,
      rfl⟩ := hNR
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_foldHeader_m437A.toB_m468A hhid hanc
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
      hrK, hwK, hs, hc, -, -, hrc, hwP, -, -, -, -, -, rfl⟩ := hAD
    exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_dres_m437A.toB_m468A hhid hanc
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, -, hrK, hwK, hs, hc, -, -, hrc, hwP,
      -, -, -, rfl⟩ := hAH
    exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_shrHide_m437A.toB_m468A hhid hanc
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, hget, -, hrK, hwK,
      hs, hc, -, -, hrc, hwP, -, -, -, -, -, -, -, -, rfl⟩ := hSA
    exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_arlFuture_m437A.toB_m468A hhid hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hNU
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRwB_unfold_m468A hhid hanc
  · /- ActMAT (kind 11): the anchor carry at the visible activated reserved loan -/
    obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, hvQ, hrK, hwK, -, -,
      ⟨a, τ_p₁, τ_c₁, β, τ_f, rfl, -⟩, -, -, -, -, rfl⟩ := hAM.pos_m475B
    exact h.anchor_m463B hget (Value.PinAlong.of_visibleAlong hvQ) hrK hwK
      (by simp [Value.actSet, Value.toBC])
      (fun e => by
        cases e with
        | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.visibleChildAt])
      (fun e => by
        cases e with
        | var | deref | loan | cycle | bot | ifThenElse | field _ =>
            simp [Value.actSet, Value.visibleChildAt])
      Value.subjBack_mat_m628A (fun a => by rw [hhid]) (fun p => by rw [hanc])
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hAU
    exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRwB_unfold_m468A hhid hanc
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget, -,
      hrK, hwK, hs, hc, -, -, hrc, hwP, -, -, -, -, -, -, -, rfl⟩ := hAR
    exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_foldHeader_m437A.toB_m468A hhid hanc
  · rcases hAB with hAB | hAB
    · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
        c, f', hget, -, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hAB
      exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_arbStored_m512A.toB_m468A hhid hanc
    · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, a, β, τ_p, τ_f, τ'_p, τ'_f, c₁, hget, -, hrK, hwK,
        hs, hc, -, -, hrc, hwP, -, -, -, -, -, -, -, -, rfl⟩ := hAB
      exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_arbStored_m512A.toB_m468A hhid hanc

/-- Along the live cascade. -/
theorem Env.exitCascade_cov_m437A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω₁ : Env}
    (hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω₁ := by
  have key : Env.WalkCov_m437A D Δ Γ E Ω₁ ∧ Env.SimInvariantCore D Δ Γ Ω₁ ∧
      Env.EndPinPremises D Δ Γ Ω₁ := by
    induction hch with
    | refl => exact ⟨h, hinv, hpre⟩
    | tail _ hs ih =>
        obtain ⟨hcov, hcore, hpre'⟩ := ih
        obtain ⟨-, hcore', hpre'', -, -, hhid, hanc, -⟩ := Env.ExitCascadeStep.facts hcore hpre' hs
        exact ⟨hs.cov_m437A hhid hanc hcov, hcore', hpre''⟩
  exact key.1

/-! ## The seventh walk kind (RC-W, m620A; to be a disjunct after m625A) -/

/-- **The widened cover across RC-W** (`Env.WalkCov_m437A.rcw_m620A` without the class: a subject of
    the realized content has a non-hidden view — the step's own conjunct — so is no subject; the rest
    as the anchor carry). -/
theorem Env.WalkCov_m437A.rcw_m620A {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : String → Prop}
    {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω) (hs : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') :
    Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x₀, root, out, X, c, c', Q, e₀, hget, -, -, hrX, hpc, hop, hop', -, hwc, hbc, hh, ha,
    hin, rfl⟩ := hs.walkData
  have hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hh]
  have hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  have hcX : X.childAt e₀ = some c := Value.pinChildAt_childAt hpc
  have hw : Write root Q (X.setChildTuD e₀ c') out := Write.liftChild_m620A hrX hcX hwc
  have hrc : Read root (Q ++ [e₀]) c := hrX.append (Read.cons_iff.mpr ⟨c, hcX, .base rfl rfl⟩)
  have hK'mb : ∀ ℓ α₀ α τ_p_0 τ_p w, X.setChildTuD e₀ c' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w he
    have h0 := hop' .deref
    rw [he] at h0
    cases h0
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv⟩ := hs
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  have hgetU := hget'
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    by_cases hin' : ∃ S, π.projs = Q ++ e₀ :: S
    · exfalso
      obtain ⟨S, hS⟩ := hin'
      have hrc' : Read out (Q ++ [e₀]) c' := hwc.readback
      have hS' : π.projs = (Q ++ [e₀]) ++ S := by rw [hS]; simp
      rw [hS'] at hrr hpa
      obtain ⟨m, hm, hmS⟩ := Read.split hrr
      obtain rfl := Read.det hm hrc'
      have hnh : ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, Q ++ e₀ :: S⟩ α₀ := by
        have := Value.PinnableAlong.not_ifhc_m437A (π := π) hgetU hal
        obtain ⟨p, P⟩ := π
        simp only at hπi hS
        subst hπi hS
        exact this
      exact (hin S ℓ α₀ (some α) τ_p_0 τ_p w' (hpa.append_left hrc') hmS
        (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα₀, hα₀p⟩) hnh).1 α rfl hα
    have hS2 : ∀ U, π.projs ≠ (Q ++ [e₀]) ++ U := fun U hU => hin' ⟨U, by rw [hU]; simp⟩
    rw [hP] at hα₀p hαp
    rw [hhid α₀] at hα₀
    rw [hhid α] at hα
    rw [hch] at hal
    have hpa₀ : root.PinAlong π.projs := hwc.pinAlong_back hpa hS2
    have hal₀ := Write.pinnable_nonext_back_m463B hwc hrc hS2 hal
    have hnv₀ : ¬ root.VisibleAlong π.projs := fun hv => hnv ((hwc.visibleAlong_nonext hS2).mpr hv)
    obtain ⟨w, hm₀⟩ : ∃ w, Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
      by_cases hext : ∃ U, π.projs = Q ++ U
      · obtain ⟨U, hU⟩ := hext
        rw [hU] at hrr
        obtain ⟨m, hm, hmU⟩ := Read.split hrr
        obtain rfl := Read.det hm hw.readback
        cases U with
        | nil => exact absurd (Read.det (.base rfl rfl) hmU) (hK'mb _ _ _ _ _ _)
        | cons f U' =>
            have hfe : f ≠ e₀ := fun hfe => hin' ⟨U', by rw [hU, hfe]⟩
            obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hmU
            rw [Value.childAt_setChildTuD_ne hcX hfe] at hd
            exact ⟨w', by rw [hU]; exact hrX.append (Read.cons_iff.mpr ⟨d, hd, hdU⟩)⟩
      · have hS : ∀ U, π.projs ≠ Q ++ U := fun U hU => hext ⟨U, hU⟩
        obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hrX hS hrr
        obtain ⟨w, rfl, -⟩ := Value.WrapRel.mutBorrow_back (nt := X.setChildTuD e₀ c')
          (v_a := X) (hrel.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hK'mb rfl
        exact ⟨w, hm₀⟩
    rw [hK]
    obtain ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩ := h π x₀ root ℓ α₀ α τ_p_0 τ_p w
      ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀⟩
    have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := fun e S hQS => by
      rw [hQS] at hvis
      obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hrX _).mp hvis
      obtain ⟨c₁, hc₁, -⟩ := Value.visibleAlong_cons.mp hvK
      rw [hop e] at hc₁
      cases hc₁
    obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m463B hw hrX hbc hQ₀ hrn
    exact ⟨Q₀, R₀, n', hPQ, (hw.visibleAlong_iff Q₀ hQ₀).mpr hvis, hrn', hnn ▸ hdg⟩
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    rw [hK]
    rw [hP] at hα₀p hαp
    rw [hhid α₀] at hα₀
    rw [hhid α] at hα
    rw [hch] at hal
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv⟩

/-- **The widened cover is kept by every post-phase walk step** (the six kinds of base576 and m625A's seventh, RC-W;
    `Env.WalkCov_m437A.postWalkStep_m463B` without the class). -/
theorem Env.WalkCov_m437A.postWalkStep_m463B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {E : String → Prop} {Ω Ω' : Env}
    (h : Env.WalkCov_m437A D Δ Γ E Ω) (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E Ω' := by
  rcases hs with hW | hDR | hAL | hAWc | hRD | hFF | hRC
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, hfs, hrK,
      hrw, -, -, -, -, -, -, -, hwr, rfl, -⟩ := hW
    exact h.anchor_m463B hget (Value.FoldedSpineAlong.pinAlong_m463B Q hfs) hrK hwr
      (by simp [Value.toBC]) Value.visibleChildAt_fold_m463B Value.visibleChildAt_fold_m463B
      (hrw.subjBack_m463B) hhid hanc
  · obtain ⟨i, hfd, -⟩ := hDR
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
      β, τ'_p, τ'_c, hget, hfs, hrK, hwr, hsp, hrM, hwM, -, -, -, -, -, rfl⟩ := hfd
    exact h.anchor_m463B hget (Value.FoldedSpineAlong.pinAlong_m463B Q hfs) hrK hwr
      (by simp [Value.toBC]) Value.visibleChildAt_fold_m463B Value.visibleChildAt_fold_m463B
      (Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwM hrM (Value.LoanSpineAlong.pin_m628A hsp)
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he))))
      hhid hanc
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, L, α', β', τ_p',
      τ_c', X, f', -, hget, hfs, hrK, hwr, -, -, hsp, hrN, hwN, -, -, -, -, -, -, -, rfl,
      -⟩ := hAL
    exact h.anchor_m463B hget (Value.FoldedSpineAlong.pinAlong_m463B Q hfs) hrK hwr
      (by simp [Value.toBC]) Value.visibleChildAt_fold_m463B Value.visibleChildAt_fold_m463B
      (Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwN hrN (Value.LoanSpineAlong.pin_m628A hsp)
        (Value.subjBack_shrWrap_m463B Value.subjBack_arl_m463B L)))
      hhid hanc
  · exact h.awc_m463B hAWc hhid hanc
  · obtain ⟨i, x, root, out, Q, K, K', P, C, -, hget, hfs, hrK, hwr, hrd, hbc, rfl, -⟩ := hRD
    obtain ⟨hop, hop', -⟩ := hrd.shape_m463B
    exact h.anchor_m463B hget (Value.FoldedSpineAlong.pinAlong_m463B Q hfs) hrK hwr hbc hop hop'
      (hrd.subjBack_m463B) hhid hanc
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, -, hfs, hrK, hwK, -, hvge,
      -, -, -, -, -, -, rfl⟩ := hFF
    exact h.anchor_m463B hget (Value.FoldedSpineAlong.pinAlong_m463B Q hfs) hrK hwK
      (by simp [Value.toBC]) Value.visibleChildAt_fold_m605B Value.visibleChildAt_fold_m605B
      (Value.subjBack_fold_m605B hvge) hhid hanc
  · exact h.rcw_m620A hRC

end BorrowCheck.LLBCA

end
