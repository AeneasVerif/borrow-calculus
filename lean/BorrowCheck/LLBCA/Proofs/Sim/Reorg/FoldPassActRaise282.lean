module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ActRaiseProducer276
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepHid119
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesWire90
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx111At

/-!
# The fold pass's ActRAISE arm (round m282B, S2-3 of `reports/bc3-wI-m264.md`)

`reports/bc3-wB-m282.md`; producer `Env.actRaise_produce_m276A` (`ActRaiseProducer276.lean`,
round m276A), its "S2-3 needs" section in `reports/bc3-wA-m276.md`.

* `fold_pass_fieldRewrite_m282B`: **a rewrite of a node of a folded field
  (`Env.FoldFieldRewrite`, so every ActRAISE step) is a step of the pass** (current frame), under
  its four side conditions (the new node's borrows are the old one's, its anchors are kept, its
  unreserved loans are kept, the F‴ₕ rider `Value.MbFoldBack_m119D`) and the new node not a live
  mutable borrow; the three pass counts change by the node's (`fold_pass_wrapV`'s proof, the
  write being generic).
* the leaves the pass takes: the **`⊥`-wrap** at the activated node or at a structural ancestor
  (`fold_pass_actRaiseBot_m282B`: the subject is buried, one open mutable borrow fewer) and the
  **elimination with an exact content** (`fold_pass_actRaiseElim_m282B`: the content is already
  exact at the node's own `mut_loan β τ_f`, so `Value.ContentRealTo_m276A.self` realizes it; one
  activated reserved loan fewer, the other counts kept).
* the third component of the pass measure, `Env.arlCount_m282B` (the number of activated reserved
  loans), with its write lemmas.
* the candidate `Env.ActRaiseCand_m282B` (the branch of `fold_pass_residual`), its step
  `fold_pass_actRaiseCand_m282B`, and the classification of its complement by the producer
  (`Env.actRaise_notCand_m282B`): what is left of an in-fold activated node on the subject's path
  is a named residue of the producer, the RAISE leaf (whose content realization is S2-4's), or the
  elimination with an inexact content (likewise).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ## The third component of the pass measure: the activated reserved loans -/

mutual
/-- Proof-only (round m282B): **the number of activated reserved loans** `ARL(…)` of a value (every
    node counted, below a `⊥` too). The elimination leaf of ActRAISE removes one and keeps the
    reserved loans with a current and the open mutable borrows. -/
def Value.arlCount_m282B : Value → Nat
  | .activatedResLoan _ _ _ _ _ v => v.arlCount_m282B + 1
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _
  | .fakeMutLoan _ v | .shrLoan _ _ _ v | .activatedResBorrow _ _ _ _ v
  | .cyclicResLoan _ _ _ _ _ _ _ v | .box v | .bot (some v) _
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => v.arlCount_m282B
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.arlCount_m282B vs
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. => 0

/-- `Value.arlCount_m282B` of a list of values. -/
def Values.arlCount_m282B : List Value → Nat
  | [] => 0
  | v :: vs => v.arlCount_m282B + Values.arlCount_m282B vs
end

theorem Values.arlCount_set_m282B :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.arlCount_m282B (vs.set i x) + y.arlCount_m282B =
        Values.arlCount_m282B vs + x.arlCount_m282B
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.arlCount_m282B]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.arlCount_set_m282B (x := x) h
      simp only [List.set_cons_succ, Values.arlCount_m282B]
      omega

/-- **A write replaces the count of the overwritten node by that of the new one.** -/
theorem Write.arlCount_add_m282B {v nv v' : Value} {P : PathElems} (hw : Write v P nv v') :
    ∀ {old : Value}, Read v P old →
      v'.arlCount_m282B + old.arlCount_m282B = v.arlCount_m282B + nv.arlCount_m282B := by
  induction hw with
  | base hP hout =>
      intro old hr
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      omega
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | virtualMutLoan hv hP hout _ ih | fakeMutLoan hv hP hout _ ih
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih
  | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih | resLoan hv hP hout _ ih
  | activatedResLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih
  | ifThenElse hv hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc
      simp only [Value.arlCount_m282B]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc
      have hs := Values.arlCount_set_m282B (x := v_i') hi
      simp only [Value.arlCount_m282B]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc
      have hs := Values.arlCount_set_m282B (x := υ') hf
      simp only [Value.arlCount_m282B]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc
      have hs := Values.arlCount_set_m282B (x := υ') hf
      simp only [Value.arlCount_m282B]
      omega

/-- Proof-only (round m282B): the number of activated reserved loans of an environment. -/
def Env.arlCount_m282B (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.arlCount_m282B).sum

private theorem sum_map_set_m282B {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set_m282B (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- A one-binding update replaces the binding's count of activated reserved loans. -/
theorem Env.arlCount_update_add_m282B {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (out : Value) :
    (Ω.update i out).arlCount_m282B + root.arlCount_m282B =
      Ω.arlCount_m282B + out.arlCount_m282B := by
  unfold Env.arlCount_m282B
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m282B (f := fun q => q.2.arlCount_m282B) hget

/-- A one-binding update replaces the binding's count of open mutable borrows. -/
theorem Env.openMbCount_update_add_m282B {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (out : Value) :
    (Ω.update i out).openMbCount + root.openMbCount = Ω.openMbCount + out.openMbCount := by
  unfold Env.openMbCount
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m282B (f := fun q => q.2.openMbCount) hget

/-! ## Side lemmas of a rewrite -/

/-- **The rider of an unwrap** (the elimination leaf: the new node is the old node's only child at
    `e₀`, the old node is not a folded value). -/
theorem Value.MbFoldBack_m119D.unwrap_m282B {N u : Value} {e₀ : PathElem}
    (hch : N.childAt e₀ = some u)
    (hNadt : ∀ T n h τs vs ηs ζ φ, N ≠ .adt T n false h τs vs ηs ζ φ) :
    Value.MbFoldBack_m119D N u := by
  refine ⟨fun R ℓ α₀ a τ_p_0 τ_p w h => ⟨e₀ :: R, Read.cons_iff.mpr ⟨u, hch, h⟩, fun _ ch hi => ?_⟩,
    fun R name w h => ⟨e₀ :: R, Read.cons_iff.mpr ⟨u, hch, h⟩⟩⟩
  obtain ⟨Q_f, e', S', T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩ := hi
  cases Q_f with
  | nil => exact absurd (Read.det (.base rfl rfl) hrf) (hNadt T n αs τs υs ηs ζ φ)
  | cons e₁ Q₁ =>
      simp only [List.cons_append, List.cons.injEq] at hQ
      obtain ⟨rfl, rfl⟩ := hQ
      obtain ⟨c₁, hc₁, hcr₁⟩ := Read.cons_iff.mp hrf
      rw [hch] at hc₁
      cases hc₁
      exact ⟨Q₁, e', S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hcr₁, hη⟩

/-- **The visible dead pins are kept** by a write at a position that is not visible after the
    write (inside a folded value), whose new node is not a dead mutable borrow
    (`Env.DeadVisiblePinnedP.write_noVisibleBelow` without asking the new node to have no visible
    position: every position below the write is invisible already). -/
theorem Env.DeadVisiblePinnedP.write_notVisible_m282B {A : Lifetime → Prop} {Ω Ω' : Env}
    {π : Path} {nv : Value} (h : Env.DeadVisiblePinnedP A Ω) (hw : EnvWrite Ω π nv Ω')
    (hπ : ¬ Ω'.VisiblePath π)
    (hnmb : ∀ ℓ α₀ τ_p_0 τ_p v_c, nv ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) :
    Env.DeadVisiblePinnedP A Ω' := by
  intro ρ ℓ α₀ τ_p_0 τ_p v_c hx hvis hcur hA
  have hcur' : ¬ Ω.OutsideCurFrame ρ := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [← hw.curFrame_bindings_length]
  by_cases hρ : ∃ (e : PathElem) (S : PathElems), ρ = π ++ (e :: S)
  · obtain ⟨e, S, rfl⟩ := hρ
    exact absurd ((hw.read_written.visiblePath_append (e :: S)).mp hvis).1 hπ
  have hext : ∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S) :=
    fun e S he => hρ ⟨e, S, he⟩
  have hvis₀ := (hw.visiblePath_iff ρ hext).mp hvis
  obtain ⟨hl, hwv, hΩ⟩ := hw
  subst hΩ
  obtain ⟨hlx, hrx⟩ := hx
  by_cases hpos : π.pos = ρ.pos
  · rw [← hpos, Env.lookup_update_self hl] at hlx
    cases hlx
    rcases hwv.read_cases hrx with ⟨_, hs⟩ | ⟨S, hR, hn⟩ | ⟨S, hS, hSne, old, hold, hwo⟩
    · exact h ρ ℓ α₀ τ_p_0 τ_p v_c (.base (hpos ▸ hl) hs) hvis₀ hcur' hA
    · cases S with
      | nil => exact hnmb ℓ α₀ τ_p_0 τ_p v_c (hn.det (.base rfl rfl)).symm
      | cons e S =>
          refine (hext e S ?_).elim
          cases ρ
          cases π
          simp only at hpos hR
          subst hpos
          subst hR
          rfl
    · cases S with
      | nil => exact (hSne rfl).elim
      | cons e S =>
          obtain ⟨w₀, rfl⟩ := hwo.mutBorrow_cons_back
          exact h ρ ℓ α₀ τ_p_0 τ_p w₀ (.base (hpos ▸ hl) hold) hvis₀ hcur' hA
  · rw [Env.lookup_update_ne hpos] at hlx
    exact h ρ ℓ α₀ τ_p_0 τ_p v_c (.base hlx hrx) hvis₀ hcur' hA

/-! ## A rewrite of a node of a folded field is a step of the pass -/

/-- **A rewrite of a node of a folded field is a step of the pass** (round m282B; current frame;
    the proof of `fold_pass_wrapV` for a generic new node): the Reorg-Subtype and the structural
    facts by `Env.FoldFieldRewrite.reorg` (side conditions `hxr`, `hanc`); `sim_inv` by
    `Env.RetargetFacts.updateCur` and `Env.RetargetFacts.simInvariantCur_m144A`, F‴ₕ of the target
    by `Env.FoldFieldRewrite.fksViewHid_m119D` (the rider `hmb`), the unreserved loans by `hkept`;
    the visible dead pins (the write is inside a folded value,
    `Env.DeadVisiblePinnedP.write_notVisible_m282B`); the caller-frame facts (the variable
    payloads of `u` are `N`'s: the rider's second half); the carry (the outer frames are kept).
    The three pass counts change by the rewritten node's. -/
theorem fold_pass_fieldRewrite_m282B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {N u : Value} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.FoldFieldRewrite D Δ Γ₀ N u Ω Ω')
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y)
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hkept : N.ResKept u) (hmb : Value.MbFoldBack_m119D N u)
    (hnmb : ∀ ℓ α₀ τ_p_0 τ_p v_c, u ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧
      Ω'.rlTrueCount + N.rlTrueCount = Ω.rlTrueCount + u.rlTrueCount ∧
      Ω'.openMbCount + N.openMbCount = Ω.openMbCount + u.openMbCount ∧
      Ω'.arlCount_m282B + N.arlCount_m282B = Ω.arlCount_m282B + u.arlCount_m282B := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hancEq⟩ :=
    h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles hxr hanc
  have hfva := Env.FoldFieldRewrite.fksViewHid_m119D (Env.SimInvariant.toEC_m90I hinv) h hhid
    hancEq hmb
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hKs : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P) := ⟨vs[k], List.getElem?_eq_getElem hk, hPf⟩
  have hvar : PathElem.var ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  -- `sim_inv`: a retarget of the current frame
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hkept
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := hf.curHiddenPinned2V_of_writeMb hinv.toNoP3 hget hrAll hwAll
        fun R ℓ α₀ a τ_p_0 τ_p w hr => by
          obtain ⟨R', hR', -⟩ := hmb.1 R ℓ α₀ a τ_p_0 τ_p w hr
          exact ⟨R', w, hR'⟩)
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ u (Ω.update i out) := .base hl hwAll rfl
  have hrK' : EnvRead (Ω.update i out) ⟨i, Q⟩
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .base (Env.lookup_update_self hl) hwK.readback
  have hdvp' := hdvp.write_notVisible_m282B hew (Call.Env.not_visiblePath_field hrK' k P) hnmb
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun hi => absurd hcur (by omega)) hvar
      hmb.2
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hrAll) hew
  have hmbW := hwAll.openMbCount_add hrAll hbot
    ((Value.FoldedSpineAlong.noVml hQ).append hrK (Value.FoldedSpineAlong.noVml hKs))
  have hmbE := Env.openMbCount_update_add_m282B hget out
  have harlW := Write.arlCount_add_m282B hwAll hrAll
  have harlE := Env.arlCount_update_add_m282B hget out
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
    .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩, hrl, by omega, by omega⟩

/-! ## The leaves the pass takes -/

/-- **The ActRAISE `⊥`-wrap is a step of the pass burying the subject** (round m282B): a done
    `⊥`-wrap of a node `N` (the activated node, or a structural ancestor of it: the producer's
    `⊥`-leaf and `⊥`-above outcomes) holding the subject's mutable borrow at `R` (off any `⊥` and
    virtual mutable loan) lowers `openMbCount` and keeps `rlTrueCount`. -/
theorem fold_pass_actRaiseBot_m282B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {N : Value} {B : BC.Ty} {i : Nat} {Q₀ π : PathElems}
    (h : Env.ActRaiseDone_m276A D Δ Γ₀ N (.bot (some N) B) Ω i Q₀ π) {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hM : Read N R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hbR : PathElem.bot ∉ R)
    (hvR : N.NoVmlAlong R) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      Ω'.rlTrueCount = Ω.rlTrueCount := by
  obtain ⟨Ω', hFR, -⟩ := h
  obtain ⟨hstep, hrl, hmb, -⟩ := fold_pass_fieldRewrite_m282B hinv hdvp hFR
    (fun hr => Value.read_botSome_m69D hr)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    Value.MbFoldBack_m119D.botWrap_m119D
    (fun _ _ _ _ _ he => by cases he)
  have h4 := hM.openMbCount_le hbR hvR
  simp only [Value.openMbCount, Value.rlTrueCount] at h4 hmb hrl
  exact ⟨Ω', hstep, by omega, by omega⟩

/-- **The ActRAISE elimination with an exact content is a step of the pass** (round m282B): the
    activated reserved loan is replaced by its content `c`, exact at the node's own re-check type
    (`c.toBC = mut_loan β τ_f`); one activated reserved loan fewer, the reserved loans with a
    current and the open mutable borrows kept. -/
theorem fold_pass_actRaiseElim_m282B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {c : Value} {i : Nat} {Q₀ π : PathElems}
    (h : Env.ActRaiseDone_m276A D Δ Γ₀ (.activatedResLoan a τ_p τ_c β τ_f c) c Ω i Q₀ π)
    (hex : c.toBC = .mutLoan β τ_f) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount ∧ Ω'.arlCount_m282B < Ω.arlCount_m282B := by
  obtain ⟨Ω', hFR, -⟩ := h
  obtain ⟨hstep, hrl, hmb, harl⟩ := fold_pass_fieldRewrite_m282B hinv hdvp hFR
    (fun {R} {_} hr => .inr ⟨.loan :: R, Read.cons_iff.mpr ⟨c, by simp [Value.childAt], hr⟩⟩)
    (fun {Γa} => ⟨fun h => by
      simp only [Value.AnchorsDead] at h
      exact h, fun h => by
      simp only [Value.AnchorsContained] at h
      exact h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.unwrap_m282B (e₀ := .loan) (by simp [Value.childAt])
      (fun _ _ _ _ _ _ _ _ he => by cases he))
    (fun _ _ _ _ _ he => by
      subst he
      simp [Value.toBC] at hex)
  simp only [Value.openMbCount, Value.rlTrueCount, Value.arlCount_m282B] at hmb hrl harl
  exact ⟨Ω', hstep, by omega, by omega, by omega⟩

/-! ## The candidate of the pass, its step, and its complement -/

/-- Proof-only (round m282B): **an ActRAISE candidate on the subject's path** (the branch `hactR`
    of `fold_pass_residual`): in the current frame, the subject's path `π_b` crosses the field `k`
    (value `f`) of a folded value `K` (anchor `none`) read at `Q₀`, with no folded value strictly
    above `Q₀` (`¬ Value.FoldAboveAlong_m276A`), then reaches an activated reserved loan
    `N = ARL(a, τ_p, τ_c, β, τ_f, c)` along a structural path `P` of the field and continues into
    its content (`.loan :: S`); and an ActRAISE step the pass takes is done there: the `⊥`-wrap of
    `N` or of a structural ancestor of it (`P = P₁ ++ P₂`: the producer's `⊥`-leaf, `P₂ = []`, and
    `⊥`-above outcomes), or the elimination of `N` with its content already exact at its own
    `mut_loan β τ_f` (`Value.ContentRealTo_m276A.self`). -/
def Env.ActRaiseCand_m282B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) : Prop :=
  ∃ (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat) (f : Value)
    (P S : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (c : Value),
    π_b.pos < Ω.curFrame.bindings.length ∧ π_b.projs = Q₀ ++ .field k :: (P ++ .loan :: S) ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.StructAlong P ∧ Read f P (.activatedResLoan a τ_p τ_c β τ_f c) ∧
    ¬ root.FoldAboveAlong_m276A Q₀ ∧
    ((∃ (P₁ P₂ : PathElems) (anc : Value) (B : BC.Ty), P = P₁ ++ P₂ ∧ Read f P₁ anc ∧
        Env.ActRaiseDone_m276A D Δ Γ anc (.bot (some anc) B) Ω π_b.pos Q₀ (.field k :: P₁)) ∨
      (c.toBC = .mutLoan β τ_f ∧
        Env.ActRaiseDone_m276A D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c) c Ω π_b.pos Q₀
          (.field k :: P)))

/-- A candidate is in the current frame. -/
theorem Env.ActRaiseCand_m282B.cur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {root : Value} {π_b : Path} (h : Env.ActRaiseCand_m282B D Δ Γ Ω root π_b) :
    π_b.pos < Ω.curFrame.bindings.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcur, -⟩ := h
  exact hcur

/-- **The ActRAISE arm of the pass** (round m282B): at a candidate, the `⊥`-wrap buries the
    subject (one open mutable borrow fewer) or the elimination removes an activated reserved loan
    (the open mutable borrows kept); the reserved loans with a current are kept. -/
theorem fold_pass_actRaiseCand_m282B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hc : Env.ActRaiseCand_m282B D Δ Γ₀ Ω root π_b) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      (Ω'.openMbCount < Ω.openMbCount ∨
        (Ω'.openMbCount = Ω.openMbCount ∧ Ω'.arlCount_m282B < Ω.arlCount_m282B)) := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, f, P, S, a, τ_q, τ_c, β, τ_f, c, -, hπ, hrK, hf, -,
    -, -, hbot | ⟨hex, hel⟩⟩ := hc
  · obtain ⟨P₁, P₂, anc, B, rfl, hra, hdone⟩ := hbot
    have hproj : π_b.projs = (Q₀ ++ .field k :: P₁) ++ (P₂ ++ .loan :: S) := by
      rw [hπ]
      simp
    have hrA : Read root (Q₀ ++ .field k :: P₁) anc := hrK.append (.fieldAdt rfl hf rfl hra)
    have hpa' : root.PinAlong ((Q₀ ++ .field k :: P₁) ++ (P₂ ++ .loan :: S)) := hproj ▸ hpa
    have hrr' : Read root ((Q₀ ++ .field k :: P₁) ++ (P₂ ++ .loan :: S))
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hproj ▸ hrr
    obtain ⟨Ω', hstep, hlt, hrl⟩ := fold_pass_actRaiseBot_m282B hinv hdvp hdone
      (Read.down_m18 hrA hrr') (fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb))
      ((Value.PinAlong.noVml hpa').drop hrA)
    exact ⟨Ω', hstep, hrl, .inl hlt⟩
  · obtain ⟨Ω', hstep, hrl, hmb, hlt⟩ := fold_pass_actRaiseElim_m282B hinv hdvp hel hex
    exact ⟨Ω', hstep, hrl, .inr ⟨hmb, hlt⟩⟩

/-- **What is left of an in-fold activated reserved loan on the subject's path when the pass has
    no ActRAISE candidate** (round m282B, the classification of `¬ Env.ActRaiseCand_m282B` by the
    producer `Env.actRaise_produce_m276A`): at the data of a candidate (current frame, outermost
    unanchored fold `K` at `Q₀`, structural `P` to the node, the subject in its content), one of
    * a named residue of the producer (`Env.ActRaiseResidue_m276A`: a Dead-Right crossing on `P`,
      a non-structural field-type head other than `⊥` above the node, a borrow type or a
      target-only loan layer at the node);
    * the **raise** leaf: a target `mut_loan β' F` and the step for every content realized there —
      not taken by the pass (it needs a content realization, S2-4's REAL in content, and a
      measure component for "stored type differs from the field image", see the report);
    * the **elimination** leaf with a content that is NOT exact at `mut_loan β τ_f` (the step
      needs a realized content `w ≠ c`, S2-4).
    The `⊥`-wrap leaves and the elimination with an exact content are the candidate itself. -/
theorem Env.actRaise_notCand_m282B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {π_b : Path} {x : String}
    {root : Value} {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P S : PathElems} {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hpa : root.PinAlong π_b.projs)
    (hπ : π_b.projs = Q₀ ++ .field k :: (P ++ .loan :: S))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P (.activatedResLoan a τ_p τ_c β τ_f c))
    (hnest : ¬ root.FoldAboveAlong_m276A Q₀)
    (hnc : ¬ Env.ActRaiseCand_m282B D Δ Γ Ω root π_b) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ _ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      Env.ActRaiseResidue_m276A D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) ∨
        (∃ (P' C' : BC.Ty) (β' : Option Lifetime) (F : BC.Ty),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
              (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
              c.toBC (.mutLoan β' F) ∧
            F.WellFormed D Δ.toBC ∧ F.ValidLifetimes (Env.hctx Γ Ω) ∧
            BC.LftValid (Env.hctx Γ Ω) β' ∧
            ∀ c', Value.ContentRealTo_m276A D Δ (Env.hctx Γ Ω)
                (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
                c c' β' F →
              Env.ActRaiseDone_m276A D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c)
                (.activatedResLoan a P' C' β' F c') Ω π_b.pos Q₀ (.field k :: P)) ∨
        ((∀ w, Value.ContentRealTo_m276A D Δ (Env.hctx Γ Ω)
            (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
            c w β τ_f →
          Env.ActRaiseDone_m276A D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c) w Ω π_b.pos Q₀
            (.field k :: P)) ∧ c.toBC ≠ .mutLoan β τ_f) := by
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: (P ++ .loan :: S)) := hπ ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  obtain ⟨T_d, hT, hk', hout⟩ :=
    Env.actRaise_produce_m276A hwf hhw hacyc hcc hcur hget hQ₀ hrK hk hP hrN hnest
  refine ⟨T_d, hT, hk', ?_⟩
  have hf : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  rcases hout with hres | ⟨P₁, P₂, anc, B, hPe, -, hra, hdone⟩ | ⟨B, hdone⟩ | hraise | hel
  · exact .inl hres
  · exact absurd ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, vs[k], P, S, a, τ_p, τ_c, β, τ_f, c, hcur,
      hπ, hrK, hf, hP, hrN, hnest, .inl ⟨P₁, P₂, anc, B, hPe, hra, hdone⟩⟩ hnc
  · exact absurd ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, vs[k], P, S, a, τ_p, τ_c, β, τ_f, c, hcur,
      hπ, hrK, hf, hP, hrN, hnest, .inl ⟨P, [], _, B, (List.append_nil P).symm, hrN, hdone⟩⟩ hnc
  · exact .inr (.inl hraise)
  · obtain ⟨-, -, -, -, hdo⟩ := hel
    by_cases hex : c.toBC = .mutLoan β τ_f
    · obtain ⟨hnwf, halN, -, -⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hrK hk hP hrN
      obtain ⟨-, -, hcwf, -⟩ := hnwf
      obtain ⟨-, -, hvc, -, -, -⟩ := halN
      exact absurd ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, vs[k], P, S, a, τ_p, τ_c, β, τ_f, c, hcur,
        hπ, hrK, hf, hP, hrN, hnest, .inr ⟨hex, hdo c (.self hex hcwf hvc)⟩⟩ hnc
    · exact .inr (.inr ⟨hdo, hex⟩)

end BorrowCheck.LLBCA

end
