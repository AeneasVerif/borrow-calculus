module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FFNorm574
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.NUnfoldFF487
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrFactsW561
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrLeafX561
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSync335
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkCover437

/-!
# FN-X: FF-NORM then NUNFOLD at the End exit (round m590A)

`reports/bc3-wA-m590.md`; C2 of `reports/bc3-wC-m564.md`. The End exit's loan-spine chain walk
through live reservations (`Env.exitLiveWalk_chainAtLR_m527B`) stops, after WRAP-K, at a nested
one-constructor existential-free struct `K` read along a loan spine (through live reservations) of a
field of an unanchored fold `K₀` (`Env.ChainLeftLRK_m589A`). NUNFOLD (cascade kind 10,
`Env.NestedUnfoldStep_m468A`) is not available there: its parent re-check needs `K`'s fields typed
at the BC index reached through the reservations. FF-NORM (`Reorg/FFNorm574.lean`) rewrites `K`'s
fields by a VGE guided to `∅` (`K'`, R10.3's node fact `Value.FoldedFieldsLocal`); then the
unfolded `K'` is below the folded one at EVERY index (`Value.unfold_toBC_sub_ff_m482I`) and the
parent re-checks along any loan spine (`BC.SubtypeTF.replaceIn_le`).

FF-NORM is NOT a cascade kind (the walk keeps its subject's content, m564C): the composite
`FF-NORM ; NUNFOLD` (`Env.ExitFFNUnfold_m590A`) is a terminal outcome of the walk, lowering the
third component of the walk measure (`Env.foldCount_m533B`, `WalkMeasure.lean`) and raising none.

* `Env.ExitFFNormStep_m590A` — FF-NORM at the exit: a current-frame fold read along a folded spine
  at an invisible position, its fields related by a VGE (as a tuple) and by the walk interface
  `Value.LeafRel_m531A` (any flag), the new fold's facts, the F‴ₕ K-rider, (CF) at the position;
* `Env.ExitFFNUnfold_m590A` — FF-NORM, then kind 10 at the normalized state.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## The step -/

/-- Proof-only (round m590A): **FF-NORM at the End exit**. In the named binding `i` of the CURRENT
    frame, the existential-free (`ηs = []`), unanchored, headed fold `K` read at the INVISIBLE folded
    spine position `W` is rewritten into `K'`, its fields `vs ↦ vs'` related by a VGE at `K`'s index
    and by the walk interface `Value.LeafRel_m531A` (both as tuples: any forget flag `φ`); `K'` is
    Subtype-below `K` at that index for every loan set, has R10.3's node fact, is well formed, and
    meets the F‴ₕ K-rider; (CF) holds at `W`. -/
def Env.ExitFFNormStep_m590A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (W : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs vs' : List Value) (φ : Bool),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    root.FoldedSpineAlong W ∧ ¬ root.VisibleAlong W ∧
    Read root W (.adt T n false (some (αs, θ₀)) τs vs [] none φ) ∧
    Write root W (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) out ∧
    Value.VGE_m123D D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root W)
      (.tuple vs) (.tuple vs') ∧
    Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) (.tuple vs) (.tuple vs') ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root W) Λ
      (.adt T n false (some (αs, θ₀)) τs vs [] none φ)
      (.adt T n false (some (αs, θ₀)) τs vs' [] none φ)) ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).FoldedFieldsLocal D Δ (Env.hctx Γ Ω) ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root W) ∧
    Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω)
      (.adt T n false (some (αs, θ₀)) τs vs [] none φ)
      (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, W⟩ ∧ Ω' = Ω.update i out

/-- Proof-only (round m590A): **FF-NORM then NUNFOLD at the End exit** — the walk's terminal outcome
    at a nested struct through live reservations: FF-NORM of the nested fold, then cascade kind 10
    (`Env.NestedUnfoldStep_m468A`) of the normalized fold. -/
def Env.ExitFFNUnfold_m590A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (Ω₁ : Env) (i : Nat), Env.ExitFFNormStep_m590A D Δ Γ Ω Ω₁ ∧
    Env.NestedUnfoldStep_m468A D Δ Γ i Ω₁ Ω'

/-! ## The folded ADT nodes across a VGE -/

/-- **A VGE does not raise the folded ADT nodes** (round m590A; the `foldCount` half of
    `Value.VGE_m123D.arlFold_m574B`, restated below `ExitLive`): every constructor is a congruence
    or keeps its content verbatim; an in-place unfold removes one fold. -/
theorem Value.VGE_m123D.foldCount_le_m590A {Δ : TyVarCtx} {Γ : BC.LftCtx} {A : BC.LftSet}
    {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v'.foldCount_m533B ≤ v.foldCount_m533B := by
  induction h with
  | refl => exact le_refl _
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih =>
      simp only [Value.foldCount_m533B]
      exact ih
  | ifThenElse _ _ _ ih =>
      simp only [Value.foldCount_m533B]
      exact ih
  | resLoan _ _ _ _ _ _ _ ih =>
      simp only [Value.foldCount_m533B]
      exact ih
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResLoan | cyclicResLoan =>
      exact le_refl _
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none => exact le_refl _
      | some w => exact le_refl _
  | @tuple A vs vs' hlen _ ih =>
      simp only [Value.foldCount_m533B]
      exact Values.sum_le_m123D Values.foldCount_m533B Value.foldCount_m533B
        (fun _ _ => by simp [Values.foldCount_m533B]) vs vs' hlen fun i hi _ => ih i hi
  | @variants A T n τs vs vs' V V' hlen _ _ _ _ ih =>
      simp only [Value.foldCount_m533B]
      exact Values.sum_le_m123D Values.foldCount_m533B Value.foldCount_m533B
        (fun _ _ => by simp [Values.foldCount_m533B]) vs vs' hlen fun i hi _ => ih i hi
  | @cons A T n τs vs vs' ζ φ hlen _ ih =>
      simp only [Value.foldCount_m533B, if_true]
      have := Values.sum_le_m123D Values.foldCount_m533B Value.foldCount_m533B
        (fun _ _ => by simp [Values.foldCount_m533B]) vs vs' hlen fun i hi _ => ih i hi
      omega
  | @unfold A T n hd τs vs vs' ζ φ hlen _ _ _ ih =>
      simp only [Value.foldCount_m533B, if_true, Bool.false_eq_true, if_false]
      have := Values.sum_le_m123D Values.foldCount_m533B Value.foldCount_m533B
        (fun _ _ => by simp [Values.foldCount_m533B]) vs vs' hlen fun i hi _ => ih i hi
      omega

/-! ## Paths across a VGE, backwards -/

/-- A pin step of a node with a pin-spine head is its child step. -/
theorem Value.pinChildAt_of_head_m590A {v c : Value} {e : PathElem}
    (hh : v.pinSpineHead = true) (hc : v.childAt e = some c) : v.pinChildAt e = some c := by
  cases v with
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              revert hc
              simp [Value.pinChildAt, Value.childAt]
      | false => simp [Value.pinSpineHead] at hh
  | tuple | variants | mutBorrow | fakeMutLoan | shrLoan | box | adt | ifThenElse | activatedResBorrow
  | activatedResLoan =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          revert hc
          simp [Value.pinChildAt, Value.childAt]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | bot
  | fnPtr => simp [Value.pinSpineHead] at hh

/-- Proof-only (round m590A): the heads a revealable path goes through. -/
def Value.revealHead_m590A : Value → Bool
  | .tuple .. | .mutBorrow .. | .fakeMutLoan .. | .shrLoan .. | .box .. | .adt .. | .variants ..
  | .ifThenElse .. | .activatedResBorrow .. => true
  | .resLoan res .. => res
  | _ => false

/-- A revealable step is a child step of a node with a revealable head. -/
theorem Value.revealHead_of_revealableChildAt_m590A {v c : Value} {e : PathElem}
    (h : v.revealableChildAt e = some c) : v.revealHead_m590A = true ∧ v.childAt e = some c := by
  refine ⟨?_, Value.childAt_of_revealableChildAt h⟩
  cases v with
  | resLoan res =>
      cases res with
      | true => rfl
      | false =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.revealableChildAt, Value.upToFoldedChildAt] at h
  | tuple | variants | mutBorrow | fakeMutLoan | shrLoan | box | adt | ifThenElse | activatedResBorrow => rfl
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | bot
  | fnPtr | activatedResLoan =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.revealableChildAt, Value.upToFoldedChildAt] at h

/-- A child step of a node with a revealable head is a revealable step. -/
theorem Value.revealableChildAt_of_head_m590A {v c : Value} {e : PathElem}
    (hh : v.revealHead_m590A = true) (hc : v.childAt e = some c) : v.revealableChildAt e = some c := by
  cases v with
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              revert hc
              simp [Value.revealableChildAt, Value.upToFoldedChildAt, Value.childAt]
      | false => simp [Value.revealHead_m590A] at hh
  | tuple | variants | mutBorrow | fakeMutLoan | shrLoan | box | adt | ifThenElse | activatedResBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          revert hc
          simp [Value.revealableChildAt, Value.upToFoldedChildAt, Value.childAt]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | bot
  | fnPtr | activatedResLoan => simp [Value.revealHead_m590A] at hh

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- A VGE keeps the pin-spine head, backwards (round m590A; an in-place unfold keeps an ADT head). -/
theorem pinSpineHead_back_m590A {A : BC.LftSet} {x x' : Value}
    (h : Value.VGE_m123D D Δ Γ A x x') (hs : x'.pinSpineHead = true) : x.pinSpineHead = true := by
  cases h with
  | refl | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan | ifThenElse
  | cons | unfold | variants => exact hs

/-- A VGE keeps the revealable head, backwards (round m590A). -/
theorem revealHead_back_m590A {A : BC.LftSet} {x x' : Value}
    (h : Value.VGE_m123D D Δ Γ A x x') (hs : x'.revealHead_m590A = true) :
    x.revealHead_m590A = true := by
  cases h with
  | refl | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan | ifThenElse
  | cons | unfold | variants => exact hs

/-- **A pin path of the target of a VGE is one of its source** (round m590A). -/
theorem pinAlong_back_m590A : ∀ (P : PathElems) {A : BC.LftSet} {v v' : Value},
    Value.VGE_m123D D Δ Γ A v v' → v'.PinAlong P → v.PinAlong P
  | [], _, _, _, _, _ => trivial
  | e :: P, _, v, v', h, hp => by
      obtain ⟨c', hc', hpc⟩ := Value.pinAlong_cons.mp hp
      rcases h.childRel e with ⟨-, hn⟩ | ⟨A₁, x, x₁, hx, hx₁, hv⟩
      · rw [Value.pinChildAt_childAt hc'] at hn
        cases hn
      · rw [Value.pinChildAt_childAt hc'] at hx₁
        cases hx₁
        exact Value.pinAlong_cons.mpr ⟨x, Value.pinChildAt_of_head_m590A
          (h.pinSpineHead_back_m590A (Value.pinSpineHead_of_pinChildAt hc')) hx,
          pinAlong_back_m590A P hv hpc⟩

/-- **A revealable path of the target of a VGE is one of its source** (round m590A). -/
theorem revealableAlong_back_m590A : ∀ (P : PathElems) {A : BC.LftSet} {v v' : Value},
    Value.VGE_m123D D Δ Γ A v v' → v'.RevealableAlong P → v.RevealableAlong P
  | [], _, v, _, _, _ => Value.revealableAlong_nil v
  | e :: P, _, v, v', h, hp => by
      obtain ⟨c', hc', hpc⟩ := Value.revealableAlong_cons.mp hp
      obtain ⟨hh', hch'⟩ := Value.revealHead_of_revealableChildAt_m590A hc'
      rcases h.childRel e with ⟨-, hn⟩ | ⟨A₁, x, x₁, hx, hx₁, hv⟩
      · rw [hch'] at hn
        cases hn
      · rw [hch'] at hx₁
        cases hx₁
        exact Value.revealableAlong_cons.mpr ⟨x, Value.revealableChildAt_of_head_m590A
          (h.revealHead_back_m590A hh') hx, revealableAlong_back_m590A P hv hpc⟩

end Value.VGE_m123D

/-! ## FF-NORM: the Reorg and the counts -/

/-- **FF-NORM at the exit is a `Reorg-Subtype`** keeping the structural invariants and the BC view
    (round m590A; the first half of `Env.FFNormStep_m564.facts_m574B`: the fold's Subtype-Adt lifted
    to the binding by `Subtype.congr_of_toBC_eq_at_m109C`). -/
theorem Env.ExitFFNormStep_m590A.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, -, hQ, -, hrK, hwK, htup, -,
    hsub, -, hwfK', -, -, rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hto : (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ).toBC := by
    simp [Value.toBC]
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD W hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset (hsub Ω.loanSet)
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK := halRoot.read hrK
  have halK' : (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).AllValidLifetimes Γh := by
    have h0 := halK
    simp only [Value.AllValidLifetimes] at h0 ⊢
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1,
      htup.valid (Γ' := Γh) (show (Value.tuple vs).AllValidLifetimes Γh from h0.2.2.2.2)⟩
  have halOut := halRoot.write hwK halK'
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hacK : (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ).ACKept
      (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) := fun {Γa} hd => by
    have ha := htup.anchors Γa
    simp only [Value.AnchorsDead, Value.AnchorsContained] at ha hd ⊢
    exact ⟨⟨hd.1, ha.1 hd.2⟩, ha.2⟩
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (hwK.acKept hrK hQ.bot_not_mem hacK)
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

private theorem sum_map_set_m590A {f : BC.Binder × Value → Nat} :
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
      have ih := sum_map_set_m590A (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- A one-binding update replaces the binding's count of open mutable borrows (round m590A; the
    twin of `Env.openMbCount_update_add_m282B`, below `ExitLive`). -/
theorem Env.openMbCount_update_add_m590A {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (out : Value) :
    (Ω.update i out).openMbCount + root.openMbCount = Ω.openMbCount + out.openMbCount := by
  unfold Env.openMbCount
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m590A (f := fun q => q.2.openMbCount) hget

/-- **FF-NORM at the exit keeps `rlTrueCount`, does not raise `openMbCount` nor the folded ADT
    nodes** (round m590A): a VGE keeps the live reservations (`Value.VGE_m123D.rlTrueCount_eq_m561A`),
    the walk interface does not raise the open borrows, a VGE does not raise the folds. -/
theorem Env.ExitFFNormStep_m590A.counts {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') :
    Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.openMbCount ≤ Ω.openMbCount ∧
      Ω'.foldCount_m533B ≤ Ω.foldCount_m533B := by
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, -, hQ, -, hrK, hwK, htup, hlr,
    -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hs1 := htup.rlTrueCount_eq_m561A
  have hs2 := hlr.counts.1
  have hs3 := htup.foldCount_le_m590A
  simp only [Value.rlTrueCount, Value.openMbCount, Value.foldCount_m533B] at hs1 hs2 hs3
  /- rlTrueCount -/
  have h1 := Write.rlTrueCount_add hwK hrK
  simp only [Value.rlTrueCount] at h1
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
    at henv
  /- openMbCount -/
  have h2 := Write.openMbCount_add hwK hrK hQ.var_bot_not_mem.2 (Value.FoldedSpineAlong.noVml hQ)
  simp only [Value.openMbCount] at h2
  have h2e := Env.openMbCount_update_add_m590A hget out
  /- foldCount -/
  have h4 := Write.foldCount_add_m533B hwK hrK
  simp only [Value.foldCount_m533B, Bool.false_eq_true, if_false] at h4
  have h4e := Env.foldCount_update_add_m533B hget out
  exact ⟨by omega, by omega, by omega⟩

/-! ## The FF-NORM write: reads back, folds hiding, revealable positions -/

/-- The revealable paths of a fold entering a field are those of its fields as a tuple. -/
theorem Value.revealableAlong_adt_tuple_m590A {T : String} {n : Nat} {c : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {e : PathElem} {R : PathElems} :
    (Value.adt T n c hd τs vs ηs ζ φ).RevealableAlong (e :: R) ↔
      (Value.tuple vs).RevealableAlong (e :: R) := by
  cases e with
  | field i => exact Iff.rfl
  | deref | loan | bot | var | cycle | ifThenElse => exact Iff.rfl

/-- **A mutable borrow after an FF-NORM write, back in the source** (round m590A; the twin of
    `EnvWrite.insertSlrW_back_m561A`): strictly below the written fold it is a borrow of the old
    fold's fields at the same position with the same header whose content typings transfer (the
    walk interface `Value.LeafRel_m531A` of the fields); elsewhere it is the source's, possibly with
    the fold written below it. -/
theorem EnvWrite.ffNorm_mb_back_m590A {Δ : TyVarCtx} {Γh : BC.LftCtx} {E E' : Env} {π : Path}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
    {φ : Bool} (hh : Value.LeafRel_m531A D Δ Γh (.tuple vs) (.tuple vs'))
    (hr : EnvRead E π (.adt T n false hd τs vs [] none φ))
    (hw : EnvWrite E π (.adt T n false hd τs vs' [] none φ) E')
    {q : Path} {ℓ' : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p' : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w')) :
    (∃ (e : PathElem) (R' : PathElems), q = π ++ (e :: R') ∧ ∃ w₀,
      EnvRead E (π ++ (e :: R')) (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w₀) ∧
      ∀ (o : Option Lifetime) (τ : BC.Ty), (HasType D Δ Γh ∅ w₀ τ → HasType D Δ Γh ∅ w' τ) ∧
        (HasType D Δ (Γh.killOpt o) ∅ w₀ τ → HasType D Δ (Γh.killOpt o) ∅ w' τ)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
      ∃ w, EnvRead E q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) ∧
      (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧
        Write w P₂ (.adt T n false hd τs vs' [] none φ) w')) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd', hrE⟩ | ⟨S, rfl, hS⟩ |
    ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr ⟨fun e S hq => hd'.1 ?_, w', hrE, .inl rfl⟩
    subst hq
    exact ⟨rfl, List.prefix_append _ _⟩
  · cases S with
    | nil => cases hS.det (.base rfl rfl)
    | cons e R' =>
        obtain ⟨w₀, hw₀, htr⟩ := hh.mb (e :: R') ℓ' α₀ α τ_p_0 τ_p' w'
          (Value.read_adt_tuple_m574B.mp hS)
        refine .inl ⟨e, R', rfl, w₀, ?_, htr⟩
        obtain ⟨p, P⟩ := π
        exact EnvRead.append hr (Value.read_adt_tuple_m574B.mpr hw₀)
  · subst hπ
    refine .inr ⟨fun e S' hq => ?_, ?_⟩
    · have := congrArg (fun π : Path => π.projs.length) hq
      change q.projs.length = (q.projs ++ S ++ e :: S').length at this
      simp only [List.length_append, List.length_cons] at this
      omega
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          cases hwo with
          | derefMutBorrow hv hp hout hw' =>
              cases hv
              cases hout
              simp only [List.cons.injEq] at hp
              obtain ⟨rfl, rfl⟩ := hp
              exact ⟨_, hold, .inr ⟨S, rfl, hw'⟩⟩
          | base hp _ => cases hp
          | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan
          | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan
          | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse =>
              simp_all

/-- **A fold hiding a chain above a position strictly below the written fold is kept** (round
    m590A): above the written position by the write's spine, the written fold hides nothing
    (`ηs = []`), below it by the fields' interface (`Value.LeafRel_m531A.hide`). -/
theorem EnvWrite.ffNorm_hidingChain_fwd_m590A {Δ : TyVarCtx} {Γh : BC.LftCtx} {E E' : Env}
    {π : Path} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value} {φ : Bool} (hh : Value.LeafRel_m531A D Δ Γh (.tuple vs) (.tuple vs'))
    (hr : EnvRead E π (.adt T n false hd τs vs [] none φ))
    (hw : EnvWrite E π (.adt T n false hd τs vs' [] none φ) E')
    (hch : ∀ a, Env.chain E a = Env.chain E' a) {e : PathElem} {R' : PathElems} {α₀ : Lifetime}
    (hi : E.InsideFoldedHidingChain (π ++ (e :: R')) α₀) :
    E'.InsideFoldedHidingChain (π ++ (e :: R')) α₀ := by
  obtain ⟨b, v, hb, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
  obtain ⟨hl, hwv, rfl⟩ := hw
  rename_i root out
  have hl' : E.lookup π.pos = some v := by
    change E.bindings[π.pos]? = _ at hb
    simp [Env.lookup, hb]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have hrd : Read v π.projs (.adt T n false hd τs vs [] none φ) := by
    cases hr with
    | base hl₂ hr₂ =>
        rw [hl] at hl₂
        cases hl₂
        exact hr₂
  have hin' : out.InsideFoldedHidingIn α₀ (Env.chain E α₀) (π.projs ++ e :: R') := by
    refine Value.InsideFoldedHidingIn.back_ext_m119D hwv hrd (fun hK => ?_) hin
    obtain ⟨Q_f, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ, hrf, hη⟩ := hK
    have hne : ηs₁ ≠ [] := by
      rintro rfl
      rcases hη with hη | ⟨η, hη, -⟩
      · cases hη
      · cases hη
    cases Q_f with
    | nil =>
        cases hrf.det (.base rfl rfl)
        exact absurd rfl hne
    | cons e₂ Q_f =>
        exact ⟨e₂ :: Q_f, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ,
          Value.read_adt_tuple_m574B.mpr (hh.hide (e₂ :: Q_f) Tau n₁ αs₁ τs₁ υs₁ ηs₁ ζ₁ φ₁
            (Value.read_adt_tuple_m574B.mp hrf) hne), hη⟩
  refine Env.insideFoldedHidingChain_iff_value.mpr ⟨b, out, ?_, ?_⟩
  · change (E.update π.pos out).bindings[π.pos]? = _
    rw [Env.bindings_update E π.pos out hb]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb).1
  · rw [← hch α₀]
    exact hin'

/-- **A revealable position strictly below the written fold is revealable in the source** (round
    m590A): the path down to the fold is kept by the write, the fields' revealable paths go back
    across their VGE (`Value.VGE_m123D.revealableAlong_back_m590A`). -/
theorem EnvWrite.ffNorm_revealable_back_m590A {Δ : TyVarCtx} {Γh : BC.LftCtx} {A : BC.LftSet}
    {E E' : Env} {π : Path} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value} {φ : Bool}
    (hvge : Value.VGE_m123D D Δ Γh A (.tuple vs) (.tuple vs'))
    (hr : EnvRead E π (.adt T n false hd τs vs [] none φ))
    (hw : EnvWrite E π (.adt T n false hd τs vs' [] none φ) E') {e : PathElem}
    {R' : PathElems} (h : E'.RevealablePath (π ++ (e :: R'))) :
    E.RevealablePath (π ++ (e :: R')) := by
  have hnext : ∀ (e₁ : PathElem) (S : PathElems), π ≠ π ++ (e₁ :: S) := fun e₁ S he => by
    have := congrArg (fun π : Path => π.projs.length) he
    change π.projs.length = (π.projs ++ e₁ :: S).length at this
    simp only [List.length_append, List.length_cons] at this
    omega
  obtain ⟨x, v, hv, hrv⟩ := h
  have hrd' : Read v π.projs (.adt T n false hd τs vs' [] none φ) := by
    cases hw.read_written with
    | base hl₂ hr₂ =>
        have hl₃ : E'.lookup π.pos = some v := by
          change E'.bindings[π.pos]? = _ at hv
          simp [Env.lookup, hv]
        rw [hl₃] at hl₂
        cases hl₂
        exact hr₂
  change v.RevealableAlong (π.projs ++ e :: R') at hrv
  obtain ⟨hrvπ, hrvK⟩ := (Read.revealableAlong_append hrd' (e :: R')).mp hrv
  obtain ⟨x₀, v₀, hv₀, hrv₀⟩ := (hw.revealablePath_iff π hnext).mp ⟨x, v, hv, hrvπ⟩
  have hrd : Read v₀ π.projs (.adt T n false hd τs vs [] none φ) := by
    cases hr with
    | base hl₂ hr₂ =>
        have hl₃ : E.lookup π.pos = some v₀ := by
          change E.bindings[π.pos]? = _ at hv₀
          simp [Env.lookup, hv₀]
        rw [hl₃] at hl₂
        cases hl₂
        exact hr₂
  refine ⟨x₀, v₀, hv₀, ?_⟩
  change v₀.RevealableAlong (π.projs ++ e :: R')
  exact (Read.revealableAlong_append hrd (e :: R')).mpr ⟨hrv₀,
    Value.revealableAlong_adt_tuple_m590A.mpr (hvge.revealableAlong_back_m590A (e :: R')
      (Value.revealableAlong_adt_tuple_m590A.mp hrvK))⟩

/-! ## FKS v2, the variable payloads and the End-exit kit across the FF-NORM write -/

private theorem Env.fksHasType_of_toBC_m590A {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v v₀ : Value} {τ : BC.Ty} (he : v.toBC = v₀.toBC) (ht : HasType D Δ Γ₀ ∅ v₀ τ) :
    HasType D Δ Γ₀ ∅ v τ := by
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-- **`frozen_kill_steps` v2 across an FF-NORM write** (round m590A; the twin of
    `Env.FrozenKillStepsHeld2.slrWriteW_m561A`): a borrow strictly below the written fold is a borrow
    of the old fold's fields with the same header whose content typings transfer
    (`EnvWrite.ffNorm_mb_back_m590A`); its folds hiding a chain are kept
    (`EnvWrite.ffNorm_hidingChain_fwd_m590A`) and its live premise goes back (an IFNH position is
    revealable, `Env.InsideFoldedNotHiding.revealablePath`, and revealability goes back across the
    fields' VGE, `EnvWrite.ffNorm_revealable_back_m590A`); the others are at a kept position, with the
    same content or, for a borrow crossed by `π`, as `hcross` says. -/
theorem Env.FrozenKillStepsHeld2.ffNormWrite_m590A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {A : BC.LftSet} {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs vs' : List Value} {φ : Bool}
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω)
    (hh : Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) (.tuple vs) (.tuple vs'))
    (hvge : Value.VGE_m123D D Δ (Env.hctx Γ Ω) A (.tuple vs) (.tuple vs'))
    (hr : EnvRead Ω π (.adt T n false hd τs vs [] none φ))
    (hw : EnvWrite Ω π (.adt T n false hd τs vs' [] none φ) Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hnvπ : ¬ Ω.VisiblePath π) (hcurπ : ¬ Ω.OutsideCurFrame π)
    (hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ' : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p' : BC.Ty) (w w' : Value), EnvRead Ω q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) →
      π = q ++ (PathElem.deref :: P₂) →
      Write w P₂ (.adt T n false hd τs vs' [] none φ) w' →
        w'.toBC = w.toBC ∨ (¬ Env.FksSubject Γ Ω q α₀ ∧
          (¬ Ω.OutsideCurFrame q ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p')) ∨
        (¬ Ω.OutsideCurFrame q ∧ Ω.InsideFoldedHidingChain q α₀)) :
    Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hhid hanc
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) (fun q => by rw [hanc]) hu
  have hM := hf.main
  have hO := hf.outer
  have hnvb : ∀ T : PathElems, ¬ Ω.VisiblePath (π ++ T) := by
    rintro T ⟨x, v, hv, hvis⟩
    apply hnvπ
    refine ⟨x, v, hv, ?_⟩
    obtain ⟨hl, hrd⟩ := hr
    have hl' : Ω.lookup π.pos = some v := by
      change Ω.bindings[π.pos]? = _ at hv
      simp [Env.lookup, hv]
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    change v.VisibleAlong (π.projs ++ T) at hvis
    exact ((Read.visibleAlong_append hrd _).mp hvis).1
  have hout' : ∀ q, Ω'.OutsideCurFrame q → Ω.OutsideCurFrame q := fun q h => by
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hlen]
    exact h
  refine .of_parts (fun q ℓ' α₀ α τ0 τp w hx hnv hc hhc => ?_)
    (fun q ℓ' α₀ a' τ0 τp w ⟨hx, hnv, ho, hh', hha', hfz⟩ => ?_)
  · rcases EnvWrite.ffNorm_mb_back_m590A hh hr hw hx with ⟨e, R', rfl, w₀, hx₀, htr⟩ |
      ⟨hq, w₀, hx₀, hw₀⟩
    · have hc₀ := Env.wrapAt_subject (q' := π ++ (e :: R')) hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain (π ++ (e :: R')) α₀ := fun hi =>
        hhc (EnvWrite.ffNorm_hidingChain_fwd_m590A hh hr hw hch hi)
      have hα₀ : α₀ ∈ Ω.hidden.toFinset := by
        rcases hc₀ with h₀ | ⟨ho₀, -⟩
        · exact (Finset.mem_sdiff.mp h₀).1
        · exact absurd ho₀ hcurπ
      obtain ⟨h₁, h₂⟩ := hM _ ℓ' α₀ α τ0 τp w₀ hx₀ (hnvb _) hc₀ hhc₀
      rw [hK]
      refine ⟨fun hlp => (htr none τp).1 (h₁ (hlp.imp_right fun hl' => ?_)),
        fun hα => (htr (some α₀) τp).2 (h₂ hα)⟩
      rcases hl' with hi | hi | ⟨-, hr' | hr'⟩
      · exact .inr (.inr ⟨hα₀, .inl (EnvWrite.ffNorm_revealable_back_m590A hvge hr hw
          hi.revealablePath)⟩)
      · exact absurd hi Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨hα₀, .inl (EnvWrite.ffNorm_revealable_back_m590A hvge hr hw hr')⟩)
      · exact absurd hr' Env.not_revealablePathHeld_zero
    · obtain ⟨hpi, hph, hpn, hpr⟩ := Env.posKept_of_write hw q hq
      have hc₀ : Env.FksSubject Γ Ω q α₀ := Env.wrapAt_subject hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hph hi)
      obtain ⟨h₁, h₂⟩ := hM q ℓ' α₀ α τ0 τp w₀ hx₀ (hpi hnv) hc₀ hhc₀
      have he : w.toBC = w₀.toBC := by
        rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
        · rfl
        · rcases hcross q P₂ ℓ' α₀ α τ0 τp w₀ w hx₀ hπ hwr with he | ⟨hns, -⟩ | ⟨-, hic⟩
          · exact he
          · exact absurd hc₀ hns
          · exact absurd hic hhc₀
      rw [hK]
      refine ⟨fun hlp => Env.fksHasType_of_toBC_m590A he (h₁ (hlp.imp_right fun hl' => ?_)),
        fun hα => Env.fksHasType_of_toBC_m590A he (h₂ hα)⟩
      rcases hl' with hl' | hl' | ⟨hh'', hl' | hl'⟩
      · exact .inl (hpn α₀ hl')
      · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨by rwa [hhid] at hh'', .inl (hpr hl')⟩)
      · exact absurd hl' Env.not_revealablePathHeld_zero
  · rcases EnvWrite.ffNorm_mb_back_m590A hh hr hw hx with ⟨e, R', rfl, w₀, hx₀, htr⟩ |
      ⟨hq, w₀, hx₀, hw₀⟩
    · exact absurd (hout' _ ho) hcurπ
    · obtain ⟨hpi, -, -, -⟩ := Env.posKept_of_write hw q hq
      have hO₀ := hO q ℓ' α₀ a' τ0 τp w₀
        ⟨hx₀, hpi hnv, hout' q ho, by rwa [hhid] at hh', by rwa [hhid] at hha', hfz⟩
      rw [hK]
      rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
      · exact hO₀
      · rcases hcross q P₂ ℓ' α₀ (some a') τ0 τp w₀ w hx₀ hπ hwr with he | ⟨-, hcur | htr⟩ |
          ⟨hcur, -⟩
        · exact Env.fksHasType_of_toBC_m590A he hO₀
        · exact absurd (hout' q ho) hcur
        · exact htr _ (BC.Ctx.Le.kill_self _ _) hO₀
        · exact absurd (hout' q ho) hcur

/-- **The variable payloads across an FF-NORM write**: those below the written fold are payloads of
    the old fold's fields (the fields' interface keeps them), the others are kept, and no payload
    lies above the write position (no `var` on its path). -/
theorem EnvWrite.ffNorm_var_back_m590A {Δ : TyVarCtx} {Γh : BC.LftCtx} {E E' : Env} {π : Path}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
    {φ : Bool} (hh : Value.LeafRel_m531A D Δ Γh (.tuple vs) (.tuple vs'))
    (hr : EnvRead E π (.adt T n false hd τs vs [] none φ))
    (hw : EnvWrite E π (.adt T n false hd τs vs' [] none φ) E')
    (hvar : PathElem.var ∉ π.projs) {ρ : Path} {name : String} {w : Value}
    (hx : EnvRead E' ρ (.var name w)) : ∃ ρ', EnvRead E ρ' (.var name w) := by
  rcases hw.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u', -, hwu⟩
  · exact ⟨_, hx₀⟩
  · cases S with
    | nil => cases hn.det (.base rfl rfl)
    | cons e R' =>
        have hy := hh.var (e :: R') name w (Value.read_adt_tuple_m574B.mp hn)
        obtain ⟨p, P⟩ := π
        exact ⟨_, EnvRead.append hr (Value.read_adt_tuple_m574B.mpr hy)⟩
  · exfalso
    cases S with
    | nil => exact hSne rfl
    | cons e S =>
        have he := Write.var_head hwu
        subst he
        apply hvar
        have hp := congrArg Path.projs hS
        simp only [Path.append_projs] at hp
        rw [hp]
        simp

/-- **The End-exit kit across an FF-NORM write** (round m590A): a pinned borrow of the new fold is
    one of the old fold's fields, with the same content; the anchors of the fields are kept; a
    forget-flagged fold of the new fold is one of the old fold's, the new fold itself included (it
    has the old fold's flag and hidden lifetimes). -/
theorem Env.ExitKit.ffNormWrite_m590A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
    {φ : Bool} (hk : Env.ExitKit D Δ Γ Ω)
    (hh : Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) (.tuple vs) (.tuple vs'))
    (hr : EnvRead Ω π (.adt T n false hd τs vs [] none φ))
    (hw : EnvWrite Ω π (.adt T n false hd τs vs' [] none φ) Ω')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.ExitKit D Δ Γ Ω' := by
  have hpc := hk.pmbAnchorsHidden.envRead hr
  refine ⟨hk.pmbAnchorsHidden.envWrite hw hr (by rw [hK]) ?_ (fun _ hd => ?_),
    Env.PhiFoldExists.envWrite_reads hk.phiFoldExists hw ?_⟩
  · intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hq hα
    cases Q with
    | nil => cases hq.det (.base rfl rfl)
    | cons e Q =>
        obtain ⟨τ_c₀, hy₀⟩ := hh.pmb (e :: Q) ℓ α₀ β τ_p_0 τ_p τ_c u
          (Value.read_adt_tuple_m574B.mp hq)
        exact hpc (e :: Q) ℓ α₀ β τ_p_0 τ_p τ_c₀ u (Value.read_adt_tuple_m574B.mpr hy₀) hα
  · have ha := (hh.anchors (Env.hctx Γ Ω)).1
    simp only [Value.AnchorsDead] at hd ha ⊢
    exact ⟨hd.1, ha hd.2⟩
  · intro Q T' m cons hdr τs' vs'' ηs ζ hq
    cases Q with
    | nil =>
        cases hq.det (.base rfl rfl)
        exact hk.phiFoldExists hr
    | cons e Q =>
        have hy₀ := hh.phi (e :: Q) T' m cons hdr τs' vs'' ηs ζ (Value.read_adt_tuple_m574B.mp hq)
        cases hr with
        | base hl hrc =>
            exact hk.phiFoldExists (π := π ++ (e :: Q))
              (.base hl (hrc.append (Value.read_adt_tuple_m574B.mpr hy₀)))

/-- The pin paths of a fold entering a field are those of its fields as a tuple. -/
theorem Value.pinAlong_adt_tuple_m590A {T : String} {n : Nat} {c : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {e : PathElem} {R : PathElems} :
    (Value.adt T n c hd τs vs ηs ζ φ).PinAlong (e :: R) ↔ (Value.tuple vs).PinAlong (e :: R) := by
  cases e with
  | field i => exact Iff.rfl
  | deref | loan | bot | var | cycle | ifThenElse => exact Iff.rfl

/-- Nothing strictly below a folded value is visible. -/
theorem Value.not_visibleAlong_folded_m590A {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (e : PathElem) (R : PathElems) :
    ¬ (Value.adt T n false hd τs vs ηs ζ φ).VisibleAlong (e :: R) := fun h => by
  obtain ⟨d, hd', -⟩ := Value.visibleAlong_cons.mp h
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt] at hd'

/-- **`Env.ArlDeadRegionProtOn` across an FF-NORM write** (round m590A; the twin of
    `Env.ArlDeadRegionProtOn.of_write2_m453B`): the activated reserved loan is visible, so not below
    the written fold, and read back with its content possibly rewritten; the subject borrow is read
    back as in m453B, or — strictly below the written fold — as the old fold's borrow at the same
    position (the fields' interface), its pin path going back across the fields' VGE. -/
theorem Env.ArlDeadRegionProtOn.ffNormWrite_m590A {S : String → Prop} {K : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {Δ : TyVarCtx} {Γh : BC.LftCtx} {A : BC.LftSet} {T : String}
    {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value} {φ : Bool}
    (h : Env.ArlDeadRegionProtOn S K Ω)
    (hh : Value.LeafRel_m531A D Δ Γh (.tuple vs) (.tuple vs'))
    (hvge : Value.VGE_m123D D Δ Γh A (.tuple vs) (.tuple vs'))
    (hr : EnvRead Ω π (.adt T n false hd τs vs [] none φ))
    (hw : EnvWrite Ω π (.adt T n false hd τs vs' [] none φ) Ω')
    (hpaπ : ∀ v, Ω.lookup π.pos = some v → v.PinAlong π.projs)
    (hK : Env.hctx K Ω' = Env.hctx K Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hP : Env.prot K Ω' = Env.prot K Ω) : Env.ArlDeadRegionProtOn S K Ω' := by
  intro i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK hrM
    hpa hst hb hh'
  rw [hP]
  rw [hK] at hb
  rw [hhid] at hh'
  obtain ⟨hl, hwr, hΩ⟩ := hw
  rename_i root₀ out
  subst hΩ
  obtain ⟨⟨b₀, r₀⟩, hget₀, hr₀e⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root₀ at hr₀e
  subst hr₀e
  have hlen := Env.curFrame_bindings_length_update Ω π.pos out
  rw [hlen] at hi
  have hbind := Env.bindings_update Ω π.pos out hget₀
  rw [hbind] at hget
  by_cases hpos : i = π.pos
  · subst hpos
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₀).1] at hget
    simp only [Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    have hro : Read r₀ π.projs (.adt T n false hd τs vs [] none φ) := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    have hQ : ∀ U, Q ≠ π.projs ++ U := by
      intro U hU
      subst hU
      cases U with
      | nil =>
          rw [List.append_nil] at hrK
          cases Read.det hwr.readback hrK
      | cons e U =>
          exact Value.not_visibleAlong_folded_m590A e U
            ((Read.visibleAlong_append hwr.readback (e :: U)).mp hvis).2
    obtain ⟨rK, hrK₀, hrelK⟩ := hwr.read_back_nonext hro hQ hrK
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, rK = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ := by
      rcases hrelK with rfl | ⟨T', -, hwT, -⟩
      · exact ⟨c, rfl⟩
      · cases T' with
        | nil => cases Read.det hwT.readback (.base rfl rfl)
        | cons e T' => exact Write.cons_inv_activatedResLoan hwT
    subst hc₀
    have hvis₀ : r₀.VisibleAlong Q := (hwr.visibleAlong_nonext hQ).mp hvis
    by_cases hS : ∀ U, Q ++ .loan :: .loan :: R ≠ π.projs ++ U
    · obtain ⟨rM, hrM₀, hrelM⟩ := hwr.read_back_nonext hro hS hrM
      obtain ⟨w₀, rfl, -⟩ := Value.WrapRel.mutBorrow_back
        (show Value.WrapRel (.adt T n false hd τs vs' [] none φ) (.adt T n false hd τs vs [] none φ)
          rM (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) from
          hrelM.imp_right fun ⟨T', _, hwT, hrT⟩ => ⟨T', hwT, hrT⟩)
        (fun _ _ _ _ _ _ he => by cases he) rfl
      exact h π.pos x r₀ Q R a τ_p₁ τ_c₁ β τ_f c₀ ℓ α₀ α τ_p_0 τ_p w₀ b τ'_p τ'_c hi hget₀ hSx
        hvis₀ hrK₀ hrM₀ (hwr.pinAlong_back hpa hS) hst hb hh'
    · push Not at hS
      obtain ⟨U, hU⟩ := hS
      rw [hU] at hpa hrM
      cases U with
      | nil =>
          rw [List.append_nil] at hrM
          cases Read.det hwr.readback hrM
      | cons e U =>
          obtain ⟨m, hm, hmU⟩ := Read.split hrM
          obtain rfl := Read.det hm hwr.readback
          obtain ⟨w₀, hw₀, -⟩ := hh.mb (e :: U) ℓ α₀ (some α) τ_p_0 τ_p w
            (Value.read_adt_tuple_m574B.mp hmU)
          have hrM₀ : Read r₀ (π.projs ++ e :: U) (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w₀) :=
            hro.append (Value.read_adt_tuple_m574B.mpr hw₀)
          have hpaK : (Value.adt T n false hd τs vs [] none φ).PinAlong (e :: U) :=
            Value.pinAlong_adt_tuple_m590A.mpr (hvge.pinAlong_back_m590A (e :: U)
              (Value.pinAlong_adt_tuple_m590A.mp (hpa.append_left hwr.readback)))
          have hpa₀ : r₀.PinAlong (π.projs ++ e :: U) :=
            Value.PinAlong.append_read hpaK (hpaπ r₀ hl) hro
          rw [← hU] at hrM₀ hpa₀
          exact h π.pos x r₀ Q R a τ_p₁ τ_c₁ β τ_f c₀ ℓ α₀ α τ_p_0 τ_p w₀ b τ'_p τ'_c hi hget₀ hSx
            hvis₀ hrK₀ hrM₀ hpa₀ hst hb hh'
  · rw [List.getElem?_set_ne (Ne.symm hpos)] at hget
    exact h i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK
      hrM hpa hst hb hh'

/-! ## The facts of FF-NORM at the exit -/

/-- **FF-NORM at the exit keeps `sim_inv` with pins pending and the End-exit carries** (round
    m590A; the twin of `Env.ExitWrapVStepSlrW_m561A.facts`): the Reorg-Subtype
    (`Env.ExitFFNormStep_m590A.reorg`), the FKS-free core (`Env.RetargetFacts.updateCur`), FKS v2
    (`Env.FrozenKillStepsHeld2.ffNormWrite_m590A`, every crossed borrow classified by (CF)), the pin
    premises (`Env.EndPinPremises.foldedWrite`), the variable payloads, the End-exit kit, the
    dead-region protection, the outer frames untouched. -/
theorem Env.ExitFFNormStep_m590A.facts {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitFFNormStep_m590A D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧ Env.EndPinPremises D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
      ∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨i, x, root, out, W, T, n, αs, θ₀, τs, vs, vs', φ, hget, hi, hQ, hnvW, hrK, hwK, htup,
    hlr, -, -, -, -, hcf, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hto' : out.toBC = root.toBC :=
    hwK.toBC_congr hrK (by simp [Value.toBC])
  have hresK : (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ).ResKept
      (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) := fun r hr' => by
    have h' := htup.resKept r (by simpa [Value.resFalseLoans] using hr')
    simpa [Value.resFalseLoans] using h'
  have hres : root.ResKept out := Write.resKept_of_kept hwK hrK hresK
  have hcore := (Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hi hb hh hto'
    hres).simInvariantCore hinv.toCore
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hi
  have hEr : EnvRead Ω ⟨i, W⟩ (.adt T n false (some (αs, θ₀)) τs vs [] none φ) := .base hl hrK
  have hew : EnvWrite Ω ⟨i, W⟩ (.adt T n false (some (αs, θ₀)) τs vs' [] none φ)
      (Ω.update i out) := .base hl hwK rfl
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hh]) fun q => by rw [ha]
  have hP' : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [ha]
  have hnvπ : ¬ Ω.VisiblePath ⟨i, W⟩ := by
    rintro ⟨x', v, hv, hvis⟩
    change Ω.bindings[i]? = _ at hv
    rw [hget] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
    exact hnvW hvis
  have hcurπ : ¬ Ω.OutsideCurFrame ⟨i, W⟩ := by
    unfold Env.OutsideCurFrame
    exact Nat.not_le.mpr hi
  have hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime)
      (α' : Option Lifetime) (τ0 τp : BC.Ty) (w w' : Value),
      EnvRead Ω q (.mutBorrow ℓ' α₀' α' τ0 τp w) →
      (⟨i, W⟩ : Path) = q ++ (PathElem.deref :: P₂) →
      Write w P₂ (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) w' →
        w'.toBC = w.toBC ∨ (¬ Env.FksSubject Γ Ω q α₀' ∧
          (¬ Ω.OutsideCurFrame q ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τp)) ∨
        (¬ Ω.OutsideCurFrame q ∧ Ω.InsideFoldedHidingChain q α₀') := by
    intro q P₂ ℓ' α₀' α' τ0 τp w w' hxq hq _
    have hqcur : ¬ Ω.OutsideCurFrame q := by
      unfold Env.OutsideCurFrame
      rw [show q.pos = i from (congrArg Path.pos hq).symm]
      omega
    rcases hcf.cross_m350B hq (List.cons_ne_nil _ _) hxq hqcur with ⟨h₁, h₂⟩ | hic
    · exact .inr (.inl ⟨h₁, .inl h₂⟩)
    · exact .inr (.inr ⟨hqcur, hic⟩)
  have hres₁ := hinv.frozenKillSteps2.real.ffNormWrite_m590A hlr htup hEr hew hh ha hnvπ hcurπ
    hcross
  refine ⟨hr, hcore.toPending hres₁.1.v1 (.ofReal hres₁), hpre.foldedWrite hget hrK hwK hh ha,
    Env.toBC_update_of_toBC hl hto', Call.FrameTransport.of_outFrames_eq hout, hh, ha,
    fun hx => EnvWrite.ffNorm_var_back_m590A hlr hEr hew hQ.var_bot_not_mem.1 hx,
    fun hk => hk.ffNormWrite_m590A hlr hEr hew hK,
    fun S hS => hS.ffNormWrite_m590A hlr htup hEr hew
      (fun v hv => by
        rw [hl] at hv
        cases hv
        exact Value.FoldedSpineAlong.pinAlong W hQ) hK hh hP',
    fun L Φ _ => Call.Env.KillCarry.of_outFrames_eq hout (fun a h => by rwa [hh] at h)
      (fun p hp => by rwa [ha])
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rwa [hh]))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rwa [hh] at h')⟩)),
    fun L Φ hP3 => hP3.update_cur_m453B hget hi⟩

/-! ## The NUNFOLD half -/

/-- **A write at the end of a loan spine keeps the spine** (round m590A; `Value.LoanSpineAlong.write_m574B`
    restated below `ExitLive`). -/
theorem Value.LoanSpineAlong.write_m590A {act : Bool} {v x v' : Value} {P : PathElems}
    (hw : Write v P x v') : v.LoanSpineAlong act P → v'.LoanSpineAlong act P := by
  induction hw with
  | base hP _ =>
      subst hP
      exact fun _ => trivial
  | var hv hP _ _ _ | cyclicMutBorrow hv hP _ _ _ | pinnedMutBorrow hv hP _ _ _
  | virtualMutLoan hv hP _ _ _ | bot hv hP _ _ _ | deadMutBorrow hv hP _ _ _
  | deadShrBorrow hv hP _ _ _ | cyclicResLoan hv hP _ _ _ =>
      subst hv hP
      intro h
      simp [Value.LoanSpineAlong] at h
  | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih | fakeMutLoan hv hP hout _ ih
  | shrLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih =>
      subst hv hP hout
      intro h
      simp only [Value.LoanSpineAlong] at h ⊢
      exact ih h
  | activatedResBorrow hv hP hout _ ih | activatedResLoan hv hP hout _ ih =>
      subst hv hP hout
      intro h
      simp only [Value.LoanSpineAlong] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | @resLoan v₀ v_n out v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hP hout _ ih =>
      subst hv hP hout
      intro h
      cases res with
      | true =>
          simp only [Value.LoanSpineAlong] at h ⊢
          exact ih h
      | false => simp [Value.LoanSpineAlong] at h
  | @fieldTuple v₀ v_n out v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      subst hv hP hout
      intro h
      simp only [Value.LoanSpineAlong] at h ⊢
      obtain ⟨c, hc, hcs⟩ := h
      rw [hi] at hc
      cases hc
      have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨v_i', by simp [List.getElem?_set_self hlt], ih hcs⟩
  | @fieldAdt v₀ v_n out υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      subst hv hP hout
      intro h
      cases cons with
      | true =>
          simp only [Value.LoanSpineAlong] at h ⊢
          obtain ⟨c, hc, hcs⟩ := h
          rw [hf] at hc
          cases hc
          have hlt : f < υs.length := (List.getElem?_eq_some_iff.mp hf).1
          exact ⟨υ', by simp [List.getElem?_set_self hlt], ih hcs⟩
      | false => simp [Value.LoanSpineAlong] at h
  | @fieldVariants v₀ v_n out υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      subst hv hP hout
      intro h
      simp only [Value.LoanSpineAlong] at h ⊢
      obtain ⟨c, hc, hcs⟩ := h
      rw [hf] at hc
      cases hc
      have hlt : f < υs.length := (List.getElem?_eq_some_iff.mp hf).1
      exact ⟨υ', by simp [List.getElem?_set_self hlt], ih hcs⟩

/-- **(CF) at the written position survives the write** (round m590A): a borrow strictly above the
    written position is one of the source with the same header (the write passes through it), and
    the folds hiding its chain are kept (`Env.posKept_of_write`). -/
theorem Env.CrossNonSubj_m230I.write_self_m590A {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {nt : Value} (h : Env.CrossNonSubj_m230I Γ Ω π) (hw : EnvWrite Ω π nt Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors) :
    Env.CrossNonSubj_m230I Γ Ω' π := by
  intro q S ℓ β₀ β' σ_0 σ u₀ hπ hS hx
  obtain ⟨-, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hhid hanc
  have hlenπ : π.projs.length = q.projs.length + S.length := by
    rw [hπ, Path.append_projs, List.length_append]
  have hSl : 0 < S.length := List.length_pos_of_ne_nil hS
  have hq : ∀ (e : PathElem) (S' : PathElems), q ≠ π ++ (e :: S') := fun e S' he => by
    have := congrArg (fun π : Path => π.projs.length) he
    simp only [Path.append_projs, List.length_append, List.length_cons] at this
    omega
  obtain ⟨-, hph, -, -⟩ := Env.posKept_of_write hw q hq
  have hx₀ : ∃ w₀, EnvRead Ω q (.mutBorrow ℓ β₀ β' σ_0 σ w₀) := by
    rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S', rfl, -⟩ | ⟨S', hS', hne, o, ho, hwo⟩
    · exact ⟨u₀, hx₀⟩
    · exfalso
      have := congrArg (fun π : Path => π.projs.length) hπ
      simp only [Path.append_projs, List.length_append] at this
      omega
    · cases S' with
      | nil => exact absurd rfl hne
      | cons e S'' =>
          obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwo
          exact ⟨w₀, ho⟩
  obtain ⟨w₀, hw₀⟩ := hx₀
  have h0 := h q S ℓ β₀ β' σ_0 σ w₀ hπ hS hw₀
  refine ⟨fun hβ hβp => Env.InsideFoldedHidingChain.transport (fun η hη => (hch β₀) ▸ hη) hph
      (h0.1 (by rwa [hhid] at hβ) (by rwa [hP'] at hβp)),
    fun a ha hβ hβp => Env.InsideFoldedHidingChain.transport (fun η hη => (hch a) ▸ hη) hph
      (h0.2 a ha (by rwa [hhid] at hβ) (by rwa [hP'] at hβp))⟩

/-- **The fresh kill-steps of a NUNFOLD** (round m590A): the borrows below the unfolded node are
    the folded node's (same children, `Env.fksFresh_sameChildren_m335A`); a borrow crossed strictly
    above it, below its container, with a hidden unprotected initial lifetime lies inside a fold
    hiding its chain ((CF) at the written position, kept by the write), so it is no subject, and it
    is in the current frame. -/
theorem Env.NestedUnfoldStep_m468A.fksFresh_m590A {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.NestedUnfoldStep_m468A D Δ Γ i Ω Ω') : Env.FksFresh D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨-, -, -, -, -, -, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
    T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, hcur, hcf, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hr : Read root (Q ++ .field k :: P) (.adt T₁ n₁ false (some h₁) τs₁ vs₁ [] none φ₁) :=
    hrK.append (.fieldAdt rfl hget' rfl hrc)
  have hw : Write root (Q ++ .field k :: P) (.adt T₁ n₁ true none τs₁ vs₁ [] none false) out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  have hwE : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.adt T₁ n₁ true none τs₁ vs₁ [] none false)
      (Ω.update i out) := .base hl hw rfl
  obtain ⟨-, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hwE hh ha
  refine Env.fksFresh_sameChildren_m335A hget hrK (by simp [Value.IsContentContainer]) hr hw
    (fun e => Value.childAt_adt_any_m468A e) (fun _ _ _ _ _ _ he => by cases he) ?_
  intro q ℓ β₀ β' σ_0 σ u S S' hqpos hSne hproj _ _ hex
  have hcurq : ¬ (Ω.update i out).OutsideCurFrame q := by
    unfold Env.OutsideCurFrame
    rw [Env.curFrame_bindings_length_update, hqpos]
    omega
  have hqπ : (⟨i, Q ++ .field k :: P⟩ : Path) = q ++ S := by
    obtain ⟨qp, qs⟩ := q
    simp only at hqpos hproj
    subst hqpos
    simp only [hproj]
    rfl
  have hq : ∀ (e : PathElem) (S₂ : PathElems), q ≠ (⟨i, Q ++ .field k :: P⟩ : Path) ++ (e :: S₂) :=
    fun e S₂ he => by
      have h1 := congrArg (fun π : Path => π.projs.length) he
      have h2 := congrArg (fun π : Path => π.projs.length) hqπ
      have hSl : 0 < S.length := List.length_pos_of_ne_nil hSne
      simp only [Path.append_projs, List.length_append, List.length_cons] at h1 h2
      omega
  obtain ⟨-, hph, -, -⟩ := Env.posKept_of_write hwE q hq
  refine ⟨fun _ hsub hnhc => ?_, fun _ _ _ ho _ _ => absurd ho hcurq⟩
  exfalso
  rcases hsub with hs | ⟨ho, -⟩
  · obtain ⟨u₀, hu₀⟩ := hex
    rw [hh, hP'] at hs
    obtain ⟨hβ, hβp⟩ := Finset.mem_sdiff.mp hs
    exact hnhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch β₀) ▸ hη) hph
      ((hcf q S ℓ β₀ β' σ_0 σ u₀ hqπ hSne hu₀).1 (List.mem_toFinset.mp hβ) hβp))
  · exact hcurq ho

/-- **A NUNFOLD lowers the folded ADT nodes** (round m590A; one fold becomes a constructed value,
    the children kept). -/
theorem Env.NestedUnfoldStep_m468A.foldCount_lt_m590A {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.NestedUnfoldStep_m468A D Δ Γ i Ω Ω') :
    Ω'.foldCount_m533B < Ω.foldCount_m533B := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
    T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hr : Read root (Q ++ .field k :: P) (.adt T₁ n₁ false (some h₁) τs₁ vs₁ [] none φ₁) :=
    hrK.append (.fieldAdt rfl hget' rfl hrc)
  have hw : Write root (Q ++ .field k :: P) (.adt T₁ n₁ true none τs₁ vs₁ [] none false) out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  have h1 := Write.foldCount_add_m533B hw hr
  have h2 := Env.foldCount_update_add_m533B hget out
  simp only [Value.foldCount_m533B, Bool.false_eq_true, if_false, if_true] at h1
  omega

/-- **The decomposition of FF-NORM then NUNFOLD** (round m590A): the FF-NORM step, then one cascade
    step (kind 10) with its fresh kill-steps, which lowers the folded ADT nodes. -/
theorem Env.ExitFFNUnfold_m590A.decomp {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₂ : Env}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitFFNUnfold_m590A D Δ Γ Ω Ω₂) :
    ∃ Ω₁, Env.ExitFFNormStep_m590A D Δ Γ Ω Ω₁ ∧ Env.ExitCascadeStep D Δ Γ Ω₁ Ω₂ ∧
      Env.FksFresh D Δ Γ Ω₁ Ω₂ ∧ Ω₂.foldCount_m533B < Ω₁.foldCount_m533B := by
  obtain ⟨Ω₁, i, hFN, hNU⟩ := h
  obtain ⟨-, hinv₁, -⟩ := hFN.facts hinv hpre
  exact ⟨Ω₁, hFN, ⟨i, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hNU)))))))))⟩,
    hNU.fksFresh_m590A hinv₁.toCore, hNU.foldCount_lt_m590A⟩

/-! ## The outcome exists at every nested struct reached through live reservations -/

/-- **FF-NORM then NUNFOLD exists** (round m590A) at a one-constructor existential-free nested fold
    `K` read along a loan spine `R` (through live reservations) of the field `k₀` of an unanchored
    current-frame fold `K₀` on a folded spine, given (CF) at `K`'s position: `K` is FF-NORMed
    (`Value.ffNorm_m574B` at its own index), then unfolded (kind 10) — the parent re-checks along
    `R` because the unfolded `K'` is below the folded one at every index
    (`Value.unfold_toBC_sub_ff_m482I`, `BC.SubtypeTF.replaceIn_le`). -/
theorem Env.exitFFNUnfold_exists_m590A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q₀ R : PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK₀ : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hR : vs₀[k₀].LoanSpineAlong false R)
    (hrN : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hT : D.HasTypeDecl T T_d) (h1 : T_d.constructors.length = 1) (h0 : T_d.ctorExists 0 = [])
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q₀ ++ .field k₀ :: R⟩) :
    ∃ Ω₂, Env.ExitFFNUnfold_m590A D Δ Γ Ω Ω₂ := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hget' : vs₀[k₀]? = some vs₀[k₀] := List.getElem?_eq_getElem hk₀
  have hQ : root.FoldedSpineAlong (Q₀ ++ .field k₀ :: R) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK₀).mpr ⟨hQ₀, by
      simp only [Value.FoldedSpineAlong]
      exact ⟨vs₀[k₀], hget', Value.LoanSpineAlong.foldedSpine R hR⟩⟩
  have hrN' : Read root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hrK₀.append (.fieldAdt rfl hget' rfl hrN)
  have hwfK := Value.WellFormed.read_at_spine hrN' (hwf.bindingsWf _ hmem) hQ
  /- the constructor is the only one and has no existential: `n = 0`, `ηs = []` -/
  obtain ⟨rfl, rfl⟩ : n = 0 ∧ ηs = [] := by
    have hwfK' := hwfK
    obtain ⟨T_d', hT', -, -, -, hn, -, hc2, -, -, -, -, -⟩ := hwfK'
    cases hT.unique hT'
    have hn0 : n = 0 := by omega
    subst hn0
    have hlen := (hc2 rfl).1
    rw [h0] at hlen
    exact ⟨rfl, List.eq_nil_of_length_eq_zero hlen⟩
  have hHL : ∀ k (hk : k < vs.length), vs[k].HiddenLive (Env.hctx Γ Ω) := fun k hk η hη => by
    have hEk : EnvRead Ω ⟨i, (Q₀ ++ .field k₀ :: R) ++ [.field k]⟩ vs[k] :=
      .base hl (hrN'.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
    exact (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEk.hidden_subset η hη))
  obtain ⟨vs', htup, hsub, -, hloc, hwfK', -, hrider⟩ := Value.ffNorm_m574B hD hwfK hHL
  have hwfT : (Value.tuple vs).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root (Q₀ ++ .field k₀ :: R)) :=
    Values.WellFormed.of_getElem fun j hj => (hwfK.foldedField hj).1
  have hlr := Value.VGE_m123D.leafRel_m531A hD htup hwfT
  /- FF-NORM of `K`, through explicit writes (field, then parent) -/
  obtain ⟨f₁, hwP₁⟩ := read_write_exists hrN (.adt T 0 false (some (αs, θ)) τs vs' [] none φ)
  obtain ⟨out₁, hwK₁⟩ := read_write_exists hrK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₁) ηs₀ none φ₀)
  have hwAll₁ : Write root (Q₀ ++ .field k₀ :: R) (.adt T 0 false (some (αs, θ)) τs vs' [] none φ)
      out₁ := Write.append hrK₀ (.fieldAdt rfl hget' rfl rfl hwP₁) hwK₁
  have hnv : ¬ root.VisibleAlong (Q₀ ++ .field k₀ :: R) := fun hv =>
    Value.not_visibleAlong_folded_m590A (.field k₀) R ((Read.visibleAlong_append hrK₀ _).mp hv).2
  have hFN : Env.ExitFFNormStep_m590A D Δ Γ Ω (Ω.update i out₁) :=
    ⟨i, x, root, out₁, Q₀ ++ .field k₀ :: R, T, 0, αs, θ, τs, vs, vs', φ, hget, hcur, hQ, hnv, hrN',
      hwAll₁, htup, hlr, hsub, hloc, hwfK', hrider, hcf, rfl⟩
  /- the state after FF-NORM -/
  obtain ⟨-, hwf₁, -, -, -, -, hhid₁, hanc₁⟩ :=
    hFN.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  have hΘ : Env.hctx Γ (Ω.update i out₁) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hhid₁]) fun p => by rw [hanc₁]
  have hcur₁ : i < (Ω.update i out₁).curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_update]
    exact hcur
  have hget₁ : (Ω.update i out₁).bindings[i]? = some (.named x, out₁) := by
    rw [Env.bindings_update Ω i out₁ hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hmem₁ : (BC.Binder.named x, out₁) ∈ (Ω.update i out₁).bindings := List.mem_of_getElem? hget₁
  have hQ₀₁ : out₁.FoldedSpineAlong Q₀ :=
    (Value.FoldedSpineAlong.writeAt_iff_m18 hrK₀ hwK₁).mpr hQ₀
  have hk₀₁ : k₀ < (vs₀.set k₀ f₁).length := by simpa using hk₀
  have hf₁ : (vs₀.set k₀ f₁)[k₀] = f₁ := by simp
  have hR₁ : (vs₀.set k₀ f₁)[k₀].LoanSpineAlong false R := by
    rw [hf₁]
    exact Value.LoanSpineAlong.write_m590A hwP₁ hR
  have hrN₁ : Read (vs₀.set k₀ f₁)[k₀] R (.adt T 0 false (some (αs, θ)) τs vs' [] none φ) := by
    rw [hf₁]
    exact hwP₁.readback
  have hwfK₀₁ := Value.WellFormed.read_at_spine hwK₁.readback (hwf₁.bindingsWf _ hmem₁) hQ₀₁
  obtain ⟨hwff, hfty⟩ := hwfK₀₁.foldedField hk₀₁
  have hwfN₁ := Value.WellFormed.read_at_spine hrN₁ hwff (Value.LoanSpineAlong.foldedSpine R hR₁)
  have hloc₁ : (Value.adt T 0 false (some (αs, θ)) τs vs' [] none φ).FoldedFieldsLocal D Δ
      (Env.hctx Γ (Ω.update i out₁)) := by
    rw [hΘ]
    exact hloc
  /- NUNFOLD of `K'` -/
  obtain ⟨f₂, hwP₂⟩ := read_write_exists hrN₁ (.adt T 0 true none τs vs' [] none false)
  obtain ⟨out₂, hwK₂⟩ := read_write_exists hwK₁.readback
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ ((vs₀.set k₀ f₁).set k₀ f₂) ηs₀ none φ₀)
  have hwfU := Value.WellFormed.unfoldNode hD hwfN₁
  have hle : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ (Ω.update i out₁)) Α f₂.toBC
      (vs₀.set k₀ f₁)[k₀].toBC := by
    intro Α
    have hrep := Write.toBC_replaceIn R hR₁ hrN₁ hwP₂
    refine BC.SubtypeTF.replaceIn_le hrep (hwff.weak hD).toBCWF (fun Α' => ?_)
    exact BC.Subtype.toTransFree hD (hwfU.weak hD).toBCWF
      (Value.unfold_toBC_sub_ff_m482I hT h0 hwfN₁ hloc₁ Α')
  have hcf₁ : Env.CrossNonSubj_m230I Γ (Ω.update i out₁) ⟨i, Q₀ ++ .field k₀ :: R⟩ :=
    hcf.write_self_m590A (.base hl hwAll₁ rfl) hhid₁ hanc₁
  refine ⟨_, Ω.update i out₁, i, hFN, ⟨x, out₁, out₂, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀.set k₀ f₁, ηs₀,
    none, φ₀, k₀, hk₀₁, R, T, 0, (αs, θ), τs, vs', φ, T_d, f₂, hget₁, hQ₀₁, hwK₁.readback, hwK₂,
    hwfK₀₁, hR₁, hrN₁, hwP₂, hT, h0, fun h => absurd h (Nat.not_le.mpr hcur₁), ?_, hcur₁, hcf₁,
    rfl⟩⟩
  intro T_d' hT' hk'
  have hty := (hfty T_d' hT' hk').2
  simp only [HasType] at hty
  exact .trans (hle _).toSubtype hty

end BorrowCheck.LLBCA

end
