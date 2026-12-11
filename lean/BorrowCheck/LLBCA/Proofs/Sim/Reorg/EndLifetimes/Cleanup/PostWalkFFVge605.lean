module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGECore531
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCovKit471
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkFFDef605

/-!
# FF-NORM in the post-phase walk: paths and counts across the fields' VGE (round m605B)

`reports/bc3-wB-m605.md`. Value-level facts of the guided erasure `Value.VGE_m123D` that the readers of
the walk's FF-NORM kind (`Env.PostWalkStepFF_m605B`) need, backwards (a position of the target is one of
the source): pin paths, revealable paths (round m590A's, restated here below the walk's readers),
pinnability (the blockers go forwards), IFR positions (a fold of the target is the source's, read in a
`refl` region), visible positions (visible in the source, or IFR below an in-place unfolded fold), and
the fourth component of the walk measure (`Value.ffCount_m605B`) does not rise.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## Node heads -/

/-- A pin step of a node with a pin-spine head is its child step (copy of round m590A's). -/
theorem Value.pinChildAt_of_head_m605B {v c : Value} {e : PathElem}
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
  | tuple | mutBorrow | fakeMutLoan | shrLoan | box | adt | variants | ifThenElse
  | activatedResBorrow | activatedResLoan =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          revert hc
          simp [Value.pinChildAt, Value.childAt]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | bot
  | fnPtr => simp [Value.pinSpineHead] at hh

/-- Proof-only (round m605B; round m590A's `Value.revealHead_m590A`): the heads a revealable path goes
    through. -/
def Value.revealHead_m605B : Value → Bool
  | .tuple .. | .mutBorrow .. | .fakeMutLoan .. | .shrLoan .. | .box .. | .adt .. | .variants ..
  | .ifThenElse .. | .activatedResBorrow .. => true
  | .resLoan res .. => res
  | _ => false

/-- A revealable step is a child step of a node with a revealable head. -/
theorem Value.revealHead_of_revealableChildAt_m605B {v c : Value} {e : PathElem}
    (h : v.revealableChildAt e = some c) : v.revealHead_m605B = true ∧ v.childAt e = some c := by
  refine ⟨?_, Value.childAt_of_revealableChildAt h⟩
  cases v with
  | resLoan res =>
      cases res with
      | true => rfl
      | false =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.revealableChildAt, Value.upToFoldedChildAt] at h
  | tuple | mutBorrow | fakeMutLoan | shrLoan | box | adt | variants | ifThenElse
  | activatedResBorrow => rfl
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | bot
  | fnPtr | activatedResLoan =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.revealableChildAt, Value.upToFoldedChildAt] at h

/-- A child step of a node with a revealable head is a revealable step. -/
theorem Value.revealableChildAt_of_head_m605B {v c : Value} {e : PathElem}
    (hh : v.revealHead_m605B = true) (hc : v.childAt e = some c) :
    v.revealableChildAt e = some c := by
  cases v with
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              revert hc
              simp [Value.revealableChildAt, Value.upToFoldedChildAt, Value.childAt]
      | false => simp [Value.revealHead_m605B] at hh
  | tuple | mutBorrow | fakeMutLoan | shrLoan | box | adt | variants | ifThenElse
  | activatedResBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          revert hc
          simp [Value.revealableChildAt, Value.upToFoldedChildAt, Value.childAt]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | bot
  | fnPtr | activatedResLoan => simp [Value.revealHead_m605B] at hh

/-- Proof-only (round m605B): the heads a visible path goes through (`Value.visibleChildAt`). -/
def Value.visHead_m605B : Value → Bool
  | .tuple .. | .mutBorrow .. | .fakeMutLoan .. | .shrLoan .. | .box .. | .ifThenElse .. => true
  | .resLoan res .. => res
  | .adt _ _ cons .. => cons
  | .variants _ n _ _ V => decide (n < V.length)
  | _ => false

/-- A visible step is a child step of a node with a visible head. -/
theorem Value.visHead_of_visibleChildAt_m605B {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : v.visHead_m605B = true ∧ v.childAt e = some c := by
  cases v with
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              revert h
              simp [Value.visibleChildAt, Value.childAt, Value.visHead_m605B]
      | false =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              revert h
              simp [Value.visibleChildAt, Value.childAt, Value.visHead_m605B]
      | false =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · revert h
            simp [Value.visibleChildAt, Value.childAt, Value.visHead_m605B, hn]
          · simp [Value.visibleChildAt, hn] at h
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.visibleChildAt] at h
  | tuple | mutBorrow | fakeMutLoan | shrLoan | box | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          revert h
          simp [Value.visibleChildAt, Value.childAt, Value.visHead_m605B]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | bot
  | fnPtr | activatedResLoan | activatedResBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.visibleChildAt] at h

/-- A child step of a node with a visible head is a visible step. -/
theorem Value.visibleChildAt_of_head_m605B {v c : Value} {e : PathElem}
    (hh : v.visHead_m605B = true) (hc : v.childAt e = some c) : v.visibleChildAt e = some c := by
  cases v with
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              revert hc
              simp [Value.visibleChildAt, Value.childAt]
      | false => simp [Value.visHead_m605B] at hh
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              revert hc
              simp [Value.visibleChildAt, Value.childAt]
      | false => simp [Value.visHead_m605B] at hh
  | variants T n τs vs V =>
      have hn : n < V.length := by simpa [Value.visHead_m605B] using hh
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          revert hc
          simp [Value.visibleChildAt, Value.childAt, hn]
  | tuple | mutBorrow | fakeMutLoan | shrLoan | box | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          revert hc
          simp [Value.visibleChildAt, Value.childAt]
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | bot
  | fnPtr | activatedResLoan | activatedResBorrow => simp [Value.visHead_m605B] at hh

/-- A visible step is a revealable step. -/
theorem Value.revealableChildAt_of_visibleChildAt_m605B {v c : Value} {e : PathElem}
    (h : v.visibleChildAt e = some c) : v.revealableChildAt e = some c := by
  have hv : v.VisibleAlong [e] := Value.visibleAlong_cons.mpr ⟨c, h, Value.visibleAlong_nil c⟩
  obtain ⟨c', hc', -⟩ := Value.revealableAlong_cons.mp hv.revealable_m471B
  have h1 := Value.childAt_of_revealableChildAt hc'
  have h2 := (Value.visHead_of_visibleChildAt_m605B h).2
  rw [h2] at h1
  cases h1
  exact hc'

/-- Merge m638: a snapshot erasure of a set of variants keeps the number of variants. -/
theorem _root_.BorrowCheck.BC.SnapErasure.variants_length_m638 {Γ : BC.LftCtx} {F : BC.LftSet}
    {T : String} {τs τs' : List BC.Ty} {V V' : List (Option (List BC.Ty))}
    (h : BC.SnapErasure D Γ F (.variants T τs V) (.variants T τs' V')) : V.length = V'.length := by
  cases h with
  | variants hlen => exact hlen
  | refl => rfl

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-! ## Heads across a VGE, backwards -/

theorem pinSpineHead_back_m605B {A : BC.LftSet} {x x' : Value}
    (h : Value.VGE_m123D D Δ Γ A x x') (hs : x'.pinSpineHead = true) : x.pinSpineHead = true := by
  cases h with
  | refl | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan | ifThenElse
  | cons | unfold | variants => exact hs

theorem revealHead_back_m605B {A : BC.LftSet} {x x' : Value}
    (h : Value.VGE_m123D D Δ Γ A x x') (hs : x'.revealHead_m605B = true) :
    x.revealHead_m605B = true := by
  cases h with
  | refl | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan | ifThenElse
  | cons | unfold | variants => exact hs

/-- **A visible head goes back across a VGE, except at an in-place unfold** (whose source is a fold
    hiding nothing). -/
theorem visHead_back_m605B {A : BC.LftSet} {x x' : Value}
    (h : Value.VGE_m123D D Δ Γ A x x') (hs : x'.visHead_m605B = true) :
    x.visHead_m605B = true ∨ ∃ (T : String) (n : Nat) (hd : AdtHeader) (τs : List BC.Ty)
      (vs : List Value) (ζ : Option Lifetime) (φ : Bool), x = .adt T n false (some hd) τs vs [] ζ φ := by
  cases h with
  | unfold => exact .inr ⟨_, _, _, _, _, _, _, rfl⟩
  | refl | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan | ifThenElse
  | cons => exact .inl hs
  | variants _ _ hte =>
      obtain ⟨X, hX⟩ := hte
      have hlenV := BC.SnapErasure.variants_length_m638 hX
      left
      simp only [Value.visHead_m605B, decide_eq_true_eq] at hs ⊢
      omega

/-! ## Paths across a VGE, backwards -/

/-- **A pin path of the target is one of the source** (copy of round m590A's). -/
theorem pinAlong_back_m605B : ∀ (P : PathElems) {A : BC.LftSet} {v v' : Value},
    Value.VGE_m123D D Δ Γ A v v' → v'.PinAlong P → v.PinAlong P
  | [], _, _, _, _, _ => trivial
  | e :: P, _, v, v', h, hp => by
      obtain ⟨c', hc', hpc⟩ := Value.pinAlong_cons.mp hp
      rcases h.childRel e with ⟨-, hn⟩ | ⟨A₁, x, x₁, hx, hx₁, hv⟩
      · rw [Value.pinChildAt_childAt hc'] at hn
        cases hn
      · rw [Value.pinChildAt_childAt hc'] at hx₁
        cases hx₁
        exact Value.pinAlong_cons.mpr ⟨x, Value.pinChildAt_of_head_m605B
          (h.pinSpineHead_back_m605B (Value.pinSpineHead_of_pinChildAt hc')) hx,
          pinAlong_back_m605B P hv hpc⟩

/-- **A revealable path of the target is one of the source** (copy of round m590A's). -/
theorem revealableAlong_back_m605B : ∀ (P : PathElems) {A : BC.LftSet} {v v' : Value},
    Value.VGE_m123D D Δ Γ A v v' → v'.RevealableAlong P → v.RevealableAlong P
  | [], _, v, _, _, _ => Value.revealableAlong_nil v
  | e :: P, _, v, v', h, hp => by
      obtain ⟨c', hc', hpc⟩ := Value.revealableAlong_cons.mp hp
      obtain ⟨hh', hch'⟩ := Value.revealHead_of_revealableChildAt_m605B hc'
      rcases h.childRel e with ⟨-, hn⟩ | ⟨A₁, x, x₁, hx, hx₁, hv⟩
      · rw [hch'] at hn
        cases hn
      · rw [hch'] at hx₁
        cases hx₁
        exact Value.revealableAlong_cons.mpr ⟨x, Value.revealableChildAt_of_head_m605B
          (h.revealHead_back_m605B hh') hx, revealableAlong_back_m605B P hv hpc⟩

/-- A VGE keeps the blockers of pinning, forwards (copy of round m590A's). -/
theorem pinBlocks_fwd_m605B {A : BC.LftSet} {x x' : Value} {H : Lifetime → Prop}
    (h : Value.VGE_m123D D Δ Γ A x x') (hb : x.PinBlocks H) : x'.PinBlocks H := by
  cases h with
  | @resLoan A res ℓ α₀ β₀ α β τ_p τ_f w w' vis τs τs' _ _ _ _ _ _ _ =>
      cases res with
      | true => exact hb
      | false => exact hb
  | refl | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan | ifThenElse | cons
  | unfold | variants => exact hb

/-- **A pinnable path of the target is one of the source**: a blocker of the source on the path is
    one of the target at the same position (`pinBlocks_fwd_m605B`, `read_fwd`). -/
theorem pinnableAlong_back_m605B {A : BC.LftSet} {v v' : Value} {H : Lifetime → Prop}
    {P : PathElems} (h : Value.VGE_m123D D Δ Γ A v v') (hp : v'.PinnableAlong H P) :
    v.PinnableAlong H P := by
  intro P₁ e P₂ y hP hy hb
  obtain ⟨A', y', hy', hv⟩ := Value.VGE_m123D.read_fwd P₁ h hy
  exact hp P₁ e P₂ y' hP hy' (hv.pinBlocks_fwd_m605B hb)

/-- At a folded ADT, the source of a VGE is the same ADT (a VGE never produces a fold but by `refl`). -/
theorem inv_fold_m605B {A : BC.LftSet} {x : Value} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (h : Value.VGE_m123D D Δ Γ A x (.adt T n false hd τs υs ηs ζ φ)) :
    x = .adt T n false hd τs υs ηs ζ φ := by
  generalize ht : Value.adt T n false hd τs υs ηs ζ φ = t at h ⊢
  cases h with
  | refl => rfl
  | cons | unfold | variants => cases ht
  | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | activatedResLoan
  | ifThenElse => cases ht

/-- At an activated reserved loan, the source of a VGE has the same content (copy of round m590A's). -/
theorem inv_arl_m605B {A : BC.LftSet} {x : Value} {a : Option Lifetime} {τ_p τ_c : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (h : Value.VGE_m123D D Δ Γ A x (.activatedResLoan a τ_p τ_c β τ_f c)) :
    ∃ τ_c₀ τ_f₀, x = .activatedResLoan a τ_p τ_c₀ β τ_f₀ c := by
  generalize ht : Value.activatedResLoan a τ_p τ_c β τ_f c = t at h
  cases h with
  | refl => exact ⟨τ_c, τ_f, ht.symm⟩
  | activatedResLoan =>
      simp only [Value.activatedResLoan.injEq] at ht
      obtain ⟨rfl, rfl, -, rfl, -, rfl⟩ := ht
      exact ⟨_, _, rfl⟩
  | hide | shrLoan | box | fakeMutLoan | tuple | mutBorrow | mutLoan | cyclicMutLoan
  | virtualMutLoan | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | resLoan | cyclicResLoan | ifThenElse | cons
  | unfold | variants => cases ht

/-- **An IFR position of the target is one of the source**: the revealable path goes back, and the fold
    read there is the source's (`inv_fold_m605B`), with the same field and its visible path. -/
theorem ifrAlong_back_m605B {A : BC.LftSet} {v v' : Value} {α₀ : Lifetime} {P : PathElems}
    (h : Value.VGE_m123D D Δ Γ A v v') (hi : v'.IFRAlong_m471B α₀ P) : v.IFRAlong_m471B α₀ P := by
  obtain ⟨A₀, k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hP, hA, hrA, hη, hυ, hS⟩ := hi
  obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back A₀ h hrA
  obtain rfl := hvx.inv_fold_m605B
  exact ⟨A₀, k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hP, revealableAlong_back_m605B A₀ h hA, hrx,
    hη, hυ, hS⟩

/-- **A visible path of the target is visible in the source, or an IFR position of it** (below an
    in-place unfolded fold, which hides nothing). -/
theorem visibleAlong_back_m605B (α₀ : Lifetime) : ∀ (S : PathElems) {A : BC.LftSet} {v v' : Value},
    Value.VGE_m123D D Δ Γ A v v' → v'.VisibleAlong S → v.VisibleAlong S ∨ v.IFRAlong_m471B α₀ S
  | [], _, v, _, _, _ => .inl (Value.visibleAlong_nil v)
  | e :: S, _, v, v', h, hv => by
      obtain ⟨c', hc', hvc⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨hh', hch'⟩ := Value.visHead_of_visibleChildAt_m605B hc'
      rcases h.childRel e with ⟨-, hn⟩ | ⟨A₁, c, x₁, hc, hx₁, hvc'⟩
      · rw [hch'] at hn
        cases hn
      · rw [hch'] at hx₁
        cases hx₁
        have ih := visibleAlong_back_m605B α₀ S hvc' hvc
        rcases h.visHead_back_m605B hh' with hvh | ⟨T, n, hd, τs, vs, ζ, φ, rfl⟩
        · have hvis : v.visibleChildAt e = some c := Value.visibleChildAt_of_head_m605B hvh hc
          rcases ih with hS | hI
          · exact .inl (Value.visibleAlong_cons.mpr ⟨c, hvis, hS⟩)
          · refine .inr (Value.ifrAlong_join_m471B (Q := [e])
              (Value.revealableAlong_cons.mpr ⟨c, Value.revealableChildAt_of_visibleChildAt_m605B
                hvis, Value.revealableAlong_nil c⟩) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) hI)
        · /- the source is a fold hiding nothing, unfolded in place -/
          cases e with
          | field k =>
              rcases ih with hS | hI
              · exact .inr ⟨[], k, S, T, n, some hd, τs, vs, [], ζ, φ, c, rfl,
                  Value.revealableAlong_nil _, .base rfl rfl, List.not_mem_nil, hc, hS⟩
              · refine .inr (Value.ifrAlong_join_m471B (Q := [.field k])
                  (Value.revealableAlong_cons.mpr ⟨c, Value.revealableChildAt_of_head_m605B rfl hc,
                    Value.revealableAlong_nil c⟩) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) hI)
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.childAt] at hc

/-! ## The fourth component of the walk measure across a VGE -/

/-- A constructed ADT has its fields typed at `∅` vacuously. -/
theorem _root_.BorrowCheck.LLBCA.Value.foldedFieldsLocal_cons_m605B {Γh : BC.LftCtx} {T : String}
    {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} :
    (Value.adt T n true hd τs vs ηs ζ φ).FoldedFieldsLocal D Δ Γh := by
  intro _ _ _ _ _ _ _ _ _ _ heq
  cases heq

/-- **A VGE does not raise the folds not typed at `∅`** (in its own context): every constructor is a
    congruence or keeps its content verbatim; an in-place unfold removes a fold, a constructor value
    counts no fold. -/
theorem ffCount_le_m605B {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v'.ffCount_m605B D Δ Γ ≤ v.ffCount_m605B D Δ Γ := by
  induction h with
  | refl => exact le_refl _
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih =>
      simp only [Value.ffCount_m605B]
      exact ih
  | ifThenElse _ _ _ ih =>
      simp only [Value.ffCount_m605B]
      exact ih
  | resLoan _ _ _ _ _ _ _ ih =>
      simp only [Value.ffCount_m605B]
      exact ih
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResLoan | cyclicResLoan =>
      exact le_refl _
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none => exact le_refl _
      | some w => exact le_refl _
  | @tuple A vs vs' hlen _ ih =>
      simp only [Value.ffCount_m605B]
      exact Values.sum_le_m123D (Values.ffCount_m605B D Δ Γ) (Value.ffCount_m605B D Δ Γ)
        (fun _ _ => by simp [Values.ffCount_m605B]) vs vs' hlen fun i hi _ => ih i hi
  | @variants A T n τs vs vs' V V' hlen _ _ _ _ ih =>
      simp only [Value.ffCount_m605B]
      exact Values.sum_le_m123D (Values.ffCount_m605B D Δ Γ) (Value.ffCount_m605B D Δ Γ)
        (fun _ _ => by simp [Values.ffCount_m605B]) vs vs' hlen fun i hi _ => ih i hi
  | @cons A T n τs vs vs' ζ φ hlen _ ih =>
      simp only [Value.ffCount_m605B, if_pos Value.foldedFieldsLocal_cons_m605B]
      exact Nat.add_le_add_right (Values.sum_le_m123D (Values.ffCount_m605B D Δ Γ)
        (Value.ffCount_m605B D Δ Γ) (fun _ _ => by simp [Values.ffCount_m605B]) vs vs' hlen
        fun i hi _ => ih i hi) 0
  | @unfold A T n hd τs vs vs' ζ φ hlen _ _ _ ih =>
      simp only [Value.ffCount_m605B, if_pos Value.foldedFieldsLocal_cons_m605B]
      have := Values.sum_le_m123D (Values.ffCount_m605B D Δ Γ) (Value.ffCount_m605B D Δ Γ)
        (fun _ _ => by simp [Values.ffCount_m605B]) vs vs' hlen fun i hi _ => ih i hi
      omega

end Value.VGE_m123D

end BorrowCheck.LLBCA

end
