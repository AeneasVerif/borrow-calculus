module

public import BorrowCheck.LLBCA.Proofs.Typing.MbOrigin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Typing.ResKept

/-!
# The retarget cascade (round m608B): generic facts about an LLBCα subtyping

Proof-only. Round m608B (`reports/bc3-wB-m608.md`, plan `reports/bc3-wI-m606.md`): the retarget
cascade re-realizes the content of a container with the complete (fully proved) exact realization
`BC.Subtype.retargetValueResFfk`, which returns an LLBCα subtyping `Subtype … c c'` and nothing
positional about the pass's subject. This file follows the subject FORWARD through ANY LLBCα
subtyping (`RC608.Subtype.fwd`): a weakly pinnable mutable borrow of the source is either no
longer counted by `Value.openMbCount` (it went below a `⊥`, a dead borrow or a virtual mutable
loan: the count strictly drops), or it is a mutable borrow of the target, with the same loan,
initial lifetime and initial promise and a shorter view, at a weakly pinnable path entering only
reserved loans the source path entered. The count `Value.openMbCount` never grows
(no dead virtual mutable loan: `Value.VmlLive`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

namespace RC608

open PinOriginW

/-! ### Nodes with a single child -/

/-- The edge of a node with a single child (`Value.soleChild`). -/
def soleEdge : Value → Option PathElem
  | .var .. => some .var
  | .box .. | .mutBorrow .. | .pinnedMutBorrow .. => some .deref
  | .cyclicMutBorrow .. => some .cycle
  | .virtualMutLoan .. | .fakeMutLoan .. | .resLoan .. | .activatedResLoan ..
  | .activatedResBorrow .. | .cyclicResLoan .. | .shrLoan .. => some .loan
  | .bot (some _) _ | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _) => some .bot
  | .ifThenElse .. => some .ifThenElse
  | _ => none

theorem childAt_sole {y c d : Value} {e : PathElem} (hs : y.soleChild = some c)
    (h : y.childAt e = some d) : d = c ∧ soleEdge y = some e := by
  refine ⟨Value.childAt_eq_soleChild hs h, ?_⟩
  cases y with
  | var => cases e with
    | var => rfl
    | _ => simp [Value.childAt] at h
  | box => cases e with
    | deref => rfl
    | _ => simp [Value.childAt] at h
  | mutBorrow => cases e with
    | deref => rfl
    | _ => simp [Value.childAt] at h
  | pinnedMutBorrow => cases e with
    | deref => rfl
    | _ => simp [Value.childAt] at h
  | cyclicMutBorrow => cases e with
    | cycle => rfl
    | _ => simp [Value.childAt] at h
  | virtualMutLoan => cases e with
    | loan => rfl
    | _ => simp [Value.childAt] at h
  | fakeMutLoan => cases e with
    | loan => rfl
    | _ => simp [Value.childAt] at h
  | resLoan => cases e with
    | loan => rfl
    | _ => simp [Value.childAt] at h
  | activatedResLoan => cases e with
    | loan => rfl
    | _ => simp [Value.childAt] at h
  | activatedResBorrow => cases e with
    | loan => rfl
    | _ => simp [Value.childAt] at h
  | cyclicResLoan => cases e with
    | loan => rfl
    | _ => simp [Value.childAt] at h
  | bot o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => cases e with
      | bot => rfl
      | _ => simp [Value.childAt] at h
  | deadMutBorrow _ _ _ _ _ o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => cases e with
      | bot => rfl
      | _ => simp [Value.childAt] at h
  | deadShrBorrow _ _ _ o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => cases e with
      | bot => rfl
      | _ => simp [Value.childAt] at h
  | shrLoan => cases e with
    | loan => rfl
    | _ => simp [Value.childAt] at h
  | ifThenElse => cases e with
    | ifThenElse => rfl
    | _ => simp [Value.childAt] at h
  | _ => simp [Value.soleChild] at hs

theorem childAt_of_sole {y c : Value} {e : PathElem} (hs : y.soleChild = some c)
    (he : soleEdge y = some e) : y.childAt e = some c := by
  cases y with
  | var => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | box => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | mutBorrow => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | pinnedMutBorrow => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | cyclicMutBorrow => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | virtualMutLoan => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | fakeMutLoan => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | resLoan => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | activatedResLoan => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | activatedResBorrow => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | cyclicResLoan => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | shrLoan => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | ifThenElse => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | bot o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | deadMutBorrow _ _ _ _ _ o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | deadShrBorrow _ _ _ o => cases o with
    | none => simp [Value.soleChild] at hs
    | some => simp only [soleEdge, Option.some.injEq] at he; subst he; simpa [Value.soleChild, Value.childAt] using hs
  | _ => simp [Value.soleChild] at hs

/-! ### The open mutable borrows -/

theorem Values.openMbCount_le_of_mem :
    ∀ {vs : List Value} {i : Nat} {c : Value}, vs[i]? = some c →
      c.openMbCount ≤ Values.openMbCount vs
  | [], _, _, h => by simp at h
  | v :: vs, 0, c, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [Values.openMbCount]
      omega
  | v :: vs, i + 1, c, h => by
      simp only [List.getElem?_cons_succ] at h
      have := Values.openMbCount_le_of_mem h
      simp only [Values.openMbCount]
      omega

/-- Pointwise bound on a list of values. -/
theorem Values.openMbCount_le_of_getElem :
    ∀ {vs vs' : List Value}, vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length),
        (vs'[i]'hi').openMbCount ≤ (vs[i]'hi).openMbCount) →
      Values.openMbCount vs' ≤ Values.openMbCount vs
  | [], [], _, _ => Nat.le_refl _
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | v :: vs, v' :: vs', hlen, hpoint => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhead := hpoint 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hhead
      have htail := Values.openMbCount_le_of_getElem hlen (fun i hi hi' => by
        have := hpoint (i + 1) (by simpa using hi) (by simpa using hi')
        simpa using this)
      simp only [Values.openMbCount]
      omega

/-- Pointwise bound on a list of values, strict at one position. -/
theorem Values.openMbCount_lt_of_getElem :
    ∀ {vs vs' : List Value}, vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length),
        (vs'[i]'hi').openMbCount ≤ (vs[i]'hi).openMbCount) →
      ∀ k (hk : k < vs.length) (hk' : k < vs'.length),
        (vs'[k]'hk').openMbCount < (vs[k]'hk).openMbCount →
      Values.openMbCount vs' < Values.openMbCount vs
  | [], [], _, _, k, hk, _, _ => by simp at hk
  | [], _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _, _ => by simp at hlen
  | v :: vs, v' :: vs', hlen, hpoint, k, hk, hk', hlt => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hpoint' : ∀ i (hi : i < vs.length) (hi' : i < vs'.length),
          (vs'[i]'hi').openMbCount ≤ (vs[i]'hi).openMbCount := fun i hi hi' => by
        have := hpoint (i + 1) (by simpa using hi) (by simpa using hi')
        simpa using this
      have hhead := hpoint 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hhead
      simp only [Values.openMbCount]
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero] at hlt
          have := Values.openMbCount_le_of_getElem hlen hpoint'
          omega
      | succ k =>
          simp only [List.getElem_cons_succ] at hlt
          have := Values.openMbCount_lt_of_getElem hlen hpoint' k (by simpa using hk)
            (by simpa using hk') hlt
          omega

/-- A child of a node that does not block pinning has no more open mutable borrows. -/
theorem openMbCount_child_le {H : Lifetime → Prop} {v c : Value} {e : PathElem}
    (hnb : ¬ v.PinBlocksW H) (hc : v.childAt e = some c) : c.openMbCount ≤ v.openMbCount := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simpa only [Value.openMbCount] using Values.openMbCount_le_of_mem hc
      | _ => simp [Value.childAt] at hc
  | adt _ _ _ _ _ vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simpa only [Value.openMbCount] using Values.openMbCount_le_of_mem hc
      | _ => simp [Value.childAt] at hc
  | variants _ _ _ vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simpa only [Value.openMbCount] using Values.openMbCount_le_of_mem hc
      | _ => simp [Value.childAt] at hc
  | mutBorrow =>
      obtain ⟨rfl, -⟩ := childAt_sole rfl hc
      simp only [Value.openMbCount]
      omega
  | var | box | pinnedMutBorrow | cyclicMutBorrow | fakeMutLoan | resLoan | activatedResLoan
  | activatedResBorrow | cyclicResLoan | shrLoan | ifThenElse =>
      obtain ⟨rfl, -⟩ := childAt_sole rfl hc
      simp only [Value.openMbCount, le_refl]
  | virtualMutLoan | bot | deadMutBorrow | deadShrBorrow =>
      exact absurd ⟨by simp [Value.PinBlocks], by simp [Value.resLoanId]⟩ hnb
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      simp [Value.childAt] at hc

/-- A mutable borrow at a weakly pinnable path is counted. -/
theorem openMbCount_pos {H : Lifetime → Prop} :
    ∀ {P : PathElems} {v : Value} {ℓ : LoanId} {α₀ : Lifetime} {μ : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value},
      Read v P (.mutBorrow ℓ α₀ μ τ_p_0 τ_p w) → v.PinW H P → 0 < v.openMbCount
  | [], v, _, _, _, _, _, _, hr, _ => by
      cases Read.det hr (.base rfl rfl)
      simp only [Value.openMbCount]
      omega
  | e :: R, v, _, _, _, _, _, _, hr, hp => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨hnb, hpc⟩ := pinW_cons.mp hp
      have := openMbCount_pos hrc (hpc c hc)
      have := openMbCount_child_le hnb hc
      omega

/-! ### Forward tracking -/

/-- **Forward tracking** of the weakly pinnable mutable borrows across `v ≤ v'` (round m608B): such
    a borrow of `v` is no longer counted (`Value.openMbCount` strictly drops), or it is a mutable
    borrow of `v'` with the same loan, initial lifetime and initial promise and a shorter view, at a
    weakly pinnable path without a `var` step entering only reserved loans the source path enters. -/
def Fwd (Γ : BC.LftCtx) (H : Lifetime → Prop) (v v' : Value) : Prop :=
  ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (μ : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Read v P (.mutBorrow ℓ α₀ μ τ_p_0 τ_p w) → v.PinW H P → PathElem.var ∉ P →
    v'.openMbCount < v.openMbCount ∨
    ∃ (P' : PathElems) (μ' : Option Lifetime) (τ_p' : BC.Ty) (w' : Value),
      Read v' P' (.mutBorrow ℓ α₀ μ' τ_p_0 τ_p' w') ∧ v'.PinW H P' ∧ PathElem.var ∉ P' ∧
      BC.LftLe Γ μ' μ ∧ ∀ r, v'.RLOn P' r → v.RLOn P r

theorem fwd_refl {Γ : BC.LftCtx} {H : Lifetime → Prop} (v : Value) : Fwd Γ H v v :=
  fun P _ _ μ _ τ_p w hr hp hv => .inr ⟨P, μ, τ_p, w, hr, hp, hv, .refl, fun _ h => h⟩

theorem fwd_trans {Γ : BC.LftCtx} {H : Lifetime → Prop} {v₀ v₁ v₂ : Value}
    (h₁ : Fwd Γ H v₀ v₁) (h₂ : Fwd Γ H v₁ v₂) (hc₁ : v₁.openMbCount ≤ v₀.openMbCount)
    (hc : v₂.openMbCount ≤ v₁.openMbCount) : Fwd Γ H v₀ v₂ := by
  intro P ℓ α₀ μ τ_p_0 τ_p w hr hp hv
  rcases h₁ P ℓ α₀ μ τ_p_0 τ_p w hr hp hv with hlt | ⟨P₁, μ₁, τ₁, w₁, hr₁, hp₁, hv₁, hle₁, hrl₁⟩
  · exact .inl (by omega)
  · rcases h₂ P₁ ℓ α₀ μ₁ τ_p_0 τ₁ w₁ hr₁ hp₁ hv₁ with hlt | ⟨P₂, μ₂, τ₂, w₂, hr₂, hp₂, hv₂, hle₂, hrl₂⟩
    · exact .inl (by omega)
    · exact .inr ⟨P₂, μ₂, τ₂, w₂, hr₂, hp₂, hv₂, .trans hle₂ hle₁, fun r h => hrl₁ r (hrl₂ r h)⟩

/-- A node of the target with a single child, the source's node at the same edge. -/
theorem fwd_node {Γ : BC.LftCtx} {H : Lifetime → Prop} {v v' c c' : Value}
    (hs : v.soleChild = some c) (hs' : v'.soleChild = some c') (hE : soleEdge v = soleEdge v')
    (hroot : ∀ ℓ α₀ μ τ_p_0 τ_p w, v = .mutBorrow ℓ α₀ μ τ_p_0 τ_p w →
      ∃ μ' τ_p' w', v' = .mutBorrow ℓ α₀ μ' τ_p_0 τ_p' w' ∧ BC.LftLe Γ μ' μ)
    (hblk : ¬ v.PinBlocksW H → ¬ v'.PinBlocksW H)
    (hrl : ∀ r, v'.resLoanId = some r → v.resLoanId = some r)
    (hlt : c'.openMbCount < c.openMbCount → v'.openMbCount < v.openMbCount)
    (ih : Fwd Γ H c c') : Fwd Γ H v v' := by
  intro P ℓ α₀ μ τ_p_0 τ_p w hr hp hv
  cases P with
  | nil =>
      obtain ⟨μ', τ_p', w', rfl, hle⟩ := hroot ℓ α₀ μ τ_p_0 τ_p w (Read.det hr (.base rfl rfl)).symm
      exact .inr ⟨[], μ', τ_p', w', .base rfl rfl, MbOrigin.pinW_nil, by simp, hle,
        fun r h => absurd h rlOn_nil⟩
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, hEe⟩ := childAt_sole hs hd
      obtain ⟨hnb, hpc⟩ := pinW_cons.mp hp
      have hvR : PathElem.var ∉ R := fun h => hv (List.mem_cons_of_mem e h)
      have hve : e ≠ PathElem.var := fun h => hv (h ▸ List.mem_cons_self)
      have hd' : v'.childAt e = some c' := childAt_of_sole hs' (hE ▸ hEe)
      rcases ih R ℓ α₀ μ τ_p_0 τ_p w hrd (hpc d hd) hvR with hlt' |
        ⟨P', μ', τ_p', w', hr', hp', hv', hle, hrl'⟩
      · exact .inl (hlt hlt')
      · refine .inr ⟨e :: P', μ', τ_p', w', Read.cons_iff.mpr ⟨c', hd', hr'⟩,
          pinW_cons.mpr ⟨hblk hnb, fun c₀ hc₀ => ?_⟩, ?_, hle, fun r h => ?_⟩
        · rw [hd'] at hc₀
          cases hc₀
          exact hp'
        · simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm hve, hv'⟩
        · rcases rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
          · exact rlOn_cons.mpr (.inl (hrl r h))
          · rw [hd'] at hc₀
            cases hc₀
            exact rlOn_cons.mpr (.inr ⟨d, hd, hrl' r h⟩)

/-- A source node the subtyping removes (the `-Left` rules). -/
theorem fwd_unwrap {Γ : BC.LftCtx} {H : Lifetime → Prop} {v c v' : Value}
    (hs : v.soleChild = some c)
    (hnmb : ∀ ℓ α₀ μ τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ μ τ_p_0 τ_p w)
    (hcnt : c.openMbCount = v.openMbCount)
    (ih : Fwd Γ H c v') : Fwd Γ H v v' := by
  intro P ℓ α₀ μ τ_p_0 τ_p w hr hp hv
  cases P with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hnmb _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, -⟩ := childAt_sole hs hd
      obtain ⟨-, hpc⟩ := pinW_cons.mp hp
      rcases ih R ℓ α₀ μ τ_p_0 τ_p w hrd (hpc d hd) (fun h => hv (List.mem_cons_of_mem e h))
        with hlt | ⟨P', μ', τ_p', w', hr', hp', hv', hle, hrl'⟩
      · exact .inl (by omega)
      · exact .inr ⟨P', μ', τ_p', w', hr', hp', hv', hle,
          fun r h => rlOn_cons.mpr (.inr ⟨d, hd, hrl' r h⟩)⟩

/-- A target node the subtyping adds (the `-Right` wrappers that keep the content visible to
    pinning). -/
theorem fwd_wrap {Γ : BC.LftCtx} {H : Lifetime → Prop} {v v' c' : Value} {E : PathElem}
    (hs' : v'.soleChild = some c') (he : soleEdge v' = some E) (hEv : E ≠ .var)
    (hnb' : ¬ v'.PinBlocksW H) (hrl' : v'.resLoanId = none)
    (hcnt : v'.openMbCount = c'.openMbCount) (ih : Fwd Γ H v c') : Fwd Γ H v v' := by
  intro P ℓ α₀ μ τ_p_0 τ_p w hr hp hv
  have hd' : v'.childAt E = some c' := childAt_of_sole hs' he
  rcases ih P ℓ α₀ μ τ_p_0 τ_p w hr hp hv with hlt | ⟨P', μ', τ_p', w', hr', hp', hv', hle, hrl⟩
  · exact .inl (by omega)
  · refine .inr ⟨E :: P', μ', τ_p', w', Read.cons_iff.mpr ⟨c', hd', hr'⟩,
      pinW_cons.mpr ⟨hnb', fun c₀ hc₀ => ?_⟩, ?_, hle, fun r h => ?_⟩
    · rw [hd'] at hc₀
      cases hc₀
      exact hp'
    · simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm hEv, hv'⟩
    · rcases rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
      · rw [hrl'] at h
        cases h
      · rw [hd'] at hc₀
        cases hc₀
        exact hrl r h

/-- A target that counts no open mutable borrow (below a `⊥`, a dead borrow, a virtual mutable
    loan). -/
theorem fwd_block {Γ : BC.LftCtx} {H : Lifetime → Prop} {v v' : Value}
    (h0 : v'.openMbCount = 0) : Fwd Γ H v v' := by
  intro P ℓ α₀ μ τ_p_0 τ_p w hr hp _
  have := openMbCount_pos hr hp
  exact .inl (by omega)

/-- A source with no weakly pinnable mutable borrow. -/
theorem fwd_vacuous {Γ : BC.LftCtx} {H : Lifetime → Prop} {v v' : Value}
    (hnmb : ∀ ℓ α₀ μ τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ μ τ_p_0 τ_p w)
    (hb : v.PinBlocksW H ∨ ∀ e, v.childAt e = none) : Fwd Γ H v v' := by
  intro P ℓ α₀ μ τ_p_0 τ_p w hr hp _
  exfalso
  cases P with
  | nil => exact hnmb _ _ _ _ _ _ (Read.det hr (.base rfl rfl)).symm
  | cons e R =>
      rcases hb with hb | hb
      · exact (pinW_cons.mp hp).1 hb
      · obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr
        rw [hb e] at hd
        cases hd

/-- The fields of a tuple or ADT value, pointwise. -/
theorem fwd_fields {Γ : BC.LftCtx} {H : Lifetime → Prop} {v v' : Value} {vs vs' : List Value}
    (hc : ∀ e d, v.childAt e = some d → ∃ k, e = .field k ∧ vs[k]? = some d)
    (hc' : ∀ k, v'.childAt (.field k) = vs'[k]?)
    (hnmb : ∀ ℓ α₀ μ τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ μ τ_p_0 τ_p w)
    (hlen : vs.length = vs'.length)
    (hcv : v.openMbCount = Values.openMbCount vs)
    (hcv' : v'.openMbCount = Values.openMbCount vs')
    (hle : ∀ k (hk : k < vs.length) (hk' : k < vs'.length),
      (vs'[k]'hk').openMbCount ≤ (vs[k]'hk).openMbCount)
    (ih : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), Fwd Γ H (vs[k]'hk) (vs'[k]'hk'))
    (hblk : ¬ v.PinBlocksW H → ¬ v'.PinBlocksW H) (hrl : v'.resLoanId = none) :
    Fwd Γ H v v' := by
  intro P ℓ α₀ μ τ_p_0 τ_p w hr hp hv
  cases P with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hnmb _ _ _ _ _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      obtain ⟨k, rfl, hkd⟩ := hc _ d hd
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hkd
      have hk' : k < vs'.length := hlen ▸ hk
      obtain ⟨hnb, hpc⟩ := pinW_cons.mp hp
      have hd' : v'.childAt (.field k) = some vs'[k] := by
        rw [hc', List.getElem?_eq_getElem hk']
      rcases ih k hk hk' R ℓ α₀ μ τ_p_0 τ_p w hrd (hpc _ hd)
          (fun h => hv (List.mem_cons_of_mem _ h)) with hlt |
        ⟨P', μ', τ_p', w', hr', hp', hv', hle', hrl'⟩
      · exact .inl (by
          rw [hcv, hcv']
          exact Values.openMbCount_lt_of_getElem hlen hle k hk hk' hlt)
      · refine .inr ⟨.field k :: P', μ', τ_p', w', Read.cons_iff.mpr ⟨_, hd', hr'⟩,
          pinW_cons.mpr ⟨hblk hnb, fun c₀ hc₀ => ?_⟩, ?_, hle', fun r h => ?_⟩
        · rw [hd'] at hc₀
          cases hc₀
          exact hp'
        · simp only [List.mem_cons, reduceCtorEq, false_or]
          exact hv'
        · rcases rlOn_cons.mp h with h | ⟨c₀, hc₀, h⟩
          · rw [hrl] at h
            cases h
          · rw [hd'] at hc₀
            cases hc₀
            exact rlOn_cons.mpr (.inr ⟨_, hd, hrl' r h⟩)

/-- `PinBlocksW` of the nodes that never block pinning. -/
local macro "nb_simp" : tactic =>
  `(tactic| simp [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo,
    Value.resLoanId])

open VmlLive in
/-- **Forward tracking across an LLBCα subtyping** (round m608B): with no dead virtual mutable
    loan in the source, the open mutable borrows do not grow, and every weakly pinnable mutable
    borrow of the source is tracked (`RC608.Fwd`). -/
theorem Subtype.fwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (H : Lifetime → Prop) (h : Subtype D Δ Γ Α Λ v v') :
    v.VmlLive Γ → v'.openMbCount ≤ v.openMbCount ∧ Fwd Γ H v v' := by
  induction h with
  | refl he =>
      subst he
      exact fun _ => ⟨Nat.le_refl _, fwd_refl _⟩
  | transRule h₁ _ ih₁ ih₂ =>
      intro hvl
      obtain ⟨hc₁, hf₁⟩ := ih₁ hvl
      obtain ⟨hc₂, hf₂⟩ := ih₂ (Subtype.pinOriginW H h₁ hvl).1
      exact ⟨Nat.le_trans hc₂ hc₁, fwd_trans hf₁ hf₂ hc₁ hc₂⟩
  | literalValue hv hv' | shrBorrow hv hv'
  | mutLoan hv hv' | cyclicMutLoan hv hv' | resBorrow hv hv' | cyclicResBorrow hv hv'
  | fnPtr hv hv' | botBotEmpty hv hv' | symbolicElim hv hv' | symbolicSubtype hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openMbCount, le_refl],
        fwd_vacuous (fun _ _ _ _ _ _ h => by cases h) (.inr (Value.childAt_of_isLeaf rfl))⟩
  | mutBorrow hv hv' hge _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .deref) rfl)
      exact ⟨by simp only [Value.openMbCount]; omega,
        fwd_node rfl rfl rfl (fun _ _ _ _ _ _ h => by cases h; exact ⟨_, _, _, rfl, hge⟩)
          (fun _ => by nb_simp) (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simp only [Value.openMbCount]; omega) hf⟩
  | fakeMutLoan hv hv' _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_node rfl rfl rfl (fun _ _ _ _ _ _ h => by cases h) (fun _ => by nb_simp)
          (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openMbCount] using h) hf⟩
  | shrLoan hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_node rfl rfl rfl (fun _ _ _ _ _ _ h => by cases h) (fun _ => by nb_simp)
          (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openMbCount] using h) hf⟩
  | activatedResBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_node rfl rfl rfl (fun _ _ _ _ _ _ h => by cases h) (fun _ => by nb_simp)
          (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openMbCount] using h) hf⟩
  | resLoan hv hv' _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_node rfl rfl rfl (fun _ _ _ _ _ _ h => by cases h) (fun _ => by nb_simp)
          (fun r h => h) (fun h => by simpa only [Value.openMbCount] using h) hf⟩
  | activatedResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_node rfl rfl rfl (fun _ _ _ _ _ _ h => by cases h) (fun _ => by nb_simp)
          (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openMbCount] using h) hf⟩
  | box hv hv' _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .deref) rfl)
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_node rfl rfl rfl (fun _ _ _ _ _ _ h => by cases h) (fun _ => by nb_simp)
          (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openMbCount] using h) hf⟩
  | ifThenElse hv hv' _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .ifThenElse) rfl)
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_node rfl rfl rfl (fun _ _ _ _ _ _ h => by cases h) (fun _ => by nb_simp)
          (fun r h => by simp [Value.resLoanId] at h)
          (fun h => by simpa only [Value.openMbCount] using h) hf⟩
  | cyclicMutBorrow hv hv' | pinnedMutBorrow hv hv' | cyclicResLoan hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openMbCount, le_refl],
        fwd_vacuous (fun _ _ _ _ _ _ h => by cases h) (.inl (by nb_simp))⟩
  | virtualMutLoan hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openMbCount, le_refl],
        fwd_vacuous (fun _ _ _ _ _ _ h => by cases h) (.inl (by nb_simp))⟩
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ _ _ _ hv hdead =>
      subst hv
      intro hvl
      exfalso
      have hα := hvl [] _ _ _ _ _ (.base rfl rfl)
      cases hdead with
      | dead hdeq hn => cases hdeq; exact hn hα
      | emptyDead hdeq => cases hdeq
  | fakeMutLoanDeadLeft hv _ _ ih | shrLoanDeadLeft hv _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_unwrap rfl (fun _ _ _ _ _ _ h => by cases h) (by simp only [Value.openMbCount]) hf⟩
  | activatedResBorrowLeft hv _ _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_unwrap rfl (fun _ _ _ _ _ _ h => by cases h) (by simp only [Value.openMbCount]) hf⟩
  | activatedResLoanLeft hv _ _ _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hc, hf⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_unwrap rfl (fun _ _ _ _ _ _ h => by cases h) (by simp only [Value.openMbCount]) hf⟩
  | activatedResBorrowRight hv' _ =>
      subst hv'
      exact fun _ => ⟨by simp only [Value.openMbCount, le_refl],
        fwd_wrap rfl rfl (by simp) (by nb_simp) rfl (by simp only [Value.openMbCount])
          (fwd_refl _)⟩
  | activatedResLoanRight hv' _ _ _ _ =>
      subst hv'
      exact fun _ => ⟨by simp only [Value.openMbCount, le_refl],
        fwd_wrap rfl rfl (by simp) (by nb_simp) rfl (by simp only [Value.openMbCount])
          (fwd_refl _)⟩
  | fakeMutLoanRight hv hv' _ ih | shrLoanRight hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hc, hf⟩ := ih hvl
      exact ⟨by simpa only [Value.openMbCount] using hc,
        fwd_wrap rfl rfl (by simp) (by nb_simp) rfl (by simp only [Value.openMbCount]) hf⟩
  | virtualMutLoanRight hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openMbCount]; omega,
        fwd_block (by simp only [Value.openMbCount])⟩
  | deadMutBorrow hv hv' | deadShrBorrow hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openMbCount, le_refl],
        fwd_vacuous (fun _ _ _ _ _ _ h => by cases h) (.inl (by nb_simp))⟩
  | bot hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openMbCount]; omega,
        fwd_block (by simp only [Value.openMbCount])⟩
  | botBotValue hv hv' | deadMutBorrowValue hv hv' | deadShrBorrowValue hv hv' =>
      subst hv hv'
      exact fun _ => ⟨by simp only [Value.openMbCount, le_refl],
        fwd_vacuous (fun _ _ _ _ _ _ h => by cases h) (.inl (by nb_simp))⟩
  | mutBorrowDeadRight hv' | shrBorrowDeadRight hv' =>
      subst hv'
      exact fun _ => ⟨by simp only [Value.openMbCount]; omega,
        fwd_block (by simp only [Value.openMbCount])⟩
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro hvl
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (VmlLive.child hvl (E := .field k)
        (by simp [Value.childAt, hk]))
      refine ⟨by
          simp only [Value.openMbCount]
          exact Values.openMbCount_le_of_getElem hlen (fun k hk' _ => (hk k hk').1),
        fwd_fields (fun e d h => ?_) (fun _ => rfl) (fun _ _ _ _ _ _ h => by cases h) hlen
          (by simp only [Value.openMbCount]) (by simp only [Value.openMbCount])
          (fun k hk' _ => (hk k hk').1) (fun k hk' _ => (hk k hk').2) (fun _ => by nb_simp) rfl⟩
      cases e with
      | field k => exact ⟨k, rfl, h⟩
      | _ => simp [Value.childAt] at h
  | adt hv hv' _ _ _ _ _ _ _ _ _ hlen _ _ ih =>
      subst hv hv'
      intro hvl
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (VmlLive.child hvl (E := .field k)
        (by simp [Value.childAt, hk]))
      refine ⟨by
          simp only [Value.openMbCount]
          exact Values.openMbCount_le_of_getElem hlen (fun k hk' _ => (hk k hk').1),
        fwd_fields (fun e d h => ?_) (fun _ => rfl) (fun _ _ _ _ _ _ h => by cases h) hlen
          (by simp only [Value.openMbCount]) (by simp only [Value.openMbCount])
          (fun k hk' _ => (hk k hk').1) (fun k hk' _ => (hk k hk').2)
          (fun h => by simpa [Value.PinBlocksW, Value.PinBlocks, Value.ownHidden, Value.foldInfo,
            Value.resLoanId] using h) rfl⟩
      cases e with
      | field k => exact ⟨k, rfl, h⟩
      | _ => simp [Value.childAt] at h
  | variants hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih
  | consVariants hv hv' _ _ _ _ hlen _ ih
  | variantsCons hv hv' _ _ _ hlen _ ih
  | variantsAdt hv hv' _ _ hlen _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (VmlLive.child hvl (E := .field k)
        (by simp [Value.childAt, hk]))
      refine ⟨by
          simp only [Value.openMbCount]
          exact Values.openMbCount_le_of_getElem hlen (fun k hk' _ => (hk k hk').1),
        fwd_fields (fun e d h => ?_) (fun _ => rfl) (fun _ _ _ _ _ _ h => by cases h) hlen
          (by simp only [Value.openMbCount]) (by simp only [Value.openMbCount])
          (fun k hk' _ => (hk k hk').1) (fun k hk' _ => (hk k hk').2) (fun _ => by nb_simp) rfl⟩
      cases e with
      | field k => exact ⟨k, rfl, h⟩
      | _ => simp [Value.childAt] at h

/-! ### The reserved loans with a current, by identifier -/

mutual
/-- The loans of the reserved loans with a current (`res = true`) of a value, at every depth (the
    nodes `Value.rlTrueCount` counts). -/
def rlT : Value → List LoanId
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .fnPtr .. => []
  | .ifThenElse _ _ v _ _ | .var _ v | .mutBorrow _ _ _ _ _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => rlT v
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => rlTs vs
  | .resLoan res ℓ _ _ _ v _ _ _ _ _ => (if res then [ℓ] else []) ++ rlT v

def rlTs : List Value → List LoanId
  | [] => []
  | v :: vs => rlT v ++ rlTs vs
end

mutual
theorem length_rlT : ∀ (v : Value), (rlT v).length = v.rlTrueCount
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .fnPtr .. => by simp [rlT, Value.rlTrueCount]
  | .ifThenElse _ _ v _ _ | .var _ v | .mutBorrow _ _ _ _ _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => by
      simp only [rlT, Value.rlTrueCount]
      exact length_rlT v
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [rlT, Value.rlTrueCount]
      exact length_rlTs vs
  | .resLoan true _ _ _ _ v _ _ _ _ _ => by
      simp only [rlT, Value.rlTrueCount, ite_true, List.singleton_append, List.length_cons]
      rw [length_rlT v]
  | .resLoan false _ _ _ _ v _ _ _ _ _ => by
      simp only [rlT, Value.rlTrueCount, Bool.false_eq_true, ite_false, List.nil_append]
      exact length_rlT v

theorem length_rlTs : ∀ (vs : List Value), (rlTs vs).length = Values.rlTrueCount vs
  | [] => by simp [rlTs, Values.rlTrueCount]
  | v :: vs => by
      simp only [rlTs, List.length_append, Values.rlTrueCount]
      rw [length_rlT v, length_rlTs vs]
end

theorem mem_rlTs {vs : List Value} {r : LoanId} : r ∈ rlTs vs ↔ ∃ v ∈ vs, r ∈ rlT v := by
  induction vs with
  | nil => simp [rlTs]
  | cons v vs ih => simp [rlTs, ih]

theorem mem_rlT_of_child {v c : Value} {e : PathElem} {r : LoanId}
    (hc : v.childAt e = some c) (hr : r ∈ rlT c) : r ∈ rlT v := by
  cases v with
  | tuple vs =>
      cases e with
      | field k =>
          simp only [Value.childAt] at hc
          simp only [rlT]
          exact mem_rlTs.mpr ⟨c, List.mem_of_getElem? hc, hr⟩
      | _ => simp [Value.childAt] at hc
  | adt _ _ _ _ _ vs =>
      cases e with
      | field k =>
          simp only [Value.childAt] at hc
          simp only [rlT]
          exact mem_rlTs.mpr ⟨c, List.mem_of_getElem? hc, hr⟩
      | _ => simp [Value.childAt] at hc
  | variants _ _ _ vs =>
      cases e with
      | field k =>
          simp only [Value.childAt] at hc
          simp only [rlT]
          exact mem_rlTs.mpr ⟨c, List.mem_of_getElem? hc, hr⟩
      | _ => simp [Value.childAt] at hc
  | resLoan res =>
      obtain ⟨rfl, -⟩ := childAt_sole rfl hc
      simp [rlT, hr]
  | var | box | mutBorrow | pinnedMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | activatedResLoan | activatedResBorrow | cyclicResLoan | shrLoan | ifThenElse =>
      obtain ⟨rfl, -⟩ := childAt_sole rfl hc
      simpa only [rlT] using hr
  | bot w =>
      cases w with
      | none => simp [Value.childAt] at hc
      | some =>
          obtain ⟨rfl, -⟩ := childAt_sole rfl hc
          simpa only [rlT] using hr
  | deadMutBorrow _ _ _ _ _ w =>
      cases w with
      | none => simp [Value.childAt] at hc
      | some =>
          obtain ⟨rfl, -⟩ := childAt_sole rfl hc
          simpa only [rlT] using hr
  | deadShrBorrow _ _ _ w =>
      cases w with
      | none => simp [Value.childAt] at hc
      | some =>
          obtain ⟨rfl, -⟩ := childAt_sole rfl hc
          simpa only [rlT] using hr
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      simp [Value.childAt] at hc

theorem rlT_cases {v : Value} {r : LoanId} (hr : r ∈ rlT v) :
    v.resLoanFlag = some (r, true) ∨ ∃ e c, v.childAt e = some c ∧ r ∈ rlT c := by
  cases v with
  | tuple vs | adt _ _ _ _ _ vs | variants _ _ _ vs =>
      simp only [rlT] at hr
      obtain ⟨c, hc, hrc⟩ := mem_rlTs.mp hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      exact .inr ⟨.field k, vs[k], by simp [Value.childAt, hk], hrc⟩
  | resLoan res ℓ _ _ _ c =>
      cases res with
      | true =>
          simp only [rlT, ite_true, List.singleton_append, List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact .inl rfl
          · exact .inr ⟨.loan, c, rfl, hr⟩
      | false =>
          simp only [rlT, Bool.false_eq_true, ite_false, List.nil_append] at hr
          exact .inr ⟨.loan, c, rfl, hr⟩
  | bot w =>
      cases w with
      | none => simp [rlT] at hr
      | some c => exact .inr ⟨.bot, c, rfl, by simpa [rlT] using hr⟩
  | deadMutBorrow _ _ _ _ _ w | deadShrBorrow _ _ _ w =>
      cases w with
      | none => simp [rlT] at hr
      | some c => exact .inr ⟨.bot, c, rfl, by simpa [rlT] using hr⟩
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr => simp [rlT] at hr
  | var _ c => exact .inr ⟨.var, c, rfl, hr⟩
  | mutBorrow _ _ _ _ _ c => exact .inr ⟨.deref, c, rfl, hr⟩
  | pinnedMutBorrow _ _ _ _ _ _ c => exact .inr ⟨.deref, c, rfl, hr⟩
  | cyclicMutBorrow _ _ _ _ _ _ _ c => exact .inr ⟨.cycle, c, rfl, hr⟩
  | virtualMutLoan _ _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | fakeMutLoan _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | shrLoan _ _ _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | activatedResLoan _ _ _ _ _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | activatedResBorrow _ _ _ _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | cyclicResLoan _ _ _ _ _ _ _ c => exact .inr ⟨.loan, c, rfl, hr⟩
  | box c => exact .inr ⟨.deref, c, rfl, hr⟩
  | ifThenElse _ _ c => exact .inr ⟨.ifThenElse, c, rfl, hr⟩

theorem mem_rlT_of_read {v u : Value} {Q : PathElems} {r : LoanId} (h : Read v Q u)
    (hu : u.resLoanFlag = some (r, true)) : r ∈ rlT v := by
  induction Q generalizing v with
  | nil =>
      cases Read.det h (.base rfl rfl)
      cases u with
      | resLoan res ℓ =>
          simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          simp [rlT]
      | _ => simp [Value.resLoanFlag] at hu
  | cons e Q ih =>
      obtain ⟨c, hc, hcu⟩ := Read.cons_iff.mp h
      exact mem_rlT_of_child hc (ih hcu)

theorem exists_read_of_mem_rlT {r : LoanId} :
    ∀ (v : Value), r ∈ rlT v → ∃ Q u, Read v Q u ∧ u.resLoanFlag = some (r, true) := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
      intro hr
      rcases rlT_cases hr with h | ⟨e, c, hc, hrc⟩
      · exact ⟨[], v, .base rfl rfl, h⟩
      · obtain ⟨Q, u, hQ, hu⟩ := ih _ (hsize ▸ Value.sizeOf_childAt hc) c rfl hrc
        exact ⟨e :: Q, u, Read.cons_iff.mpr ⟨c, hc, hQ⟩, hu⟩

theorem loanId_of_resLoanFlag {u : Value} {r : LoanId} {b : Bool}
    (h : u.resLoanFlag = some (r, b)) : u.loanId = some r := by
  cases u with
  | resLoan res ℓ =>
      simp only [Value.resLoanFlag, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rfl
  | _ => simp [Value.resLoanFlag] at h

/-- Loan identifiers designate at most one node of `v`. -/
def LoanUniqueIn (v : Value) : Prop :=
  ∀ {P P' : PathElems} {u u' : Value} {ℓ : LoanId}, Read v P u → Read v P' u' →
    u.loanId = some ℓ → u'.loanId = some ℓ → P = P'

theorem LoanUniqueIn.child {v c : Value} {e : PathElem} (h : LoanUniqueIn v)
    (hc : v.childAt e = some c) : LoanUniqueIn c := fun hr hr' hu hu' => by
  have := h (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c, hc, hr'⟩) hu hu'
  simpa using this

/-- With unique loan identifiers, a reserved loan with a current is not also unreserved. -/
theorem rlT_disjoint {v : Value} (hu : LoanUniqueIn v) {r : LoanId} (hr : r ∈ rlT v)
    (hf : r ∈ v.resFalseLoans) : False := by
  obtain ⟨P, u, hP, hfu⟩ := exists_read_of_mem_rlT v hr
  obtain ⟨P', u', hP', hfu'⟩ := Value.exists_read_of_mem_resFalseLoans v hf
  obtain rfl := hu hP hP' (loanId_of_resLoanFlag hfu) (loanId_of_resLoanFlag hfu')
  cases Read.det hP hP'
  rw [hfu] at hfu'
  simp at hfu'

/-- With unique loan identifiers, the reserved loans with a current are listed once. -/
theorem rlT_nodup : ∀ (v : Value), LoanUniqueIn v → (rlT v).Nodup := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
      intro hu
      have ihc : ∀ {c : Value} {e : PathElem}, v.childAt e = some c → (rlT c).Nodup :=
        fun hc => ih _ (hsize ▸ Value.sizeOf_childAt hc) _ rfl (hu.child hc)
      cases v with
      | tuple vs | adt _ _ _ _ _ vs | variants _ _ _ vs =>
          simp only [rlT]
          have hflat : rlTs vs = (vs.map rlT).flatten := by
            clear ih ihc hu hsize
            induction vs with
            | nil => rfl
            | cons v vs ihv => simp [rlTs, ihv]
          rw [hflat, List.nodup_flatten]
          refine ⟨fun l hl => ?_, ?_⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
            exact ihc (e := .field k) (by simp [Value.childAt, hk])
          · rw [List.pairwise_map, List.pairwise_iff_getElem]
            intro i j hi hj hij r hri hrj
            obtain ⟨P, u, hP, hfu⟩ := exists_read_of_mem_rlT _ hri
            obtain ⟨P', u', hP', hfu'⟩ := exists_read_of_mem_rlT _ hrj
            have h := hu (P := .field i :: P) (P' := .field j :: P')
              (Read.cons_iff.mpr ⟨vs[i], by simp [Value.childAt, hi], hP⟩)
              (Read.cons_iff.mpr ⟨vs[j], by simp [Value.childAt, hj], hP'⟩)
              (loanId_of_resLoanFlag hfu) (loanId_of_resLoanFlag hfu')
            simp only [List.cons.injEq, PathElem.field.injEq] at h
            omega
      | resLoan res ℓ α₀ α p c =>
          have hc := ihc (e := .loan) rfl
          cases res with
          | true =>
              simp only [rlT, ite_true, List.singleton_append, List.nodup_cons]
              refine ⟨fun hℓ => ?_, hc⟩
              obtain ⟨P, u, hP, hfu⟩ := exists_read_of_mem_rlT c hℓ
              have h := hu (P := []) (P' := .loan :: P) (.base rfl rfl)
                (Read.cons_iff.mpr ⟨c, rfl, hP⟩) rfl (loanId_of_resLoanFlag hfu)
              simp at h
          | false =>
              simpa only [rlT, Bool.false_eq_true, ite_false, List.nil_append] using hc
      | bot w | deadMutBorrow _ _ _ _ _ w | deadShrBorrow _ _ _ w =>
          cases w with
          | none => simp [rlT]
          | some c => simpa only [rlT] using ihc (e := .bot) rfl
      | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
          simp [rlT]
      | var _ c => simpa only [rlT] using ihc (e := .var) rfl
      | mutBorrow _ _ _ _ _ c => simpa only [rlT] using ihc (e := .deref) rfl
      | pinnedMutBorrow _ _ _ _ _ _ c => simpa only [rlT] using ihc (e := .deref) rfl
      | cyclicMutBorrow _ _ _ _ _ _ _ c => simpa only [rlT] using ihc (e := .cycle) rfl
      | virtualMutLoan _ _ c => simpa only [rlT] using ihc (e := .loan) rfl
      | fakeMutLoan _ c => simpa only [rlT] using ihc (e := .loan) rfl
      | shrLoan _ _ _ c => simpa only [rlT] using ihc (e := .loan) rfl
      | activatedResLoan _ _ _ _ _ c => simpa only [rlT] using ihc (e := .loan) rfl
      | activatedResBorrow _ _ _ _ c => simpa only [rlT] using ihc (e := .loan) rfl
      | cyclicResLoan _ _ _ _ _ _ _ c => simpa only [rlT] using ihc (e := .loan) rfl
      | box c => simpa only [rlT] using ihc (e := .deref) rfl
      | ifThenElse _ _ c => simpa only [rlT] using ihc (e := .ifThenElse) rfl

/-- **The count of reserved loans with a current, by identifiers** (round m608B): when every
    reserved loan with a current of `v'` is a reserved loan of `v`, the unreserved ones of `v` stay
    unreserved in `v'` and loan identifiers are unique in both, the count does not grow, and it
    drops if a reserved loan with a current of `v` is no longer one in `v'`. -/
theorem rlTrueCount_le {v v' : Value} (horig : ∀ r ∈ rlT v', r ∈ rlT v ∨ r ∈ v.resFalseLoans)
    (hres : v.ResKept v') (hu : LoanUniqueIn v) (hu' : LoanUniqueIn v') :
    v'.rlTrueCount ≤ v.rlTrueCount ∧
      ∀ r, r ∈ rlT v → r ∉ rlT v' → v'.rlTrueCount < v.rlTrueCount := by
  have hsub : rlT v' ⊆ rlT v := fun r hr => by
    rcases horig r hr with h | h
    · exact h
    · exact (rlT_disjoint hu' hr (hres r h)).elim
  have hnd := rlT_nodup v hu
  have hnd' := rlT_nodup v' hu'
  refine ⟨?_, fun r hr hr' => ?_⟩
  · rw [← length_rlT, ← length_rlT]
    exact (hnd'.subperm hsub).length_le
  · have hsub' : rlT v' ⊆ (rlT v).erase r := fun x hx => by
      have hxr : x ≠ r := fun h => hr' (h ▸ hx)
      exact (hnd.mem_erase_iff).mpr ⟨hxr, hsub hx⟩
    have hle := (hnd'.subperm hsub').length_le
    rw [List.length_erase_of_mem hr] at hle
    have hpos : 0 < (rlT v).length := List.length_pos_of_mem hr
    rw [← length_rlT, ← length_rlT]
    omega

/-! ### Origins of the target's variables and reserved loans with a current -/

/-- A non-reserved-loan node with a single child has the child's reserved loans. -/
theorem rlT_sole {v c : Value} (hs : v.soleChild = some c) (hr : v.resLoanId = none) :
    rlT v = rlT c ∧ v.resFalseLoans = c.resFalseLoans := by
  cases v with
  | var | box | mutBorrow | pinnedMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | activatedResLoan | activatedResBorrow | cyclicResLoan | shrLoan | ifThenElse =>
      simp only [Value.soleChild, Option.some.injEq] at hs
      subst hs
      exact ⟨rfl, rfl⟩
  | bot w | deadMutBorrow _ _ _ _ _ w | deadShrBorrow _ _ _ w =>
      cases w with
      | none => simp [Value.soleChild] at hs
      | some =>
          simp only [Value.soleChild, Option.some.injEq] at hs
          subst hs
          exact ⟨rfl, rfl⟩
  | resLoan => simp [Value.resLoanId] at hr
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr | tuple
  | adt | variants => simp [Value.soleChild] at hs

/-- The variables of the target are variables of the source. -/
def VarO (v v' : Value) : Prop :=
  ∀ (Q : PathElems) (name : String) (w : Value), Read v' Q (.var name w) →
    ∃ Q', Read v Q' (.var name w)

/-- The reserved loans of the target (either flag) are reserved loans of the source. -/
def RlO (v v' : Value) : Prop :=
  ∀ r, r ∈ rlT v' ∨ r ∈ v'.resFalseLoans → r ∈ rlT v ∨ r ∈ v.resFalseLoans

theorem varO_refl (v : Value) : VarO v v := fun Q _ _ h => ⟨Q, h⟩

theorem rlO_refl (v : Value) : RlO v v := fun _ h => h

theorem varO_trans {v₀ v₁ v₂ : Value} (h₁ : VarO v₀ v₁) (h₂ : VarO v₁ v₂) : VarO v₀ v₂ :=
  fun Q name w h => by
    obtain ⟨Q₁, h₁'⟩ := h₂ Q name w h
    exact h₁ Q₁ name w h₁'

theorem rlO_trans {v₀ v₁ v₂ : Value} (h₁ : RlO v₀ v₁) (h₂ : RlO v₁ v₂) : RlO v₀ v₂ :=
  fun r h => h₁ r (h₂ r h)

/-- `RlO` through nodes with the same reserved loans as their single child. -/
theorem rlO_of_eq {v v' c c' : Value} (h : rlT v' = rlT c' ∧ v'.resFalseLoans = c'.resFalseLoans)
    (h₀ : rlT v = rlT c ∧ v.resFalseLoans = c.resFalseLoans) (ih : RlO c c') : RlO v v' := by
  intro r hr
  rw [h.1, h.2] at hr
  rw [h₀.1, h₀.2]
  exact ih r hr

/-- A target node with a single child, not a variable, from the source's single child. -/
theorem varO_node {v v' c c' : Value} (hs : v.soleChild = some c) (hs' : v'.soleChild = some c')
    (hnv : ∀ name w, v' ≠ .var name w) (ih : VarO c c') : VarO v v' := by
  intro Q name w h
  cases Q with
  | nil => exact absurd (Read.det h (.base rfl rfl)).symm (hnv _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp h
      obtain ⟨rfl, -⟩ := childAt_sole hs' hd
      obtain ⟨Q', hQ'⟩ := ih R name w hrd
      obtain ⟨e₀, he₀⟩ := Value.soleChild_childAt hs
      exact ⟨e₀ :: Q', Read.cons_iff.mpr ⟨c, he₀, hQ'⟩⟩

theorem varO_unwrap {v c v' : Value} {E : PathElem} (hc : v.childAt E = some c)
    (ih : VarO c v') : VarO v v' := fun Q name w h => by
  obtain ⟨Q', hQ'⟩ := ih Q name w h
  exact ⟨E :: Q', Read.cons_iff.mpr ⟨c, hc, hQ'⟩⟩

theorem varO_wrap {v v' c' : Value} (hs' : v'.soleChild = some c')
    (hnv : ∀ name w, v' ≠ .var name w) (ih : VarO v c') : VarO v v' := by
  intro Q name w h
  cases Q with
  | nil => exact absurd (Read.det h (.base rfl rfl)).symm (hnv _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp h
      obtain ⟨rfl, -⟩ := childAt_sole hs' hd
      exact ih R name w hrd

theorem varO_leaf {v v' : Value} (hl : v'.isLeaf = true) : VarO v v' := by
  intro Q name w h
  cases Q with
  | nil =>
      have := Read.det h (.base rfl rfl)
      subst this
      simp [Value.isLeaf] at hl
  | cons e R =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp h
      rw [Value.childAt_of_isLeaf hl e] at hd
      cases hd

theorem varO_fields {v v' : Value} {vs vs' : List Value}
    (hc : ∀ k, v.childAt (.field k) = vs[k]?)
    (hc' : ∀ e d, v'.childAt e = some d → ∃ k, e = .field k ∧ vs'[k]? = some d)
    (hnv : ∀ name w, v' ≠ .var name w) (hlen : vs.length = vs'.length)
    (ih : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), VarO (vs[k]'hk) (vs'[k]'hk')) :
    VarO v v' := by
  intro Q name w h
  cases Q with
  | nil => exact absurd (Read.det h (.base rfl rfl)).symm (hnv _ _)
  | cons e R =>
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp h
      obtain ⟨k, rfl, hkd⟩ := hc' _ d hd
      obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hkd
      have hk : k < vs.length := hlen ▸ hk'
      obtain ⟨Q', hQ'⟩ := ih k hk hk' R name w hrd
      exact ⟨.field k :: Q', Read.cons_iff.mpr ⟨vs[k], by rw [hc, List.getElem?_eq_getElem hk],
        hQ'⟩⟩

theorem mem_resLoan_lists {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Ty} {c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {r : LoanId} :
    (r ∈ rlT (.resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs) ∨
      r ∈ (Value.resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs).resFalseLoans) ↔
      (r = ℓ ∨ r ∈ rlT c ∨ r ∈ c.resFalseLoans) := by
  cases res with
  | true =>
      simp only [rlT, Value.resFalseLoans, ite_true, List.singleton_append, List.mem_cons,
        List.nil_append]
      tauto
  | false =>
      simp only [rlT, Value.resFalseLoans, Bool.false_eq_true, ite_false, List.nil_append,
        List.singleton_append, List.mem_cons]
      tauto

theorem mem_fields_lists {vs : List Value} {r : LoanId} :
    (r ∈ rlTs vs ∨ r ∈ Values.resFalseLoans vs) ↔
      ∃ k, ∃ (hk : k < vs.length), r ∈ rlT vs[k] ∨ r ∈ vs[k].resFalseLoans := by
  rw [mem_rlTs, Values.mem_resFalseLoans]
  constructor
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      exact ⟨k, hk, .inl h⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      exact ⟨k, hk, .inr h⟩
  · rintro ⟨k, hk, h | h⟩
    · exact .inl ⟨vs[k], List.getElem_mem hk, h⟩
    · exact .inr ⟨vs[k], List.getElem_mem hk, h⟩

/-- `RlO` through tuples and ADT values, pointwise. -/
theorem rlO_fields {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (ih : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), RlO (vs[k]'hk) (vs'[k]'hk')) :
    ∀ r, r ∈ rlTs vs' ∨ r ∈ Values.resFalseLoans vs' →
      r ∈ rlTs vs ∨ r ∈ Values.resFalseLoans vs := by
  intro r hr
  obtain ⟨k, hk', h⟩ := mem_fields_lists.mp hr
  have hk : k < vs.length := hlen ▸ hk'
  exact mem_fields_lists.mpr ⟨k, hk, ih k hk hk' r h⟩

/-- The `rlT`/`resFalseLoans` of a wrapper the subtyping adds. -/
theorem rlO_wrap {v v' c' : Value} (hs' : v'.soleChild = some c') (hr' : v'.resLoanId = none)
    (ih : RlO v c') : RlO v v' := by
  intro r hr
  obtain ⟨h1, h2⟩ := rlT_sole hs' hr'
  rw [h1, h2] at hr
  exact ih r hr

/-- The `rlT`/`resFalseLoans` of a source wrapper the subtyping removes. -/
theorem rlO_unwrap {v c v' : Value} (hs : v.soleChild = some c) (hr : v.resLoanId = none)
    (ih : RlO c v') : RlO v v' := by
  intro r h
  obtain ⟨h1, h2⟩ := rlT_sole hs hr
  rw [h1, h2]
  exact ih r h

open VmlLive in
/-- **The variables and the reserved loans of an LLBCα subtyping target come from the source**
    (round m608B). -/
theorem Subtype.origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (h : Subtype D Δ Γ Α Λ v v') :
    v.VmlLive Γ → VarO v v' ∧ RlO v v' := by
  induction h with
  | refl he =>
      subst he
      exact fun _ => ⟨varO_refl _, rlO_refl _⟩
  | transRule h₁ _ ih₁ ih₂ =>
      intro hvl
      obtain ⟨hv₁, hr₁⟩ := ih₁ hvl
      obtain ⟨hv₂, hr₂⟩ := ih₂ (Subtype.pinOriginW (fun _ => True) h₁ hvl).1
      exact ⟨varO_trans hv₁ hv₂, rlO_trans hr₁ hr₂⟩
  | literalValue hv hv' | shrBorrow hv hv'
  | mutLoan hv hv' | cyclicMutLoan hv hv' | resBorrow hv hv' | cyclicResBorrow hv hv'
  | fnPtr hv hv' | botBotEmpty hv hv' | symbolicElim hv hv' | symbolicSubtype hv hv' =>
      subst hv hv'
      exact fun _ => ⟨varO_leaf rfl, fun r h => by simp [rlT, Value.resFalseLoans] at h⟩
  | mutBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .deref) rfl)
      exact ⟨varO_node rfl rfl (fun _ _ h => by cases h) hV,
        rlO_of_eq (rlT_sole rfl rfl) (rlT_sole rfl rfl) hR⟩
  | fakeMutLoan hv hv' _ _ ih | shrLoan hv hv' _ _ _ ih | activatedResBorrow hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨varO_node rfl rfl (fun _ _ h => by cases h) hV,
        rlO_of_eq (rlT_sole rfl rfl) (rlT_sole rfl rfl) hR⟩
  | activatedResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨varO_node rfl rfl (fun _ _ h => by cases h) hV,
        rlO_of_eq (rlT_sole rfl rfl) (rlT_sole rfl rfl) hR⟩
  | resLoan hv hv' _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      refine ⟨varO_node rfl rfl (fun _ _ h => by cases h) hV, fun r hr => ?_⟩
      rcases mem_resLoan_lists.mp hr with rfl | hr
      · exact mem_resLoan_lists.mpr (.inl rfl)
      · exact mem_resLoan_lists.mpr (.inr (hR r hr))
  | box hv hv' _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .deref) rfl)
      exact ⟨varO_node rfl rfl (fun _ _ h => by cases h) hV,
        rlO_of_eq (rlT_sole rfl rfl) (rlT_sole rfl rfl) hR⟩
  | ifThenElse hv hv' _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .ifThenElse) rfl)
      exact ⟨varO_node rfl rfl (fun _ _ h => by cases h) hV,
        rlO_of_eq (rlT_sole rfl rfl) (rlT_sole rfl rfl) hR⟩
  | cyclicMutBorrow hv hv' | pinnedMutBorrow hv hv' | cyclicResLoan hv hv' =>
      subst hv hv'
      exact fun _ => ⟨varO_node rfl rfl (fun _ _ h => by cases h) (varO_refl _),
        rlO_of_eq (rlT_sole rfl rfl) (rlT_sole rfl rfl) (rlO_refl _)⟩
  | virtualMutLoan hv hv' _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨varO_node rfl rfl (fun _ _ h => by cases h) hV,
        rlO_of_eq (rlT_sole rfl rfl) (rlT_sole rfl rfl) hR⟩
  | @virtualMutLoanDeadLeft _ _ _ _ _ _ _ _ _ _ hv hdead =>
      subst hv
      intro hvl
      exfalso
      have hα := hvl [] _ _ _ _ _ (.base rfl rfl)
      cases hdead with
      | dead hdeq hn => cases hdeq; exact hn hα
      | emptyDead hdeq => cases hdeq
  | fakeMutLoanDeadLeft hv _ _ ih | shrLoanDeadLeft hv _ _ ih | activatedResBorrowLeft hv _ _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨varO_unwrap (E := .loan) rfl hV, rlO_unwrap rfl rfl hR⟩
  | activatedResLoanLeft hv _ _ _ _ ih =>
      subst hv
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .loan) rfl)
      exact ⟨varO_unwrap (E := .loan) rfl hV, rlO_unwrap rfl rfl hR⟩
  | activatedResBorrowRight hv' _ | activatedResLoanRight hv' _ _ _ _ =>
      subst hv'
      exact fun _ => ⟨varO_wrap rfl (fun _ _ h => by cases h) (varO_refl _),
        rlO_wrap rfl rfl (rlO_refl _)⟩
  | fakeMutLoanRight hv hv' _ ih | shrLoanRight hv hv' _ _ _ _ ih
  | virtualMutLoanRight hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih hvl
      exact ⟨varO_wrap rfl (fun _ _ h => by cases h) hV, rlO_wrap rfl rfl hR⟩
  | deadMutBorrow hv hv' | deadShrBorrow hv hv' =>
      subst hv hv'
      cases ‹Option Value› with
      | none => exact fun _ => ⟨varO_leaf rfl, fun r h => by simp [rlT, Value.resFalseLoans] at h⟩
      | some w =>
          exact fun _ => ⟨varO_node rfl rfl (fun _ _ h => by cases h) (varO_refl _),
            rlO_of_eq (rlT_sole rfl rfl) (rlT_sole rfl rfl) (rlO_refl _)⟩
  | bot hv hv' _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih hvl
      exact ⟨varO_wrap rfl (fun _ _ h => by cases h) hV, rlO_wrap rfl rfl hR⟩
  | botBotValue hv hv' _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .bot) rfl)
      exact ⟨varO_node rfl rfl (fun _ _ h => by cases h) hV,
        rlO_of_eq (rlT_sole rfl rfl) (rlT_sole rfl rfl) hR⟩
  | deadMutBorrowValue hv hv' _ _ _ _ _ _ ih | deadShrBorrowValue hv hv' _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih (VmlLive.child hvl (E := .bot) rfl)
      exact ⟨varO_node rfl rfl (fun _ _ h => by cases h) hV,
        rlO_of_eq (rlT_sole rfl rfl) (rlT_sole rfl rfl) hR⟩
  | mutBorrowDeadRight hv' _ _ _ _ _ ih | shrBorrowDeadRight hv' _ _ _ _ ih =>
      subst hv'
      intro hvl
      obtain ⟨hV, hR⟩ := ih hvl
      exact ⟨varO_wrap rfl (fun _ _ h => by cases h) hV, rlO_wrap rfl rfl hR⟩
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro hvl
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (VmlLive.child hvl (E := .field k)
        (by simp [Value.childAt, hk]))
      refine ⟨varO_fields (fun _ => rfl) (fun e d h => ?_) (fun _ _ h => by cases h) hlen
          (fun k hk' _ => (hk k hk').1), fun r hr => ?_⟩
      · cases e with
        | field k => exact ⟨k, rfl, h⟩
        | _ => simp [Value.childAt] at h
      · simp only [rlT, Value.resFalseLoans] at hr ⊢
        exact rlO_fields hlen (fun k hk' _ => (hk k hk').2) r hr
  | adt hv hv' _ _ _ _ _ _ _ _ _ hlen _ _ ih =>
      subst hv hv'
      intro hvl
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (VmlLive.child hvl (E := .field k)
        (by simp [Value.childAt, hk]))
      refine ⟨varO_fields (fun _ => rfl) (fun e d h => ?_) (fun _ _ h => by cases h) hlen
          (fun k hk' _ => (hk k hk').1), fun r hr => ?_⟩
      · cases e with
        | field k => exact ⟨k, rfl, h⟩
        | _ => simp [Value.childAt] at h
      · simp only [rlT, Value.resFalseLoans] at hr ⊢
        exact rlO_fields hlen (fun k hk' _ => (hk k hk').2) r hr
  | variants hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih
  | consVariants hv hv' _ _ _ _ hlen _ ih
  | variantsCons hv hv' _ _ _ hlen _ ih
  | variantsAdt hv hv' _ _ hlen _ _ _ _ _ _ _ ih =>
      subst hv hv'
      intro hvl
      have hk : ∀ k (hk : k < _), _ := fun k hk => ih k hk (VmlLive.child hvl (E := .field k)
        (by simp [Value.childAt, hk]))
      refine ⟨varO_fields (fun _ => rfl) (fun e d h => ?_) (fun _ _ h => by cases h) hlen
          (fun k hk' _ => (hk k hk').1), fun r hr => ?_⟩
      · cases e with
        | field k => exact ⟨k, rfl, h⟩
        | _ => simp [Value.childAt] at h
      · simp only [rlT, Value.resFalseLoans] at hr ⊢
        exact rlO_fields hlen (fun k hk' _ => (hk k hk').2) r hr

end RC608

end BorrowCheck.LLBCA

end
