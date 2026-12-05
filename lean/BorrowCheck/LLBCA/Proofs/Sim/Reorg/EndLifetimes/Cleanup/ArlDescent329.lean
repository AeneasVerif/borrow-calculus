module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ActReCheck
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit

/-!
# The descent of a folded field's typing to an activation site (round m329A)

The content of the former row `Env.ProgressOpen.arlDescent_m140D` (`Cleanup/PostWalkKit.lean`):
at a live reservation `RL(true) = resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l` read at a loan-spine
path `P` of a folded value's field `f`, the field's own trans-free typing `f ≤ τ` (at the fold's
index `A`) is followed down `P` (value-guided: boxes, tuples, mutable-borrow currents, constructed
ADT fields, fake mutable loans, shared loans — a hidden one is transparent —, contents of live
reservations, if-then-else values), each node's typing peeled of the target-side rules
(Subtype-MutableLoan-Right, -SharedLoan-Right, -ReservedLoan-Right, -ReservedBorrow-Right,
-MutableLoan-RightForget at `∅`) and inverted by its source-side congruence (or Refl, or
Subtype-SharedLoan-Subsumed / -Dead-Left, Subtype-MutableLoan-Dead-Left). At the reservation, a
Subtype-ReservedLoan-Left gives **the descent state** (`ArlGoal_m329A`): the derivation's index
`Αn` at the node, the guard `v_c ≤ e` at `filterLe(α, Αn)` with `&∅ mut(τ_p | e)` forgettable, and
the rebuild of the field typing for any node below every target of `mut_loan β τ_f` at `Αn`.

The descent stops (`ArlEsc_m329A`, tied to the derivation: the node, its typing and the rebuild of
the whole field from any replacement below that typing) at:
* a forgetting rule at a node of the path (Subtype-Bot, Subtype-MutableBorrow-Dead-Right,
  Subtype-SharedBorrow-Dead-Right, Subtype-MutableLoan-RightForget at a non-empty lifetime);
* the reservation's typing keeping a reserved-loan target (Subtype-Refl, Subtype-ReservedLoan).

A crossed live reservation typed by Subtype-ReservedLoan-Left is entered: its content's core typing
below the guard is made trans-free and the rebuilt content keeps the rule's compatibilities.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m329A): **the descent state at an activation site** below the node `v` along
    `P`, for the typing `v ≤ t` at `A`: the derivation's index `Αn` at the reservation, its guard,
    and the rebuild of `v ≤ t` for every node below every target of the flipped view
    `mut_loan β F` at `Αn`. -/
def ArlGoal_m329A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (α β : Option Lifetime)
    (τ_p : BC.Ty) (v_c : Value) (F : BC.Ty) (v : Value) (P : PathElems) (A : BC.LftSet)
    (t : BC.Ty) : Prop :=
  ∃ (Αn : BC.LftSet) (e : BC.Ty),
    BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Αn) v_c.toBC e ∧
    BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) ∧
    ∀ (u v' : Value),
      (∀ t', BC.SubtypeTF D Δ Γ Αn (.mutLoan β F) t' → BC.SubtypeTF D Δ Γ Αn u.toBC t') →
      Write v P u v' → BC.SubtypeTF D Δ Γ A v'.toBC t

/-- Proof-only (round m504B): **the rule of a stop at the reservation against a reserved-loan
    target** (`ArlLeafX_m469B.leaf`'s two `here` cases): Subtype-Refl, or the Subtype-ReservedLoan
    congruence with its premises (the reservation lifetime decreases, the loan lifetime increases,
    the promise contravariant at `∅`, the current at `filterLe(α, A)`, the future at `A`). -/
def ResStop_m504B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (A : BC.LftSet)
    (σ t : BC.Ty) : Prop :=
  σ = t ∨
  ∃ (α α' β β' : Option Lifetime) (τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Ty),
    σ = .resLoan α τ_p τ_c β τ_f ∧ t = .resLoan α' τ'_p τ'_c β' τ'_f ∧
    BC.LftGe Γ α α' ∧ BC.LftLe Γ β β' ∧ BC.SubtypeTF D Δ Γ ∅ τ'_p τ_p ∧
    BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ α A) τ_c τ'_c ∧ BC.SubtypeTF D Δ Γ A τ_f τ'_f ∧
    BC.Ty.WellFormed D Δ τ'_p

/-- Proof-only (round m329A): **the rules at which the descent stops** at a node `σ` typed `σ ≤ t`
    at `A`, with `P₂` the rest of the path below the node: a forgetting rule (Subtype-Bot, the two
    Dead-Right rules, Subtype-MutableLoan-RightForget at a live lifetime), and at the
    reservation itself (`P₂ = []`) a reserved-loan target. Round m404B: each forgetting rule
    keeps its compatibility (and well-formedness) premises, which re-type a rewritten node by the
    same rule; Subtype-MutableLoan-RightForget at a DEAD lifetime is no stop (`kill` of a dead
    lifetime is the context itself, `BC.LftCtx.kill_eq_of_dead`: the rule is
    Subtype-MutableLoan-Right there, peeled).
    Round m504B: the reserved-loan stop records its rule (`ResStop_m504B`). -/
def ArlEscRule_m329A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (A : BC.LftSet)
    (σ t : BC.Ty) (P₂ : PathElems) : Prop :=
  (∃ τ_b : BC.Ty, t = .bot τ_b ∧ BC.Forgettable D Δ Γ A false σ ∧ BC.Compat D τ_b σ ∧
    BC.Ty.WellFormed D Δ τ_b) ∨
  (∃ (a : Option Lifetime) (τ_p' τ_c' : BC.Ty), t = .mutBorrow a τ_p' τ_c' ∧ BC.LftDead Γ a ∧
    BC.Forgettable D Δ Γ A false σ ∧ BC.Compat D τ_p' τ_c' ∧ BC.Compat D σ t) ∨
  (∃ (a : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow a τ' ∧ BC.LftDead Γ a ∧
    BC.Forgettable D Δ Γ A false σ ∧ BC.Compat D σ t) ∨
  (∃ (a : Option Lifetime) (τ' : BC.Ty), ¬ BC.LftDead Γ a ∧ t = .mutLoan a τ' ∧
    BC.SubtypeTF D Δ (Γ.killOpt a) A σ τ' ∧ BC.Forgettable D Δ Γ A true σ) ∨
  (P₂ = [] ∧ ∃ (a b : Option BC.LftVar) (p c f : BC.Ty), t = .resLoan a p c b f ∧
    ResStop_m504B D Δ Γ A σ t)

/-- Proof-only (round m329A): **the descent stops** at the node `N` at the prefix `P₁` of `P`, typed
    `N ≤ t₁` at `A₁` by a rule of `ArlEscRule_m329A`; every replacement of `N` below `t₁` at `A₁`
    rebuilds `v ≤ t` at `A`. -/
def ArlEsc_m329A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value) (P : PathElems)
    (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (P₁ P₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ P₂ ∧ Read v P₁ N ∧ BC.SubtypeTF D Δ Γ A₁ N.toBC t₁ ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ArlEscRule_m329A D Δ Γ A₁ N.toBC t₁ P₂

/-- Proof-only (round m329A): the outcome of the descent. -/
def ArlRes_m329A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (α β : Option Lifetime)
    (τ_p : BC.Ty) (v_c : Value) (F : BC.Ty) (v : Value) (P : PathElems) (A : BC.LftSet)
    (t : BC.Ty) : Prop :=
  ArlGoal_m329A D Δ Γ α β τ_p v_c F v P A t ∨ ArlEsc_m329A D Δ Γ v P A t

/-- Every optional lifetime is dead or valid. -/
theorem lftDead_or_valid_m329A (Γ : BC.LftCtx) (γ : Option Lifetime) :
    BC.LftDead Γ γ ∨ BC.LftValid Γ γ := by
  cases γ with
  | none => exact .inl (.emptyDead rfl)
  | some a =>
      by_cases ha : a ∈ Γ.live
      · exact .inr (.inr ha)
      · exact .inl (.dead rfl ha)

namespace ArlRes_m329A

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {α β : Option Lifetime}
  {τ_p : BC.Ty} {v_c : Value} {F : BC.Ty}

/-- A target-side peel: the outcome for `v ≤ t'` at `A'` is one for `v ≤ t` at `A` when every
    `w ≤ t'` at `A'` is below `t` at `A`. -/
theorem peel {v : Value} {P : PathElems} {A A' : BC.LftSet} {t t' : BC.Ty}
    (h : ArlRes_m329A D Δ Γ α β τ_p v_c F v P A' t')
    (hr : ∀ w, BC.SubtypeTF D Δ Γ A' w t' → BC.SubtypeTF D Δ Γ A w t) :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t := by
  rcases h with ⟨Αn, e, hg, hf, hreb⟩ | ⟨P₁, P₂, N, A₁, t₁, hP, hr₁, hs, hreb, hrule⟩
  · exact .inl ⟨Αn, e, hg, hf, fun u v' hu hw => hr _ (hreb u v' hu hw)⟩
  · exact .inr ⟨P₁, P₂, N, A₁, t₁, hP, hr₁, hs, fun u v' hu hw => hr _ (hreb u v' hu hw),
      hrule⟩

/-- The descent stops at the node itself. -/
theorem here {v : Value} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (hrule : ArlEscRule_m329A D Δ Γ A v.toBC t P) :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t :=
  .inr ⟨[], P, v, A, t, rfl, .base rfl rfl, hs, fun u v' hu hw => by
    rw [Write.det hw (.base rfl rfl)]
    exact hu, hrule⟩

/-- **One step down**: the outcome at the child `c` at `e`, with the congruence rebuilding the
    node from any rewritten child below the child's target. -/
theorem child {v c : Value} {e : PathElem} {P : PathElems} {A A' : BC.LftSet} {t t' : BC.Ty}
    (hc : v.childAt e = some c)
    (hcong : ∀ c', BC.SubtypeTF D Δ Γ A' c'.toBC t' →
      BC.SubtypeTF D Δ Γ A (v.setChildTuD e c').toBC t)
    (h : ArlRes_m329A D Δ Γ α β τ_p v_c F c P A' t') :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v (e :: P) A t := by
  rcases h with ⟨Αn, e', hg, hf, hreb⟩ | ⟨P₁, P₂, N, A₁, t₁, hP, hr₁, hs, hreb, hrule⟩
  · refine .inl ⟨Αn, e', hg, hf, fun u v' hu hw => ?_⟩
    obtain ⟨c₀, c', hc₀, hw', rfl⟩ := Write.cons_tuD hw
    rw [hc] at hc₀
    cases hc₀
    exact hcong c' (hreb u c' hu hw')
  · refine .inr ⟨e :: P₁, P₂, N, A₁, t₁, by simp [hP], Read.cons_iff.mpr ⟨c, hc, hr₁⟩, hs,
      fun u v' hu hw => ?_, hrule⟩
    obtain ⟨c₀, c', hc₀, hw', rfl⟩ := Write.cons_tuD hw
    rw [hc] at hc₀
    cases hc₀
    exact hcong c' (hreb u c' hu hw')

/-! ### The target-side rules -/

variable {v : Value} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}

theorem mutLoanRight {a : Option Lifetime} {τ τ' : BC.Ty}
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      ArlRes_m329A D Δ Γ α β τ_p v_c F v P A' t')
    (h0 : v.toBC = τ) (h1 : t = .mutLoan a τ') (h : BC.SubtypeTF D Δ Γ A τ τ') :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t := by
  subst h0 h1
  exact (ih A τ' (ABS.sz_mutLoan _ _) h).peel fun w hw => .mutLoanRight rfl rfl hw

theorem shrLoanRight {a : Option Lifetime} {τ τ' : BC.Ty}
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      ArlRes_m329A D Δ Γ α β τ_p v_c F v P A' t')
    (h0 : v.toBC = τ) (h1 : t = .shrLoan a τ') (h : BC.SubtypeTF D Δ Γ (insert a A) τ τ') :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t := by
  subst h0 h1
  exact (ih _ τ' (ABS.sz_shrLoan _ _) h).peel fun w hw => .shrLoanRight rfl rfl hw

theorem resLoanRight {a b : Option Lifetime} {p c f : BC.Ty}
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      ArlRes_m329A D Δ Γ α β τ_p v_c F v P A' t')
    (h1 : t = .resLoan a p c b f) (hd : BC.LftDead Γ a) (hc1 : BC.Compat D p c)
    (hc2 : BC.Compat D c f) (h : BC.SubtypeTF D Δ Γ A v.toBC (.mutLoan b f))
    (hw1 : p.WellFormed D Δ) (hw2 : c.WellFormed D Δ) :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t := by
  subst h1
  exact (ih A _ (ABS.sz_resLoan_mutLoan _ _ _ _ _) h).peel fun w hw =>
    .resLoanRight rfl hd hc1 hc2 hw hw1 hw2

theorem resBorrowRight {a b : Option Lifetime} {p f : BC.Ty}
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      ArlRes_m329A D Δ Γ α β τ_p v_c F v P A' t')
    (h1 : t = .resBorrow a p b f) (h : BC.SubtypeTF D Δ Γ A v.toBC (.mutBorrow b f p))
    (hw : f.WellFormed D Δ) :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t := by
  subst h1
  exact (ih A _ (ABS.sz_resBorrow _ _ _ _) h).peel fun w hw' => .resBorrowRight rfl hw' hw

theorem rightForget {a : Option Lifetime} {τ τ' : BC.Ty}
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      ArlRes_m329A D Δ Γ α β τ_p v_c F v P A' t')
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t)
    (h0 : v.toBC = τ) (h1 : t = .mutLoan a τ') (h : BC.SubtypeTF D Δ (Γ.killOpt a) A τ τ')
    (hf : BC.Forgettable D Δ Γ A true τ) :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t := by
  subst h0
  by_cases hd : BC.LftDead Γ a
  · /- round m404B: at a dead lifetime the rule is Subtype-MutableLoan-Right -/
    rw [BC.LftCtx.kill_eq_of_dead hd] at h
    subst h1
    exact (ih A τ' (ABS.sz_mutLoan _ _) h).peel fun w hw => .mutLoanRight rfl rfl hw
  · exact here hs (.inr (.inr (.inr (.inl ⟨a, τ', hd, h1, h, hf⟩))))

theorem bot {τ τ_b : BC.Ty} (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (h0 : v.toBC = τ)
    (h1 : t = .bot τ_b) (hf : BC.Forgettable D Δ Γ A false τ) (hc : BC.Compat D τ_b τ)
    (hw : BC.Ty.WellFormed D Δ τ_b) :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t := by
  subst h0
  exact here hs (.inl ⟨τ_b, h1, hf, hc, hw⟩)

theorem mutBorrowDeadRight {a : Option Lifetime} {p c : BC.Ty}
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (h1 : t = .mutBorrow a p c) (hd : BC.LftDead Γ a)
    (hf : BC.Forgettable D Δ Γ A false v.toBC) (hpc : BC.Compat D p c)
    (hcm : BC.Compat D v.toBC (.mutBorrow a p c)) :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t :=
  here hs (.inr (.inl ⟨a, p, c, h1, hd, hf, hpc, h1 ▸ hcm⟩))

theorem shrBorrowDeadRight {a : Option Lifetime} {τ : BC.Ty}
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (h1 : t = .shrBorrow a τ) (hd : BC.LftDead Γ a)
    (hf : BC.Forgettable D Δ Γ A false v.toBC) (hcm : BC.Compat D v.toBC (.shrBorrow a τ)) :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t :=
  here hs (.inr (.inr (.inl ⟨a, τ, h1, hd, hf, h1 ▸ hcm⟩)))

end ArlRes_m329A

/-! ### List congruences with one rewritten member -/

section Cong

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- The members of a list of views, one rewritten, below a list of targets. -/
theorem listSet_m329A {A : BC.LftSet} {vs : List Value} {i : Nat} {τs' : List BC.Ty}
    (hall : ∀ j (hj : j < (vs.map Value.toBC).length),
      ∃ hj' : j < τs'.length, BC.SubtypeTF D Δ Γ A (vs.map Value.toBC)[j] τs'[j])
    (hi : i < τs'.length) {c' : Value} (hc' : BC.SubtypeTF D Δ Γ A c'.toBC τs'[i]) :
    ∀ j (hj : j < ((vs.set i c').map Value.toBC).length),
      ∃ hj' : j < τs'.length, BC.SubtypeTF D Δ Γ A ((vs.set i c').map Value.toBC)[j] τs'[j] := by
  intro j hj
  have hj₀ : j < vs.length := by simpa using hj
  by_cases hji : j = i
  · subst hji
    exact ⟨hi, by simpa using hc'⟩
  · obtain ⟨hj', h⟩ := hall j (by simpa using hj₀)
    exact ⟨hj', by simpa [List.getElem_set_ne (Ne.symm hji)] using h⟩

end Cong

/-! ### The nodes of the path -/

namespace ArlDesc_m329A

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {α β : Option Lifetime}
  {τ_p : BC.Ty} {v_c : Value} {F : BC.Ty}

/-- **The reservation itself.** -/
theorem leaf {ℓ : LoanId} {α₀ β₀ : Lifetime} {τ_f : BC.Ty} {vis : Bool} {τs_l : List BC.Ty} :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      BC.SubtypeTF D Δ Γ A (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c (latestFuture τ_f τs_l)
        (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) [] A t
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC t' →
          ArlRes_m329A D Δ Γ α β τ_p v_c (latestFuture τ_f τs_l)
            (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) [] A' t' :=
        fun A' t' h' hs => leaf n A' t' (by omega) hs
      have hs := h
      cases h with
      | refl he =>
          exact ArlRes_m329A.here hs
            (.inr (.inr (.inr (.inr ⟨rfl, by
              subst he
              simp only [Value.toBC]
              exact ⟨_, _, _, _, _, rfl, .inl rfl⟩⟩))))
      | resLoan h0 h1 hge hle hp hc hf hwp =>
          exact ArlRes_m329A.here hs
            (.inr (.inr (.inr (.inr ⟨rfl, _, _, _, _, _, h1,
              .inr ⟨_, _, _, _, _, _, _, _, _, _, h0, h1, hge, hle, hp, hc, hf, hwp⟩⟩))))
      | resLoanLeft h0 _ _ hsub _ hf hm _ =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
          exact .inl ⟨A, _, hsub, hf, fun u v' hu hw => by
            rw [Write.det hw (.base rfl rfl)]
            exact hu t hm⟩
      | mutLoanRight h0 h1 hm => exact ArlRes_m329A.mutLoanRight ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact ArlRes_m329A.shrLoanRight ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact ArlRes_m329A.resLoanRight ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact ArlRes_m329A.resBorrowRight ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact ArlRes_m329A.rightForget ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact ArlRes_m329A.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm => exact ArlRes_m329A.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact ArlRes_m329A.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A box's content (every node lemma: the node's source rules, then the target-side rules of
    `ArlRes_m329A`, the other source heads impossible). -/
theorem box {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F w P A t) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.box w).toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A (Value.box w).toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F (.box w) (.deref :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' (Value.box w).toBC t' →
          ArlRes_m329A D Δ Γ α β τ_p v_c F (.box w) (.deref :: P) A' t' :=
        fun A' t' h' hs => box ihc n A' t' (by omega) hwf hs
      have hw : w.toBC.WellFormed D Δ := BC.Ty.WellFormed.box_iff.mp (by simpa only [Value.toBC] using hwf)
      have hs := h
      cases h with
      | refl he =>
          subst he
          exact (ihc A _ hw (.refl rfl)).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .box rfl rfl hc'
      | box h0 h1 hc =>
          simp only [Value.toBC, BC.Ty.box.injEq] at h0
          subst h0 h1
          exact (ihc A _ hw hc).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .box rfl rfl hc'
      | mutLoanRight h0 h1 hm => exact ArlRes_m329A.mutLoanRight ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact ArlRes_m329A.shrLoanRight ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact ArlRes_m329A.resLoanRight ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact ArlRes_m329A.resBorrowRight ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact ArlRes_m329A.rightForget ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact ArlRes_m329A.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm => exact ArlRes_m329A.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact ArlRes_m329A.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A mutable borrow's current. -/
theorem mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {a : Option Lifetime} {τp0 τp : BC.Ty}
    {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F w P A t) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.mutBorrow ℓ α₀ a τp0 τp w).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.mutBorrow ℓ α₀ a τp0 τp w).toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F (.mutBorrow ℓ α₀ a τp0 τp w) (.deref :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.mutBorrow ℓ α₀ a τp0 τp w).toBC t' →
          ArlRes_m329A D Δ Γ α β τ_p v_c F (.mutBorrow ℓ α₀ a τp0 τp w) (.deref :: P) A' t' :=
        fun A' t' h' hs => mutBorrow ihc n A' t' (by omega) hwf hs
      obtain ⟨-, hwp, hw, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp (by simpa only [Value.toBC] using hwf)
      have hs := h
      cases h with
      | refl he =>
          subst he
          exact (ihc _ _ hw (.refl rfl)).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutBorrow rfl rfl .refl (.refl rfl) hc' hwp
      | mutBorrow h0 h1 hge hp hc hwf' =>
          simp only [Value.toBC, BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          exact (ihc _ _ hw hc).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutBorrow rfl rfl hge hp hc' hwf'
      | mutLoanRight h0 h1 hm => exact ArlRes_m329A.mutLoanRight ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact ArlRes_m329A.shrLoanRight ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact ArlRes_m329A.resLoanRight ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact ArlRes_m329A.resBorrowRight ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact ArlRes_m329A.rightForget ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact ArlRes_m329A.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm => exact ArlRes_m329A.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact ArlRes_m329A.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A fake mutable loan's content. -/
theorem fakeMutLoan {a : Option Lifetime} {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F w P A t) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.fakeMutLoan a w).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.fakeMutLoan a w).toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F (.fakeMutLoan a w) (.loan :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.fakeMutLoan a w).toBC t' →
          ArlRes_m329A D Δ Γ α β τ_p v_c F (.fakeMutLoan a w) (.loan :: P) A' t' :=
        fun A' t' h' hs => fakeMutLoan ihc n A' t' (by omega) hwf hs
      have hw : w.toBC.WellFormed D Δ := (BC.Ty.WellFormed.mutLoan_iff.mp (by simpa only [Value.toBC] using hwf)).1
      have hs := h
      cases h with
      | refl he =>
          subst he
          exact (ihc A _ hw (.refl rfl)).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutLoan rfl rfl .refl hc'
      | mutLoan h0 h1 hle hc =>
          simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutLoan rfl rfl hle hc'
      | mutLoanDeadLeft h0 h1 hd hc =>
          simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutLoanDeadLeft rfl rfl hd hc'
      | mutLoanRight h0 h1 hm => exact ArlRes_m329A.mutLoanRight ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact ArlRes_m329A.shrLoanRight ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact ArlRes_m329A.resLoanRight ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact ArlRes_m329A.resBorrowRight ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact ArlRes_m329A.rightForget ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact ArlRes_m329A.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm => exact ArlRes_m329A.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact ArlRes_m329A.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A visible shared loan's content. -/
theorem shrLoanVis {ℓ : LoanId} {a : Option Lifetime} {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F w P A t) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.shrLoan true ℓ a w).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.shrLoan true ℓ a w).toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F (.shrLoan true ℓ a w) (.loan :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.shrLoan true ℓ a w).toBC t' →
          ArlRes_m329A D Δ Γ α β τ_p v_c F (.shrLoan true ℓ a w) (.loan :: P) A' t' :=
        fun A' t' h' hs => shrLoanVis ihc n A' t' (by omega) hwf hs
      have hw : w.toBC.WellFormed D Δ := (BC.Ty.WellFormed.shrLoan_iff.mp (by simpa only [Value.toBC] using hwf)).1
      have hs := h
      cases h with
      | refl he =>
          subst he
          exact (ihc _ _ hw (.refl rfl)).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoan rfl rfl .refl hc'
      | shrLoan h0 h1 hle hc =>
          simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc _ _ hw hc).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoan rfl rfl hle hc'
      | shrLoanSubsumed h0 h1 hb hle hc =>
          simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoanSubsumed rfl rfl hb hle hc'
      | shrLoanDeadLeft h0 h1 hd hc =>
          simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoanDeadLeft rfl rfl hd hc'
      | mutLoanRight h0 h1 hm => exact ArlRes_m329A.mutLoanRight ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact ArlRes_m329A.shrLoanRight ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact ArlRes_m329A.resLoanRight ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact ArlRes_m329A.resBorrowRight ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact ArlRes_m329A.rightForget ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact ArlRes_m329A.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm => exact ArlRes_m329A.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact ArlRes_m329A.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A hidden shared loan is transparent to the view: the node's typing is its content's. -/
theorem shrLoanHid {ℓ : LoanId} {a : Option Lifetime} {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F w P A t) (A : BC.LftSet) (t : BC.Ty)
    (hwf : (Value.shrLoan false ℓ a w).toBC.WellFormed D Δ)
    (h : BC.SubtypeTF D Δ Γ A (Value.shrLoan false ℓ a w).toBC t) :
    ArlRes_m329A D Δ Γ α β τ_p v_c F (.shrLoan false ℓ a w) (.loan :: P) A t :=
  (ihc A t (by simpa only [Value.toBC] using hwf) (by simpa only [Value.toBC] using h)).child rfl
    fun _ hc' => by simpa only [Value.setChildTuD, Value.toBC] using hc'

/-- A crossed live reservation's content. -/
theorem resLoanIn (hD : D.WellFormed) {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime} {τp τf : BC.Ty}
    {w : Value} {vis : Bool} {τs : List BC.Ty} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F w P A t) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F (.resLoan true ℓ a₀ a τp w vis b₀ b τf τs) (.loan :: P)
        A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).toBC t' →
          ArlRes_m329A D Δ Γ α β τ_p v_c F (.resLoan true ℓ a₀ a τp w vis b₀ b τf τs)
            (.loan :: P) A' t' :=
        fun A' t' h' hs => resLoanIn hD ihc n A' t' (by omega) hwf hs
      obtain ⟨-, -, hwp, hw, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp (by simpa only [Value.toBC] using hwf)
      have hs := h
      cases h with
      | refl he =>
          subst he
          exact (ihc _ _ hw (.refl rfl)).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .resLoan rfl rfl .refl .refl (.refl rfl) hc' (.refl rfl) hwp
      | resLoan h0 h1 hge hle hp hc hf hwp' =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          exact (ihc _ _ hw hc).child rfl fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .resLoan rfl rfl hge hle hp hc' hf hwp'
      | resLoanLeft h0 hc1 hc2 hsub hce hf hm hwp' =>
          /- the content is typed in the core judgement below the guard `e`: made trans-free
             (the content's view is well formed), and the guard is well formed (compatible with
             the content, `BC.Compat.wellFormedL_iff`), so the rebuilt content keeps the
             compatibilities of Subtype-ReservedLoan-Left -/
          simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
          have hwe := ((BC.Compat.wellFormedL_iff hD hce (hw.closed _)).mp hw.toL).toWF
            ((BC.Compat.closed_iff hD hce).mp (hw.closed _))
          refine (ihc _ _ hw (hsub.toTransFree hD hw)).child rfl fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          have hce' : BC.Compat D c'.toBC _ := hc'.toSubtype.toCompat_target hD hwe
          exact .resLoanLeft rfl (hc1.trans (hce.trans hce'.symm)) ((hce'.trans hce.symm).trans hc2)
            hc'.toSubtype hce' hf hm hwp'
      | mutLoanRight h0 h1 hm => exact ArlRes_m329A.mutLoanRight ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact ArlRes_m329A.shrLoanRight ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact ArlRes_m329A.resLoanRight ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact ArlRes_m329A.resBorrowRight ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact ArlRes_m329A.rightForget ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact ArlRes_m329A.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm => exact ArlRes_m329A.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact ArlRes_m329A.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A tuple component. -/
theorem tuple {vs : List Value} {i : Nat} {c : Value} {P : PathElems} (hc : vs[i]? = some c)
    (ihc : ∀ A t, c.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A c.toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F c P A t) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.tuple vs).toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A (Value.tuple vs).toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F (.tuple vs) (.field i :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.tuple vs).toBC t' →
          ArlRes_m329A D Δ Γ α β τ_p v_c F (.tuple vs) (.field i :: P) A' t' :=
        fun A' t' h' hs => tuple hc ihc n A' t' (by omega) hwf hs
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hc).1
      have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hc).2
      have hw : c.toBC.WellFormed D Δ :=
        (BC.Ty.WellFormed.tuple_iff.mp (by simpa only [Value.toBC] using hwf)) _
          (List.mem_map_of_mem (List.mem_of_getElem? hc))
      have hcc : (Value.tuple vs).childAt (.field i) = some c := hc
      have hs := h
      cases h with
      | refl he =>
          subst he
          refine (ihc A _ hw (.refl rfl)).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          exact .tuple rfl rfl (by simp) fun j hj =>
            (listSet_m329A (τs' := vs.map Value.toBC) (fun j hj => ⟨hj, .refl rfl⟩)
              (by simpa using hi) (by simpa [hci] using hc') j hj).2
      | @tuple _ _ _ _ τs₀ τs' h0 h1 hlen hall =>
          simp only [Value.toBC, BC.Ty.tuple.injEq] at h0
          subst h0 h1
          have hi' : i < τs'.length := by simpa [← hlen] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          exact .tuple rfl rfl (by simpa using hlen) fun j hj =>
            (listSet_m329A (fun j hj => ⟨hlen ▸ hj, hall j hj⟩) hi' hc' j hj).2
      | mutLoanRight h0 h1 hm => exact ArlRes_m329A.mutLoanRight ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact ArlRes_m329A.shrLoanRight ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact ArlRes_m329A.resLoanRight ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact ArlRes_m329A.resBorrowRight ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact ArlRes_m329A.rightForget ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact ArlRes_m329A.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm => exact ArlRes_m329A.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact ArlRes_m329A.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A field of a constructed ADT value. -/
theorem cons {T : String} {nc : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat} {c : Value}
    {P : PathElems} (hc : vs[i]? = some c)
    (ihc : ∀ A t, c.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A c.toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F c P A t) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.adt T nc true hdr τs vs ηs ζ φ).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.adt T nc true hdr τs vs ηs ζ φ).toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F (.adt T nc true hdr τs vs ηs ζ φ) (.field i :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.adt T nc true hdr τs vs ηs ζ φ).toBC t' →
          ArlRes_m329A D Δ Γ α β τ_p v_c F (.adt T nc true hdr τs vs ηs ζ φ) (.field i :: P)
            A' t' :=
        fun A' t' h' hs => cons hc ihc n A' t' (by omega) hwf hs
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hc).1
      have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hc).2
      have hwf' := BC.Ty.WellFormed.cons_iff.mp (by simpa only [Value.toBC] using hwf)
      have hw : c.toBC.WellFormed D Δ :=
        hwf'.2.2 _ (List.mem_map_of_mem (List.mem_of_getElem? hc))
      have hcc : (Value.adt T nc true hdr τs vs ηs ζ φ).childAt (.field i) = some c := hc
      have hs := h
      cases h with
      | refl he =>
          subst he
          refine (ihc A _ hw (.refl rfl)).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          exact .cons rfl rfl rfl (fun _ _ => BC.Compat.refl) (by simp)
            (fun j hj =>
              (listSet_m329A (τs' := vs.map Value.toBC) (fun j hj => ⟨hj, .refl rfl⟩)
                (by simpa using hi) (by simpa [hci] using hc') j hj).2)
            (fun j hj => hwf'.1 _ (List.getElem_mem hj))
      | @cons _ _ _ _ T' n' τs₀ τs' υs₀ υs' h0 h1 hlenτ hcomp hlenυ hall hwfτ =>
          simp only [Value.toBC, BC.Ty.cons.injEq] at h0
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          have hi' : i < υs'.length := by simpa [← hlenυ] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          exact .cons rfl rfl hlenτ hcomp (by simpa using hlenυ)
            (fun j hj => (listSet_m329A (fun j hj => ⟨hlenυ ▸ hj, hall j hj⟩) hi' hc' j hj).2)
            hwfτ
      | @consAdt _ _ _ _ T' T_d n' αs' τs₀ τs' υs₀ τf hlen' h0 h1 hT hlα hlenτ hcomp hwfτ hn'
          hex hft hlenυ hall =>
          simp only [Value.toBC, BC.Ty.cons.injEq] at h0
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          have hi' : i < τf.length := by simpa [← hlenυ] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          exact .consAdt hlen' rfl rfl hT hlα hlenτ hcomp hwfτ hn' hex hft (by simpa using hlenυ)
            (fun j hj => (listSet_m329A (fun j hj => ⟨hlenυ ▸ hj, hall j hj⟩) hi' hc' j hj).2)
      | mutLoanRight h0 h1 hm => exact ArlRes_m329A.mutLoanRight ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact ArlRes_m329A.shrLoanRight ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact ArlRes_m329A.resLoanRight ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact ArlRes_m329A.resBorrowRight ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact ArlRes_m329A.rightForget ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact ArlRes_m329A.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm => exact ArlRes_m329A.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact ArlRes_m329A.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- The live branch of an if-then-else value. -/
theorem ite {s : SymbolicId} {b' : Bool} {w : Value} {τi τ : BC.Ty} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F w P A t) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.ifThenElse s b' w τi τ).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.ifThenElse s b' w τi τ).toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F (.ifThenElse s b' w τi τ) (.ifThenElse :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.ifThenElse s b' w τi τ).toBC t' →
          ArlRes_m329A D Δ Γ α β τ_p v_c F (.ifThenElse s b' w τi τ) (.ifThenElse :: P) A' t' :=
        fun A' t' h' hs => ite ihc n A' t' (by omega) hwf hs
      have hs := h
      cases b' with
      | true =>
          have hw : w.toBC.WellFormed D Δ :=
            (BC.Ty.WellFormed.ifThenElse_iff.mp
              (by simpa only [Value.toBC, ↓reduceIte] using hwf)).2.1
          cases h with
          | refl he =>
              subst he
              refine (ihc A _ hw (.refl rfl)).child rfl fun c' hc' => ?_
              simp only [Value.setChildTuD, Value.toBC, ↓reduceIte]
              exact .ifThenElse rfl rfl hc' (.refl rfl)
          | @ifThenElse _ _ _ _ τ₀ τ₁ τ'₀ τ'₁ s' h0 h1 h₀ h₁ =>
              simp only [Value.toBC, ↓reduceIte, BC.Ty.ifThenElse.injEq] at h0
              obtain ⟨rfl, rfl, rfl⟩ := h0
              subst h1
              refine (ihc A _ hw h₀).child rfl fun c' hc' => ?_
              simp only [Value.setChildTuD, Value.toBC, ↓reduceIte]
              exact .ifThenElse rfl rfl hc' h₁
          | mutLoanRight h0 h1 hm => exact ArlRes_m329A.mutLoanRight ih h0 h1 hm
          | shrLoanRight h0 h1 hm => exact ArlRes_m329A.shrLoanRight ih h0 h1 hm
          | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
              exact ArlRes_m329A.resLoanRight ih h1 hd hc1 hc2 hm hw1 hw2
          | resBorrowRight h1 hm hw => exact ArlRes_m329A.resBorrowRight ih h1 hm hw
          | mutLoanRightForget h0 h1 hk hf => exact ArlRes_m329A.rightForget ih hs h0 h1 hk hf
          | bot h0 h1 hf hcb hwb => exact ArlRes_m329A.bot hs h0 h1 hf hcb hwb
          | mutBorrowDeadRight h1 hd hf hpc hcm => exact ArlRes_m329A.mutBorrowDeadRight hs h1 hd hf hpc hcm
          | shrBorrowDeadRight h1 hd hf hcm => exact ArlRes_m329A.shrBorrowDeadRight hs h1 hd hf hcm
          | _ => simp_all [Value.toBC]
      | false =>
          have hw : w.toBC.WellFormed D Δ :=
            (BC.Ty.WellFormed.ifThenElse_iff.mp
              (by simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hwf)).2.2
          cases h with
          | refl he =>
              subst he
              refine (ihc A _ hw (.refl rfl)).child rfl fun c' hc' => ?_
              simp only [Value.setChildTuD, Value.toBC, Bool.false_eq_true, ↓reduceIte]
              exact .ifThenElse rfl rfl (.refl rfl) hc'
          | @ifThenElse _ _ _ _ τ₀ τ₁ τ'₀ τ'₁ s' h0 h1 h₀ h₁ =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.ifThenElse.injEq] at h0
              obtain ⟨rfl, rfl, rfl⟩ := h0
              subst h1
              refine (ihc A _ hw h₁).child rfl fun c' hc' => ?_
              simp only [Value.setChildTuD, Value.toBC, Bool.false_eq_true, ↓reduceIte]
              exact .ifThenElse rfl rfl h₀ hc'
          | mutLoanRight h0 h1 hm => exact ArlRes_m329A.mutLoanRight ih h0 h1 hm
          | shrLoanRight h0 h1 hm => exact ArlRes_m329A.shrLoanRight ih h0 h1 hm
          | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
              exact ArlRes_m329A.resLoanRight ih h1 hd hc1 hc2 hm hw1 hw2
          | resBorrowRight h1 hm hw => exact ArlRes_m329A.resBorrowRight ih h1 hm hw
          | mutLoanRightForget h0 h1 hk hf => exact ArlRes_m329A.rightForget ih hs h0 h1 hk hf
          | bot h0 h1 hf hcb hwb => exact ArlRes_m329A.bot hs h0 h1 hf hcb hwb
          | mutBorrowDeadRight h1 hd hf hpc hcm => exact ArlRes_m329A.mutBorrowDeadRight hs h1 hd hf hpc hcm
          | shrBorrowDeadRight h1 hd hf hcm => exact ArlRes_m329A.shrBorrowDeadRight hs h1 hd hf hcm
          | _ => simp_all [Value.toBC]

end ArlDesc_m329A

/-! ### The descent -/

section Main

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- **The descent of a typing along a loan-spine path to a live reservation** (round m329A): the
    descent state at the reservation (`ArlGoal_m329A`) or a stop tied to the derivation
    (`ArlEsc_m329A`). -/
theorem arlDesc_m329A (hD : D.WellFormed) {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {v_c : Value} {vis : Bool} {τs_l : List BC.Ty} :
    ∀ (P : PathElems) (v : Value), v.LoanSpineAlong false P →
      Read v P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) →
      ∀ (A : BC.LftSet) (t : BC.Ty), v.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A v.toBC t →
        ArlRes_m329A D Δ Γ α β τ_p v_c (latestFuture τ_f τs_l) v P A t
  | [], v, _, hr, A, t, _, h => by
      cases Read.det hr (.base rfl rfl)
      exact ArlDesc_m329A.leaf _ A t (Nat.lt_succ_self _) h
  | e :: P, v, hP, hr, A, t, hwf, h => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ArlDesc_m329A.box (fun A t hw hs => arlDesc_m329A hD P _ hP hcr A t hw hs) _ A t
                (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | mutBorrow ℓ' a₀ a τp0 τp w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ArlDesc_m329A.mutBorrow (fun A t hw hs => arlDesc_m329A hD P _ hP hcr A t hw hs)
                _ A t (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | fakeMutLoan a w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ArlDesc_m329A.fakeMutLoan
                (fun A t hw hs => arlDesc_m329A hD P _ hP hcr A t hw hs) _ A t (Nat.lt_succ_self _)
                hwf h
          | _ => exact hP.elim
      | shrLoan vis' ℓ' a w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              cases vis' with
              | true =>
                  exact ArlDesc_m329A.shrLoanVis
                    (fun A t hw hs => arlDesc_m329A hD P _ hP hcr A t hw hs) _ A t
                    (Nat.lt_succ_self _) hwf h
              | false =>
                  exact ArlDesc_m329A.shrLoanHid
                    (fun A t hw hs => arlDesc_m329A hD P _ hP hcr A t hw hs) A t hwf h
          | _ => exact hP.elim
      | resLoan res ℓ' a₀ a τp w vis' b₀ b τf τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  exact ArlDesc_m329A.resLoanIn hD
                    (fun A t hw hs => arlDesc_m329A hD P _ hP hcr A t hw hs) _ A t
                    (Nat.lt_succ_self _) hwf h
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b' w τi τ =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ArlDesc_m329A.ite (fun A t hw hs => arlDesc_m329A hD P _ hP hcr A t hw hs) _ A t
                (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP'⟩ := hP
              simp only [Value.childAt] at hc
              rw [hc] at hw
              cases hw
              exact ArlDesc_m329A.tuple hc (fun A t hw hs => arlDesc_m329A hD P _ hP' hcr A t hw hs)
                _ A t (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | adt T n cn hdr τs vs ηs ζ φ =>
          cases cn with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hP'⟩ := hP
                  simp only [Value.childAt] at hc
                  rw [hc] at hw
                  cases hw
                  exact ArlDesc_m329A.cons hc
                    (fun A t hw hs => arlDesc_m329A hD P _ hP' hcr A t hw hs) _ A t
                    (Nat.lt_succ_self _) hwf h
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | activatedResBorrow | activatedResLoan =>
          cases e with
          | loan => exact absurd hP.1 Bool.false_ne_true
          | _ => exact hP.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
      | bot | fnPtr =>
          cases e with
          | _ => exact hP.elim

end Main

end BorrowCheck.LLBCA
