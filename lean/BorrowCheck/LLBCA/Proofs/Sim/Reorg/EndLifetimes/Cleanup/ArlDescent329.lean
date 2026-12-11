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

/-- Proof-only (merge m637A): the lookups of a set of variants whose present variant `n` is
    replaced: the new list at `n`, the old set elsewhere. -/
theorem lookupSet_m637A {V : List (Option (List BC.Ty))} {n m : Nat} {us₀ us₁ μs : List BC.Ty}
    (hn : n < V.length) (h : BC.Variants.lookup (V.set n (some us₁)) m = some μs) :
    (m = n ∧ μs = us₁) ∨ (m ≠ n ∧ BC.Variants.lookup (V.set n (some us₀)) m = some μs) := by
  by_cases hmn : m = n
  · subst hmn
    rw [BC.Variants.lookup_set_self hn] at h
    exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [BC.Variants.lookup_set_ne hmn] at h
    exact .inr ⟨hmn, by rw [BC.Variants.lookup_set_ne hmn]; exact h⟩

/-- Proof-only (merge m637A): a set of variants below a set of variants stays below it after its
    variants are replaced by variants below those of the target (Subtype-Variants). -/
theorem coreVariants_m637A (hD : D.WellFormed) {A : BC.LftSet} {T : String}
    {τs τs' : List BC.Ty} {V₀ V₁ V' : List (Option (List BC.Ty))}
    (h : BC.Subtype D Δ Γ A (.variants T τs V₀) (.variants T τs' V'))
    (hw : (BC.Ty.variants T τs V₀).WellFormed D Δ) (hlenV : V₁.length = V₀.length)
    (hnone : ∀ m, BC.Variants.lookup V₁ m ≠ none → BC.Variants.lookup V' m ≠ none)
    (hlen : ∀ m μs μs', BC.Variants.lookup V₁ m = some μs ∧ BC.Variants.lookup V' m = some μs' →
      μs.length = μs'.length)
    (hf : ∀ m μs μs', BC.Variants.lookup V₁ m = some μs ∧ BC.Variants.lookup V' m = some μs' →
      ∀ k (hk : k < μs.length) (hk' : k < μs'.length), BC.Subtype D Δ Γ A μs[k] μs'[k]) :
    BC.Subtype D Δ Γ A (.variants T τs V₁) (.variants T τs' V') := by
  have hw' := h.wf_fwd hD hw
  obtain ⟨-, ⟨T_d, hd, hτlen, hVlen', hflen, hfcompat⟩, -⟩ :=
    BC.Ty.WellFormedL.variants_iff.mp hw'.toL
  obtain ⟨-, ⟨T_d₀, hd₀, -, hVlen₀, -, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw.toL
  obtain rfl := hd₀.unique hd
  obtain ⟨hτs', -⟩ := BC.Ty.WellFormed.variants_inv hw'
  obtain ⟨hτs, -⟩ := BC.Ty.WellFormed.variants_inv hw
  have hshape := (h.toCompat hD hw).toShape
  simp only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] at hshape
  have hlenτ : τs.length = τs'.length := by simpa using congrArg List.length hshape
  refine .variants rfl rfl hd hlenτ hτlen.symm (fun j hj => ?_) (by omega) hVlen'.symm hnone hlen
    hf rfl (fun m μs' hm => (hflen m μs' hm.2).symm)
    (fun m μs' hm k hk hk' => hfcompat m μs' hm.2 k hk hk')
  refine BC.Compat.ofShape (hτs _ (List.getElem_mem hj)) (hτs' _ (List.getElem_mem (hlenτ ▸ hj))) ?_
  have := congrArg (fun l => l[j]?) hshape
  simpa [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (hlenτ ▸ hj)] using this

/-- Proof-only (merge m637A): a set of variants below a folded ADT stays below it after its
    variants are replaced by variants below the declared fields (Subtype-Variants-Adt). -/
theorem coreVariantsAdt_m637A (hD : D.WellFormed) {A : BC.LftSet} {T : String}
    {T_d : BC.TypeDecl} {τs τs' : List BC.Ty} {αs' : List (Option Lifetime)}
    {V₀ V₁ : List (Option (List BC.Ty))}
    (h : BC.Subtype D Δ Γ A (.variants T τs V₀) (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hw : (BC.Ty.variants T τs V₀).WellFormed D Δ) (hlenV : V₁.length = V₀.length)
    (hd : D.HasTypeDecl T T_d)
    (hex : ∀ m υs, BC.Variants.lookup V₁ m = some υs → T_d.ctorExists m = [])
    (hlen : ∀ m υs, BC.Variants.lookup V₁ m = some υs →
      υs.length = (T_d.fieldTypes m αs' τs').length)
    (hf : ∀ m υs, BC.Variants.lookup V₁ m = some υs →
      ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes m αs' τs').length),
        BC.Subtype D Δ Γ A υs[k] (T_d.fieldTypes m αs' τs')[k]) :
    BC.Subtype D Δ Γ A (.variants T τs V₁) (.adt T (αs'.map BC.LftVar.ofOpt) τs') := by
  have hw' := h.wf_fwd hD hw
  obtain ⟨⟨T_d', hd', hlft, harity⟩, hτs', -⟩ := BC.Ty.WellFormed.adt_iff.mp hw'
  obtain rfl := hd.unique hd'
  obtain ⟨-, ⟨T_d₀, hd₀, -, hVlen₀, -, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw.toL
  obtain rfl := hd.unique hd₀
  obtain ⟨hτs, -⟩ := BC.Ty.WellFormed.variants_inv hw
  have hshape := (h.toCompat hD hw).toShape
  simp only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] at hshape
  have hlenτ : τs.length = τs'.length := by simpa using congrArg List.length hshape
  refine .variantsAdt rfl rfl hd (by simpa using hlft.symm) hlenτ harity.symm (fun j hj => ?_)
    (by omega) hex rfl (fun m υs hm => ?_) (fun m υs hm k hk hk' => ?_)
  · refine BC.Compat.ofShape (hτs _ (List.getElem_mem hj))
      (hτs' _ (List.getElem_mem (hlenτ ▸ hj))) ?_
    have := congrArg (fun l => l[j]?) hshape
    simpa [List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hlenτ ▸ hj)] using this
  · rw [hlen m υs hm]
    simp [BC.TypeDecl.fieldTypes, BC.Constructor.types]
  · have hkf : k < (T_d.fieldTypes m αs' τs').length := by
      simpa [BC.TypeDecl.fieldTypes, BC.Constructor.types] using hk'
    rw [← BC.TypeDecl.getElem_fieldTypes hkf]
    exact hf m υs hm k hk hkf

/-- Proof-only (merge m637A): a set of variants with at most the variant `n'` below the
    constructor application `n'` stays below it after that variant is replaced by fields below the
    target's (Subtype-Variants-Cons). -/
theorem coreVariantsCons_m637A (hD : D.WellFormed) {A : BC.LftSet} {T : String} {n' : Nat}
    {τs τs' υs υs' : List BC.Ty} {V₀ V₁ : List (Option (List BC.Ty))}
    (h : BC.Subtype D Δ Γ A (.variants T τs V₀) (.cons T n' τs' υs'))
    (hw : (BC.Ty.variants T τs V₀).WellFormed D Δ) (hlenV : V₁.length = V₀.length)
    (hn : BC.Variants.lookup V₁ n' = some υs) (hnone : ∀ m, m ≠ n' → BC.Variants.lookup V₁ m = none)
    (hlenυ : υs.length = υs'.length)
    (hf : ∀ k (hk : k < υs.length), BC.Subtype D Δ Γ A υs[k] (υs'[k]'(hlenυ ▸ hk))) :
    BC.Subtype D Δ Γ A (.variants T τs V₁) (.cons T n' τs' υs') := by
  have hw' := h.wf_fwd hD hw
  obtain ⟨hτs', -, -⟩ := BC.Ty.WellFormed.cons_iff.mp hw'
  obtain ⟨-, ⟨T_d₀, hd₀, -, hVlen₀, -, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hw.toL
  obtain ⟨hτs, -⟩ := BC.Ty.WellFormed.variants_inv hw
  have hshape := (h.toCompat hD hw).toShape
  simp only [BC.Ty.shape, BC.Shape.adt.injEq, true_and] at hshape
  have hlenτ : τs.length = τs'.length := by simpa using congrArg List.length hshape
  refine .variantsCons rfl rfl hd₀ (by omega) hlenτ (fun j hj => ?_) hn hnone hlenυ hf
  refine BC.Compat.ofShape (hτs _ (List.getElem_mem hj))
    (hτs' _ (List.getElem_mem (hlenτ ▸ hj))) ?_
  have := congrArg (fun l => l[j]?) hshape
  simpa [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (hlenτ ▸ hj)] using this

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
theorem cons (hD : D.WellFormed) {T : String} {nc : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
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
        fun A' t' h' hs => cons hD hc ihc n A' t' (by omega) hwf hs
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
      | @consVariants _ _ _ _ T' n' τs₀ τs' υs₀ υs' V' h0 h1 hcore hlk hlenυ hall =>
          simp only [Value.toBC, BC.Ty.cons.injEq] at h0
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [Value.toBC] at hcore
          have hi' : i < υs'.length := by simpa [← hlenυ] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          have hlen' : ((vs.set i c').map Value.toBC).length = υs'.length := by simpa using hlenυ
          have hf := listSet_m329A (fun j hj => ⟨hlenυ ▸ hj, hall j hj⟩) hi' hc'
          exact .consVariants rfl rfl
            (hcore.cons_variants_fields hD (by simpa only [Value.toBC] using hwf) hlk hlen'
              fun k hk _ => (hf k hk).2.toSubtype)
            hlk hlen' fun k hk => (hf k hk).2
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

/-- Proof-only (merge m637A): a set of variants below a set of variants, its present variant
    `nv` replaced by fields below the target's (Subtype-Variants, trans-free). -/
theorem tfVariantsSet_m637A (hD : D.WellFormed) {A : BC.LftSet} {T : String}
    {τs τs' : List BC.Ty} {V V' : List (Option (List BC.Ty))} {nv : Nat}
    {us₀ us₁ μs' : List BC.Ty} (hnV : nv < V.length)
    (hwf : (BC.Ty.variants T τs (V.set nv (some us₀))).WellFormed D Δ)
    (hcore : BC.Subtype D Δ Γ A (.variants T τs (V.set nv (some us₀))) (.variants T τs' V'))
    (hnone : ∀ m, BC.Variants.lookup (V.set nv (some us₀)) m ≠ none →
      BC.Variants.lookup V' m ≠ none)
    (hlen : ∀ m μs μs'', BC.Variants.lookup (V.set nv (some us₀)) m = some μs ∧
      BC.Variants.lookup V' m = some μs'' → μs.length = μs''.length)
    (hall : ∀ m μs μs'', BC.Variants.lookup (V.set nv (some us₀)) m = some μs ∧
      BC.Variants.lookup V' m = some μs'' →
        ∀ k (hk : k < μs.length) (hk' : k < μs''.length), BC.SubtypeTF D Δ Γ A μs[k] μs''[k])
    (hμ' : BC.Variants.lookup V' nv = some μs') (hlen₁ : us₁.length = μs'.length)
    (hf : ∀ k (hk : k < us₁.length), ∃ hk' : k < μs'.length, BC.SubtypeTF D Δ Γ A us₁[k] μs'[k]) :
    BC.SubtypeTF D Δ Γ A (.variants T τs (V.set nv (some us₁))) (.variants T τs' V') := by
  have hnone' : ∀ m, BC.Variants.lookup (V.set nv (some us₁)) m ≠ none →
      BC.Variants.lookup V' m ≠ none := by
    intro m hm
    by_cases hmn : m = nv
    · subst hmn
      rw [hμ']
      exact Option.some_ne_none _
    · rw [BC.Variants.lookup_set_ne hmn] at hm
      exact hnone m (by rwa [BC.Variants.lookup_set_ne hmn])
  have hlen' : ∀ m μs μs'', BC.Variants.lookup (V.set nv (some us₁)) m = some μs ∧
      BC.Variants.lookup V' m = some μs'' → μs.length = μs''.length := by
    rintro m μs μs'' ⟨h1, h2⟩
    rcases lookupSet_m637A (us₀ := us₀) hnV h1 with ⟨rfl, rfl⟩ | ⟨-, h1'⟩
    · rw [hμ'] at h2
      cases h2
      exact hlen₁
    · exact hlen m μs μs'' ⟨h1', h2⟩
  have hall' : ∀ m μs μs'', BC.Variants.lookup (V.set nv (some us₁)) m = some μs ∧
      BC.Variants.lookup V' m = some μs'' →
        ∀ k (hk : k < μs.length) (hk' : k < μs''.length), BC.SubtypeTF D Δ Γ A μs[k] μs''[k] := by
    rintro m μs μs'' ⟨h1, h2⟩ k hk hk'
    rcases lookupSet_m637A (us₀ := us₀) hnV h1 with ⟨rfl, rfl⟩ | ⟨-, h1'⟩
    · rw [hμ'] at h2
      cases h2
      exact (hf k hk).2
    · exact hall m μs μs'' ⟨h1', h2⟩ k hk hk'
  exact .variants rfl rfl (coreVariants_m637A hD hcore hwf (by simp) hnone' hlen'
    fun m μs μs'' hm k hk hk' => (hall' m μs μs'' hm k hk hk').toSubtype) hnone' hlen' hall'

/-- A field of the present variant of a set of variants (merge m637A). -/
theorem variants (hD : D.WellFormed) {T : String} {nv : Nat} {τs : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} {i : Nat} {c : Value} {P : PathElems}
    (hc : vs[i]? = some c) (hnV : nv < V.length)
    (ihc : ∀ A t, c.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A c.toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F c P A t) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.variants T nv τs vs V).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.variants T nv τs vs V).toBC t →
      ArlRes_m329A D Δ Γ α β τ_p v_c F (.variants T nv τs vs V) (.field i :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.variants T nv τs vs V).toBC t' →
          ArlRes_m329A D Δ Γ α β τ_p v_c F (.variants T nv τs vs V) (.field i :: P) A' t' :=
        fun A' t' h' hs => variants hD hc hnV ihc n A' t' (by omega) hwf hs
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hc).1
      have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hc).2
      have hwf' : (BC.Ty.variants T τs (V.set nv (some (vs.map Value.toBC)))).WellFormed D Δ := by
        simpa only [Value.toBC] using hwf
      have hW0 : BC.Variants.lookup (V.set nv (some (vs.map Value.toBC))) nv =
          some (vs.map Value.toBC) := BC.Variants.lookup_set_self hnV
      have hW1 : ∀ c' : Value, BC.Variants.lookup (V.set nv (some ((vs.set i c').map Value.toBC)))
          nv = some ((vs.set i c').map Value.toBC) := fun _ => BC.Variants.lookup_set_self hnV
      have hw : c.toBC.WellFormed D Δ := by
        have := (BC.Ty.WellFormed.variants_inv hwf').2 nv _ hW0 i (by simpa using hi)
        simpa [hci] using this
      have hcc : (Value.variants T nv τs vs V).childAt (.field i) = some c := hc
      have hs := h
      cases h with
      | refl he =>
          subst he
          refine (ihc A _ hw (.refl rfl)).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          exact tfVariantsSet_m637A hD hnV hwf' .refl (fun _ hm => hm)
            (fun m μs μs'' ⟨h1, h2⟩ => by rw [h1] at h2; cases h2; rfl)
            (fun m μs μs'' ⟨h1, h2⟩ k _ _ => by rw [h1] at h2; cases h2; exact .refl rfl)
            hW0 (by simp)
            (listSet_m329A (τs' := vs.map Value.toBC) (fun j hj => ⟨hj, .refl rfl⟩)
              (by simpa using hi) (by simpa [hci] using hc'))
      | @variants _ _ _ _ T' τs₀ τs' V₀ V' h0 h1 hcore hnone hlen hall =>
          simp only [Value.toBC, BC.Ty.variants.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [Value.toBC] at hcore
          obtain ⟨μs', hμ'⟩ := Option.ne_none_iff_exists'.mp
            (hnone nv (by rw [hW0]; exact Option.some_ne_none _))
          have hlenμ := hlen nv _ _ ⟨hW0, hμ'⟩
          have hi' : i < μs'.length := by simpa [← hlenμ] using hi
          have hsub := hall nv _ _ ⟨hW0, hμ'⟩ i (by simpa using hi) hi'
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          exact tfVariantsSet_m637A hD hnV hwf' hcore hnone hlen hall hμ' (by simpa using hlenμ)
            (listSet_m329A (fun j hj => ⟨hlenμ ▸ hj, hall nv _ _ ⟨hW0, hμ'⟩ j hj _⟩) hi' hc')
      | @variantsAdt _ _ _ _ T' T_d αs' τs₀ τs' V₀ h0 h1 hcore hd hex hlen hall =>
          simp only [Value.toBC, BC.Ty.variants.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [Value.toBC] at hcore
          have hlenμ := hlen nv _ hW0
          have hi' : i < (T_d.fieldTypes nv αs' τs').length := by simpa [← hlenμ] using hi
          have hsub := hall nv _ hW0 i (by simpa using hi) hi'
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          have hf := listSet_m329A (fun j hj => ⟨hlenμ ▸ hj, hall nv _ hW0 j hj _⟩) hi' hc'
          have hex' : ∀ m υs, BC.Variants.lookup (V.set nv (some ((vs.set i c').map Value.toBC))) m
              = some υs → T_d.ctorExists m = [] := fun m υs h1 => by
            rcases lookupSet_m637A (us₀ := vs.map Value.toBC) hnV h1 with ⟨rfl, -⟩ | ⟨-, h1'⟩
            · exact hex _ _ hW0
            · exact hex m υs h1'
          have hlen' : ∀ m υs, BC.Variants.lookup (V.set nv (some ((vs.set i c').map Value.toBC)))
              m = some υs → υs.length = (T_d.fieldTypes m αs' τs').length := fun m υs h1 => by
            rcases lookupSet_m637A (us₀ := vs.map Value.toBC) hnV h1 with ⟨rfl, rfl⟩ | ⟨-, h1'⟩
            · simpa using hlenμ
            · exact hlen m υs h1'
          have hall' : ∀ m υs, BC.Variants.lookup
              (V.set nv (some ((vs.set i c').map Value.toBC))) m = some υs →
              ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes m αs' τs').length),
                BC.SubtypeTF D Δ Γ A υs[k] (T_d.fieldTypes m αs' τs')[k] :=
            fun m υs h1 k hk hk' => by
              rcases lookupSet_m637A (us₀ := vs.map Value.toBC) hnV h1 with ⟨rfl, rfl⟩ | ⟨-, h1'⟩
              · exact (hf k hk).2
              · exact hall m υs h1' k hk hk'
          exact .variantsAdt rfl rfl (coreVariantsAdt_m637A hD hcore hwf' (by simp) hd hex' hlen'
            fun m υs hm k hk hk' => (hall' m υs hm k hk hk').toSubtype) hd hex' hlen' hall'
      | @variantsStruct _ _ _ _ T' T_d τs₀ τs' υs' V₀ h0 h1 hcore hd hone hex0 hlen hall =>
          simp only [Value.toBC, BC.Ty.variants.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [Value.toBC] at hcore
          obtain ⟨-, ⟨T_d₀, hd₀, -, hVlen₀, -, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hwf'.toL
          obtain rfl := hd.unique hd₀
          have hV1 : V.length = 1 := by
            simp only [List.length_set] at hVlen₀
            omega
          have hnv0 : nv = 0 := by omega
          subst hnv0
          have hlenμ := hlen _ hW0
          have hi' : i < υs'.length := by simpa [← hlenμ] using hi
          have hsub := hall _ hW0 i (by simpa using hi) hi'
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          have hf := listSet_m329A (fun j hj => ⟨hlenμ ▸ hj, hall _ hW0 j hj _⟩) hi' hc'
          have hlen₁ : ((vs.set i c').map Value.toBC).length = υs'.length := by simpa using hlenμ
          have hnone' : ∀ m, m ≠ 0 →
              BC.Variants.lookup (V.set 0 (some ((vs.set i c').map Value.toBC))) m = none :=
            fun m hm => by
              have hle : (V.set 0 (some ((vs.set i c').map Value.toBC))).length ≤ m := by
                simp only [List.length_set]
                omega
              unfold BC.Variants.lookup
              rw [List.getElem?_eq_none hle]
              rfl
          exact .variantsStruct rfl rfl
            (coreVariantsCons_m637A hD hcore hwf' (by simp) (hW1 c') hnone' hlen₁
              fun k hk => (hf k hk).2.toSubtype)
            hd hone hex0 (fun ws hws => by rw [hW1 c'] at hws; cases hws; exact hlen₁)
            (fun ws hws k hk _ => by rw [hW1 c'] at hws; cases hws; exact (hf k hk).2)
      | @variantsCons _ _ _ _ T' n' τs₀ τs' υs' V₀ h0 h1 hcore hnone hlen hall =>
          simp only [Value.toBC, BC.Ty.variants.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [Value.toBC] at hcore
          have hn' : nv = n' := by
            by_contra hne
            rw [hnone nv hne] at hW0
            cases hW0
          subst hn'
          have hlenμ := hlen _ hW0
          have hi' : i < υs'.length := by simpa [← hlenμ] using hi
          have hsub := hall _ hW0 i (by simpa using hi) hi'
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc fun c' hc' => ?_
          simp only [Value.setChildTuD, Value.toBC]
          have hf := listSet_m329A (fun j hj => ⟨hlenμ ▸ hj, hall _ hW0 j hj _⟩) hi' hc'
          have hlen₁ : ((vs.set i c').map Value.toBC).length = υs'.length := by simpa using hlenμ
          have hnone' : ∀ m, m ≠ nv →
              BC.Variants.lookup (V.set nv (some ((vs.set i c').map Value.toBC))) m = none :=
            fun m hm => (BC.Variants.lookup_set_ne hm).trans
              ((BC.Variants.lookup_set_ne (x := some (vs.map Value.toBC)) hm).symm.trans
                (hnone m hm))
          exact .variantsCons rfl rfl
            (coreVariantsCons_m637A hD hcore hwf' (by simp) (hW1 c') hnone' hlen₁
              fun k hk => (hf k hk).2.toSubtype)
            hnone' (fun ws hws => by rw [hW1 c'] at hws; cases hws; exact hlen₁)
            (fun ws hws k hk _ => by rw [hW1 c'] at hws; cases hws; exact (hf k hk).2)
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
                  exact ArlDesc_m329A.cons hD hc
                    (fun A t hw hs => arlDesc_m329A hD P _ hP' hcr A t hw hs) _ A t
                    (Nat.lt_succ_self _) hwf h
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | variants T nv τs vs V =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP'⟩ := hP
              simp only [Value.childAt] at hc
              rw [hc] at hw
              cases hw
              by_cases hnV : nv < V.length
              · exact ArlDesc_m329A.variants hD hc hnV
                  (fun A t hw hs => arlDesc_m329A hD P _ hP' hcr A t hw hs) _ A t
                  (Nat.lt_succ_self _) hwf h
              · /- The actual constructor is not among the variants: the fields are not seen by the
                  type, the descent stops at the reservation (Subtype-Refl). -/
                refine .inr ⟨.field i :: P, [], _, A, _, by simp, hr, .refl rfl, fun _ _ _ hw' => ?_,
                  .inr (.inr (.inr (.inr ⟨rfl, _, _, _, _, _, by simp only [Value.toBC]; rfl, .inl rfl⟩)))⟩
                obtain ⟨c₀, c', -, -, rfl⟩ := Write.cons_tuD hw'
                simpa only [Value.setChildTuD, Value.toBC,
                  List.set_eq_of_length_le (Nat.le_of_not_lt hnV)] using h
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
