module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIndex87b
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIndex91b

@[expose] public section

/-! # The value side of the index lemma (round m91D)

Proof-only (`reports/bc3-wD-m91.md`; continues `reports/bc3-wD-m87.md`). The value-side
hypothesis `Env.FieldsUnc_m87D` of round m87D asks that the view of every field of a folded
structure has no covered index reader (`BC.Ty.Unc_m87D`) at the node's value index. This file
proves it by an induction on the field value, from:

* the absence of a covered visible shared loan on the loan spines of the fields (the premise
  `¬ Env.CoveredShrIn_m81D` already present in `Env.FieldsUnc_m87D`);
* corner (c2), the explicit hypothesis `Env.StoredUnc_m91D`: the BC types stored in a node of a
  loan spine and shown in its view (`Value.Stored_m91D`: futures of loans, promises of
  reservations, the activated reservations' stored types, the inactive branch of a conditional)
  have no covered index reader, at the node's value index filtered as the view filters it;
* corner (c3), the explicit hypothesis `Env.FoldTyUnc_m91D`: the view of a deeper nested fold on a
  loan spine has no covered index reader at its value index.

The current types of dead, pinned and cyclic mutable borrows and of activated reserved loans are
**not** corners: their lifetime is dead (well-formedness), so the filtered set covers nothing
(`BC.LftSet.Covers_m87D`). Function pointers carry nothing (their visible type is a function
pointer type). Below a borrow `MB(α₀, α)` or a reserved loan the view filters at the current
lifetime `α`, the value index at the initial `α₀`, and `α ≤ α₀` (well-formedness). -/

namespace BorrowCheck.BC

/-! ## Covers -/

/-- Proof-only (round m91D): **`B` covers no more than `C`** (on lifetimes that are not dead). -/
def LftSet.CovSub_m91D (Γ : LftCtx) (B C : LftSet) : Prop :=
  ∀ a, ¬ LftDead Γ a → LftSet.Covers_m87D Γ B a → LftSet.Covers_m87D Γ C a

theorem LftSet.CovSub_m91D.refl {Γ : LftCtx} {B : LftSet} : LftSet.CovSub_m91D Γ B B :=
  fun _ _ h => h

theorem LftSet.CovSub_m91D.insert {Γ : LftCtx} {B C : LftSet} (h : LftSet.CovSub_m91D Γ B C)
    (α : Option Lifetime) : LftSet.CovSub_m91D Γ B (Insert.insert α C) := by
  intro a ha hc
  obtain ⟨g, hg, hag, hgd⟩ := h a ha hc
  exact ⟨g, Finset.mem_insert_of_mem hg, hag, hgd⟩

/-- Filtering at `μ ≤ ν` keeps the relation. -/
theorem LftSet.CovSub_m91D.filterLe {Γ : LftCtx} {B C : LftSet} (h : LftSet.CovSub_m91D Γ B C)
    {μ ν : Option Lifetime} (hle : LftLe Γ μ ν) :
    LftSet.CovSub_m91D Γ (LftSet.filterLe Γ μ B) (LftSet.filterLe Γ ν C) := by
  intro a ha ⟨δ, hδ, haδ, hδd⟩
  obtain ⟨-, hδμ, g, hg, hδg⟩ := LftSet.mem_filterLe.mp hδ
  have hgd : ¬ LftDead Γ g := fun hgd => hδd (hgd.leDead hδg)
  obtain ⟨g₀, hg₀, hag₀, -⟩ := h a ha ⟨g, hg, haδ.trans hδg, hgd⟩
  have hlive : LftLiveOpt Γ a := by
    by_contra hn
    exact ha (LftDead.of_not_liveNonempty hn)
  exact ⟨a, LftSet.mem_filterLe.mpr ⟨hlive, (haδ.trans hδμ).trans hle, g₀, hg₀, hag₀⟩,
    LftLe.refl, ha⟩

/-- A filtered set covers no more than the set. -/
theorem LftSet.covSub_filterLe_self_m91D {Γ : LftCtx} {B : LftSet} (μ : Option Lifetime) :
    LftSet.CovSub_m91D Γ (LftSet.filterLe Γ μ B) B := by
  intro a _ ⟨δ, hδ, haδ, hδd⟩
  obtain ⟨-, -, g, hg, hδg⟩ := LftSet.mem_filterLe.mp hδ
  exact ⟨g, hg, haδ.trans hδg, fun hgd => hδd (hgd.leDead hδg)⟩

/-- A set filtered at a dead lifetime covers nothing. -/
theorem LftSet.not_covers_filterLe_dead_m91D {Γ : LftCtx} {B : LftSet} {μ : Option Lifetime}
    (hd : LftDead Γ μ) (a : Option Lifetime) :
    ¬ LftSet.Covers_m87D Γ (LftSet.filterLe Γ μ B) a := by
  rintro ⟨δ, hδ, -, hδd⟩
  obtain ⟨-, hδμ, -⟩ := LftSet.mem_filterLe.mp hδ
  exact hδd (hd.leDead hδμ)

/-- Along a path, the accumulated set covers no more than the starting one. -/
theorem Ty.ReachShr_m87D.covSub_m91D {D : DeclCtx} {Γ : LftCtx} {B : LftSet} {τ : Ty}
    {B' : LftSet} {β : Option LftVar} (h : Ty.ReachShr_m87D D Γ B τ B' β) :
    LftSet.CovSub_m91D Γ B' B := by
  induction h with
  | here => exact LftSet.CovSub_m91D.refl
  | shrLoan _ ih => exact ih
  | mutLoan _ ih => exact ih
  | mutBorrow _ ih => exact fun a ha hc => LftSet.covSub_filterLe_self_m91D _ a ha (ih a ha hc)
  | resLoanC _ ih => exact fun a ha hc => LftSet.covSub_filterLe_self_m91D _ a ha (ih a ha hc)
  | resLoanF _ ih => exact ih
  | resBorrow _ ih => exact fun a ha hc => LftSet.covSub_filterLe_self_m91D _ a ha (ih a ha hc)
  | box _ ih => exact ih
  | tuple _ _ ih => exact ih
  | cons _ _ ih => exact ih
  | adt _ _ _ ih => exact ih
  | iteL _ ih => exact ih
  | iteR _ ih => exact ih

namespace Ty.Unc_m87D

variable {D : DeclCtx} {Γ : LftCtx} {B : LftSet}

/-- **Monotonicity**: no covered reader at `C` gives none at a set covering no more. -/
theorem mono_m91D {C : LftSet} {τ : Ty} (h : Ty.Unc_m87D D Γ C τ)
    (hBC : LftSet.CovSub_m91D Γ B C) : Ty.Unc_m87D D Γ B τ := by
  intro B' β hr
  obtain ⟨C', hr', hc⟩ := hr.back (Γ' := Γ) ⟨fun _ h => h, fun _ _ _ h => h⟩ (B₁ := C) hBC
  by_cases hd : LftDead Γ (LftVar.toFree? β)
  · exact Or.inl hd
  · refine Or.inr fun hcov => ?_
    rcases h C' β hr' with h' | h'
    · exact hd h'
    · exact h' (hc _ hd hcov)

/-- A set covering nothing has no covered reader. -/
theorem ofNoCover_m91D {τ : Ty} (h : ∀ a, ¬ LftSet.Covers_m87D Γ B a) :
    Ty.Unc_m87D D Γ B τ := by
  intro B' β hr
  by_cases hd : LftDead Γ (LftVar.toFree? β)
  · exact Or.inl hd
  · exact Or.inr fun hcov => h _ (hr.covSub_m91D _ hd hcov)

theorem shrLoan_m91D {α : Option LftVar} {τ : Ty}
    (hα : LftDead Γ (LftVar.toFree? α) ∨ ¬ LftSet.Covers_m87D Γ B (LftVar.toFree? α))
    (h : Ty.Unc_m87D D Γ B τ) : Ty.Unc_m87D D Γ B (.shrLoan α τ) := by
  intro B' β hr
  cases hr with
  | here => exact hα
  | shrLoan hr => exact h B' β hr

theorem resLoan_m91D {α β : Option LftVar} {τ_p τ_c τ_f : Ty}
    (hc : Ty.Unc_m87D D Γ (LftSet.filterLe Γ (LftVar.toFree? α) B) τ_c)
    (hf : Ty.Unc_m87D D Γ B τ_f) : Ty.Unc_m87D D Γ B (.resLoan α τ_p τ_c β τ_f) := by
  intro B' γ hr
  cases hr with
  | resLoanC hr => exact hc B' γ hr
  | resLoanF hr => exact hf B' γ hr

theorem resBorrow_m91D {α β : Option LftVar} {τ_p τ_f : Ty}
    (h : Ty.Unc_m87D D Γ (LftSet.filterLe Γ (LftVar.toFree? β) B) τ_p) :
    Ty.Unc_m87D D Γ B (.resBorrow α τ_p β τ_f) := by
  intro B' γ hr
  cases hr with
  | resBorrow hr => exact h B' γ hr

theorem box_m91D {τ : Ty} (h : Ty.Unc_m87D D Γ B τ) : Ty.Unc_m87D D Γ B (.box τ) := by
  intro B' β hr
  cases hr with
  | box hr => exact h B' β hr

theorem tuple_m91D {τs : List Ty} (h : ∀ τ ∈ τs, Ty.Unc_m87D D Γ B τ) :
    Ty.Unc_m87D D Γ B (.tuple τs) := by
  intro B' β hr
  cases hr with
  | tuple hm hr => exact h _ hm B' β hr

theorem cons_m91D {T : String} {n : Nat} {τs υs : List Ty}
    (h : ∀ υ ∈ υs, Ty.Unc_m87D D Γ B υ) : Ty.Unc_m87D D Γ B (.cons T n τs υs) := by
  intro B' β hr
  cases hr with
  | cons hm hr => exact h _ hm B' β hr

theorem ifThenElse_m91D {s : SymbolicId} {τ₀ τ₁ : Ty} (h₀ : Ty.Unc_m87D D Γ B τ₀)
    (h₁ : Ty.Unc_m87D D Γ B τ₁) : Ty.Unc_m87D D Γ B (.ifThenElse s τ₀ τ₁) := by
  intro B' β hr
  cases hr with
  | iteL hr => exact h₀ B' β hr
  | iteR hr => exact h₁ B' β hr

theorem symbolic_m91D {s : SymbolicId} {τ : Literal.Ty} :
    Ty.Unc_m87D D Γ B (.symbolic s τ) := fun _ _ h => nomatch h

theorem var_m91D {x : String} : Ty.Unc_m87D D Γ B (.var x) := fun _ _ h => nomatch h

theorem shrBorrow_m91D {α : Option LftVar} {τ : Ty} :
    Ty.Unc_m87D D Γ B (.shrBorrow α τ) := fun _ _ h => nomatch h

theorem bot_m91D {τ : Ty} : Ty.Unc_m87D D Γ B (.bot τ) := fun _ _ h => nomatch h

theorem fnPtr_m91D {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} :
    Ty.Unc_m87D D Γ B (.fnPtr n C τs τ) := fun _ _ h => nomatch h

end Ty.Unc_m87D

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- Proof-only (round m91D): **the BC types a node stores and shows in its view**, with the set
    at which the view's index readers see them (`Stored_m91D Γ A N B τ`: at the node `N` of value
    index `A`, the type `τ` is read with the covering set `B`). Futures of (cyclic, virtual,
    reserved) loans at `A`; the promise of a reserved borrow (any view) and the content type of a
    cyclic reserved borrow below the capability lifetime; the stored promise of an activated
    reserved borrow below its capability; the future of an activated reserved loan at `A`; the
    inactive branch of a conditional at `A`. These are corner (c2) of round m81D. -/
inductive Value.Stored_m91D (Γ : BC.LftCtx) : BC.LftSet → Value → BC.LftSet → BC.Ty → Prop where
  | mutLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
      {τs : List BC.Ty} :
      Value.Stored_m91D Γ A (.mutLoan vis ℓ α₀ α τ_f τs) A (latestFuture τ_f τs)
  | cyclicMutLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} :
      Value.Stored_m91D Γ A (.cyclicMutLoan vis ℓ Α_c α τ_f τs) A (latestFuture τ_f τs)
  | virtualMutLoan {A : BC.LftSet} {α₀ α : Lifetime} {v : Value} {τ_f : BC.Ty}
      {τs : List BC.Ty} :
      Value.Stored_m91D Γ A (.virtualMutLoan α₀ α v τ_f τs) A (latestFuture τ_f τs)
  | resBorrow {A : BC.LftSet} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Ty}
      {τs : List BC.Ty} {β₀ : Lifetime} {β : Option Lifetime} {τ_f0 τ_f : BC.Ty} :
      Value.Stored_m91D Γ A (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f0 τ_f)
        (BC.LftSet.filterLe Γ β A) (latestFuture τ_p τs)
  | activatedResBorrow {A : BC.LftSet} {α : Option Lifetime} {τ_p : BC.Ty}
      {β : Option Lifetime} {τ_f : BC.Ty} {v : Value} :
      Value.Stored_m91D Γ A (.activatedResBorrow α τ_p β τ_f v) (BC.LftSet.filterLe Γ β A) τ_p
  | cyclicResBorrow {A : BC.LftSet} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f0 τ_f τ_p : BC.Ty} {τs : List BC.Ty} :
      Value.Stored_m91D Γ A (.cyclicResBorrow ℓ Α_c β₀ β τ_f0 τ_f τ_p τs)
        (BC.LftSet.filterLe Γ β A) (latestFuture τ_p τs)
  | resLoan {A : BC.LftSet} {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Ty} {v : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty} :
      Value.Stored_m91D Γ A (.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs) A (latestFuture τ_f τs)
  | activatedResLoan {A : BC.LftSet} {α : Option Lifetime} {τ_p τ_c : BC.Ty}
      {β : Option Lifetime} {τ_f : BC.Ty} {v : Value} :
      Value.Stored_m91D Γ A (.activatedResLoan α τ_p τ_c β τ_f v) A τ_f
  | cyclicResLoan {A : BC.LftSet} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty} {v : Value} :
      Value.Stored_m91D Γ A (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) A (latestFuture τ_f τs)
  | ifThenElse {A : BC.LftSet} {s : SymbolicId} {b : Bool} {v : Value} {τ₀ τ : BC.Ty} :
      Value.Stored_m91D Γ A (.ifThenElse s b v τ₀ τ) A τ

/-- Proof-only (round m91D): **the hypotheses of the value induction** at a value `v` of value
    index `A`: along the loan spines of `v` (`Value.LoanSpineAlong false`), no visible shared loan
    is covered by the value index there (`vis`), the stored types have no covered index reader
    (`c2`, corner (c2)), and the views of folded ADTs have none (`c3`, corner (c3)). -/
structure Value.UncHyp_m91D (D : BC.DeclCtx) (Γ : BC.LftCtx) (A : BC.LftSet) (v : Value) :
    Prop where
  vis : ∀ (P : PathElems) (ℓ : LoanId) (α : Option Lifetime) (w : Value),
    v.LoanSpineAlong false P → Read v P (.shrLoan true ℓ α w) →
    BC.LftDead Γ α ∨ ¬ BC.LftSet.Covers_m87D Γ (Value.alphaAt Γ A v P) α
  c2 : ∀ (P : PathElems) (N : Value) (B : BC.LftSet) (τ : BC.Ty),
    v.LoanSpineAlong false P → Read v P N → Value.Stored_m91D Γ (Value.alphaAt Γ A v P) N B τ →
    BC.Ty.Unc_m87D D Γ B τ
  c3 : ∀ (P : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    v.LoanSpineAlong false P → Read v P (.adt T n false hd τs vs ηs ζ φ) →
    BC.Ty.Unc_m87D D Γ (Value.alphaAt Γ A v P) (Value.adt T n false hd τs vs ηs ζ φ).toBC

/-- The hypotheses move to a child on a loan spine. -/
theorem Value.UncHyp_m91D.child {Γ : BC.LftCtx} {A A' : BC.LftSet} {v c : Value} {e : PathElem}
    (h : Value.UncHyp_m91D D Γ A v) (hc : v.childAt e = some c)
    (hs : ∀ P, c.LoanSpineAlong false P → v.LoanSpineAlong false (e :: P))
    (ha : ∀ P, Value.alphaAt Γ A v (e :: P) = Value.alphaAt Γ A' c P) :
    Value.UncHyp_m91D D Γ A' c where
  vis P ℓ α w hsp hrd := by
    rw [← ha P]
    exact h.vis (e :: P) ℓ α w (hs P hsp) (Read.cons_iff.mpr ⟨c, hc, hrd⟩)
  c2 P N B τ hsp hrd hst := by
    rw [← ha P] at hst
    exact h.c2 (e :: P) N B τ (hs P hsp) (Read.cons_iff.mpr ⟨c, hc, hrd⟩) hst
  c3 P T n hd τs vs ηs ζ φ hsp hrd := by
    rw [← ha P]
    exact h.c3 (e :: P) T n hd τs vs ηs ζ φ (hs P hsp) (Read.cons_iff.mpr ⟨c, hc, hrd⟩)

/-- The stored types of the node itself. -/
theorem Value.UncHyp_m91D.self_c2 {Γ : BC.LftCtx} {A : BC.LftSet} {v : Value}
    (h : Value.UncHyp_m91D D Γ A v) {B : BC.LftSet} {τ : BC.Ty}
    (hst : Value.Stored_m91D Γ A v B τ) : BC.Ty.Unc_m87D D Γ B τ :=
  h.c2 [] v B τ trivial (.base rfl rfl) hst

/-- **The value induction** (round m91D): a well-formed value at value index `A`, under the
    hypotheses `Value.UncHyp_m91D` (no covered visible shared loan on its loan spines, corners
    (c2) and (c3)), has no covered index reader in its view, for every covering set `B` covering
    no more than `A`. By strong induction on the size of the value; each value form is matched
    with the rule of `BC.Ty.ReachShr_m87D` its view admits. -/
theorem Value.unc_m91D {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (n : Nat) (v : Value), sizeOf v = n → ∀ (A : BC.LftSet) (ad : Bool),
      v.WellFormed D Δ Γ A ad → Value.UncHyp_m91D D Γ A v →
      ∀ (B : BC.LftSet), BC.LftSet.CovSub_m91D Γ B A → BC.Ty.Unc_m87D D Γ B v.toBC := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro v hn A ad hwf hU B hB
  have ih : ∀ (c : Value) (e : PathElem), v.childAt e = some c → ∀ (A' : BC.LftSet) (ad' : Bool),
      c.WellFormed D Δ Γ A' ad' → Value.UncHyp_m91D D Γ A' c →
      ∀ (B' : BC.LftSet), BC.LftSet.CovSub_m91D Γ B' A' → BC.Ty.Unc_m87D D Γ B' c.toBC :=
    fun c e hc => ihn (sizeOf c) (hn ▸ Value.sizeOf_childAt hc) c rfl
  cases v with
  | lit o lv =>
      rcases o with _ | ⟨s, b⟩
      · simp only [Value.toBC]
        exact BC.Ty.Unc_m87D.lit
      · cases b with
        | false =>
            simp only [Value.toBC]
            exact BC.Ty.Unc_m87D.lit
        | true =>
            simp only [Value.toBC]
            exact BC.Ty.Unc_m87D.symbolic_m91D
  | var x w =>
      simp only [Value.toBC]
      exact BC.Ty.Unc_m87D.var_m91D
  | tuple vs =>
      simp only [Value.toBC]
      refine BC.Ty.Unc_m87D.tuple_m91D fun τ hτ => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hget : vs[i]? = some vs[i] := List.getElem?_eq_getElem hi
      exact ih vs[i] (.field i) hget A ad (Values.WellFormed.get hwf i hi)
        (hU.child (e := .field i) hget (fun P hP => ⟨vs[i], hget, hP⟩)
          (fun P => by simp only [Value.alphaAt, hget])) B hB
  | mutLoan vis ℓ α₀ α τ_f τs =>
      have h2 := (hU.self_c2 .mutLoan).mono_m91D hB
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact BC.Ty.Unc_m87D.mutLoan h2
      | false =>
          simp only [Value.toBC]
          exact h2
  | mutBorrow ℓ α₀ α τ_p0 τ_p w =>
      obtain ⟨hle, -, -, hw, -⟩ := hwf
      simp only [Value.toBC]
      refine BC.Ty.Unc_m87D.mutBorrow ?_
      rw [BC.LftVar.toFree?_bind_free]
      exact ih w .deref rfl _ ad hw (hU.child (e := .deref) rfl (fun _ h => h) (fun _ => rfl)) _
        (hB.filterLe hle)
  | deadMutBorrow α τ_p0 τ_p τ_c0 τ_c o =>
      have hd : BC.LftDead Γ α := by
        cases o with
        | none => exact hwf.2.1
        | some w => exact hwf.2.1
      simp only [Value.toBC]
      refine BC.Ty.Unc_m87D.mutBorrow (BC.Ty.Unc_m87D.ofNoCover_m91D fun a => ?_)
      rw [BC.LftVar.toFree?_bind_free]
      exact BC.LftSet.not_covers_filterLe_dead_m91D hd a
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      have h2 := (hU.self_c2 .cyclicMutLoan).mono_m91D hB
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact BC.Ty.Unc_m87D.mutLoan h2
      | false =>
          simp only [Value.toBC]
          exact h2
  | cyclicMutBorrow ℓ Α_c β τ_p0 τ_p τ_c0 τ_c w =>
      obtain ⟨-, hd, -⟩ := hwf
      simp only [Value.toBC]
      refine BC.Ty.Unc_m87D.mutBorrow (BC.Ty.Unc_m87D.ofNoCover_m91D fun a => ?_)
      rw [BC.LftVar.toFree?_bind_free]
      exact BC.LftSet.not_covers_filterLe_dead_m91D hd a
  | pinnedMutBorrow ℓ α₀ β τ_p0 τ_p τ_c w =>
      obtain ⟨-, -, -, -, -, -, hd⟩ := hwf
      simp only [Value.toBC]
      refine BC.Ty.Unc_m87D.mutBorrow (BC.Ty.Unc_m87D.ofNoCover_m91D fun a => ?_)
      rw [BC.LftVar.toFree?_bind_free]
      exact BC.LftSet.not_covers_filterLe_dead_m91D hd a
  | virtualMutLoan α₀ α w τ_f τs =>
      simp only [Value.toBC]
      exact BC.Ty.Unc_m87D.mutLoan ((hU.self_c2 .virtualMutLoan).mono_m91D hB)
  | fakeMutLoan α w =>
      simp only [Value.toBC]
      exact BC.Ty.Unc_m87D.mutLoan
        (ih w .loan rfl A ad hwf (hU.child (e := .loan) rfl (fun _ h => h) (fun _ => rfl)) B hB)
  | shrLoan vis ℓ α w =>
      obtain ⟨-, hw⟩ := hwf
      cases vis with
      | true =>
          simp only [Value.toBC]
          refine BC.Ty.Unc_m87D.shrLoan_m91D ?_
            (ih w .loan rfl _ ad hw (hU.child (e := .loan) rfl (fun _ h => h) (fun _ => rfl)) B
              (hB.insert α))
          rw [BC.LftVar.toFree?_bind_free]
          rcases hU.vis [] ℓ α w trivial (.base rfl rfl) with hd | hn
          · exact Or.inl hd
          · by_cases hd : BC.LftDead Γ α
            · exact Or.inl hd
            · exact Or.inr fun hc => hn (hB α hd hc)
      | false =>
          simp only [Value.toBC]
          exact ih w .loan rfl A ad hw (hU.child (e := .loan) rfl (fun _ h => h) (fun _ => rfl)) B
            hB
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.toBC]
      exact BC.Ty.Unc_m87D.shrBorrow_m91D
  | deadShrBorrow α τ₀ τ o =>
      simp only [Value.toBC]
      exact BC.Ty.Unc_m87D.shrBorrow_m91D
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f0 τ_f =>
      have h2 := (hU.self_c2 .resBorrow).mono_m91D (hB.filterLe BC.LftLe.refl)
      cases res with
      | true =>
          simp only [Value.toBC]
          refine BC.Ty.Unc_m87D.resBorrow_m91D ?_
          rw [BC.LftVar.toFree?_bind_free]
          exact h2
      | false =>
          simp only [Value.toBC]
          refine BC.Ty.Unc_m87D.mutBorrow ?_
          rw [BC.LftVar.toFree?_bind_free]
          exact h2
  | activatedResBorrow α τ_p β τ_f w =>
      have h2 := (hU.self_c2 .activatedResBorrow).mono_m91D (hB.filterLe BC.LftLe.refl)
      simp only [Value.toBC]
      refine BC.Ty.Unc_m87D.resBorrow_m91D ?_
      rw [BC.LftVar.toFree?_bind_free]
      exact h2
  | cyclicResBorrow ℓ Α_c β₀ β τ_f0 τ_f τ_p τs =>
      have h2 := (hU.self_c2 .cyclicResBorrow).mono_m91D (hB.filterLe BC.LftLe.refl)
      simp only [Value.toBC]
      refine BC.Ty.Unc_m87D.mutBorrow ?_
      rw [BC.LftVar.toFree?_bind_free]
      exact h2
  | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
      have h2 := (hU.self_c2 .resLoan).mono_m91D hB
      cases res with
      | true =>
          obtain ⟨hle, -, -, hw, -⟩ := hwf
          simp only [Value.toBC]
          refine BC.Ty.Unc_m87D.resLoan_m91D ?_ h2
          rw [BC.LftVar.toFree?_bind_free]
          exact ih w .loan rfl _ ad hw (hU.child (e := .loan) rfl (fun _ h => h) (fun _ => rfl)) _
            (hB.filterLe hle)
      | false =>
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact BC.Ty.Unc_m87D.mutLoan h2
          | false =>
              simp only [Value.toBC]
              exact h2
  | activatedResLoan α τ_p τ_c β τ_f w =>
      obtain ⟨hd, -⟩ := hwf
      simp only [Value.toBC]
      refine BC.Ty.Unc_m87D.resLoan_m91D (BC.Ty.Unc_m87D.ofNoCover_m91D fun a => ?_)
        ((hU.self_c2 .activatedResLoan).mono_m91D hB)
      rw [BC.LftVar.toFree?_bind_free]
      exact BC.LftSet.not_covers_filterLe_dead_m91D hd a
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
      have h2 := (hU.self_c2 .cyclicResLoan).mono_m91D hB
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact BC.Ty.Unc_m87D.mutLoan h2
      | false =>
          simp only [Value.toBC]
          exact h2
  | box w =>
      simp only [Value.toBC]
      exact BC.Ty.Unc_m87D.box_m91D
        (ih w .deref rfl A ad hwf (hU.child (e := .deref) rfl (fun _ h => h) (fun _ => rfl)) B hB)
  | adt T k cons hd τs vs ηs ζ φ =>
      cases cons with
      | false =>
          exact (hU.c3 [] T k hd τs vs ηs ζ φ trivial (.base rfl rfl)).mono_m91D hB
      | true =>
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwf
          simp only [Value.toBC]
          refine BC.Ty.Unc_m87D.cons_m91D fun τ hτ => ?_
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
          have hget : vs[i]? = some vs[i] := List.getElem?_eq_getElem hi
          exact ih vs[i] (.field i) hget A ad (Values.WellFormed.get hvs i hi)
            (hU.child (e := .field i) hget (fun P hP => ⟨vs[i], hget, hP⟩)
              (fun P => by simp only [Value.alphaAt, hget])) B hB
  | bot o τ =>
      simp only [Value.toBC]
      exact BC.Ty.Unc_m87D.bot_m91D
  | fnPtr f τs τ_fn τ_fn0 =>
      obtain ⟨n₀, C₀, τs₀, τ₀, hrest⟩ := hwf.choose_spec.2.2
      obtain ⟨n₁, C₁, τs₁, τ₁, he⟩ := hrest.2.2.2.2.2.2.2.2.2.2.2
      subst he
      simp only [Value.toBC]
      exact BC.Ty.Unc_m87D.fnPtr_m91D
  | ifThenElse s b w τ₀ τ =>
      obtain ⟨hw, -⟩ := hwf
      have h2 := (hU.self_c2 .ifThenElse).mono_m91D hB
      have h1 := ih w .ifThenElse rfl A ad hw (hU.child (e := .ifThenElse) rfl (fun _ h => h) (fun _ => rfl)) B hB
      cases b with
      | true =>
          simp only [Value.toBC]
          exact BC.Ty.Unc_m87D.ifThenElse_m91D h1 h2
      | false =>
          simp only [Value.toBC]
          exact BC.Ty.Unc_m87D.ifThenElse_m91D h2 h1


/-! ## The value side of H1b -/

/-- Proof-only (round m91D): **corner (c2) of the value side** (a definition; not proved): at a
    folded structure as in `Env.FieldsUnc_m87D`, the types stored in a node of a loan spine of a
    field and shown in its view (`Value.Stored_m91D`: futures of loans, promises and content types
    of reserved borrows, the stored types of activated reservations, the inactive branch of a
    conditional) have no covered index reader at the set the view's readers see them with.

    Verdict: UNKNOWN (corner (c2) of `reports/bc3-wD-m81.md` cp. 3; no crate either way). These
    types are BC types stored in the value, not values: nothing in the well-formedness of the
    value relates a shared-loan type inside them to the enclosing value index. -/
def Env.StoredUnc_m91D (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (T₂ : String)
    (αs₂ : List (Option Lifetime)) (θ₂ : BC.Ty) (τs₂ : List BC.Ty) (ws : List Value) (φ₂ : Bool),
    Ω.bindings[i]? = some (.named x, root) → root.FoldedSpineAlong Q →
    Read root Q (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) →
    ¬ Env.CoveredShrIn_m81D Γ Ω root Q ws →
    ∀ j (hj : j < ws.length) (P : PathElems) (N : Value) (B : BC.LftSet) (τ : BC.Ty),
      ws[j].LoanSpineAlong false P → Read ws[j] P N →
      Value.Stored_m91D (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ws[j] P) N B τ →
      BC.Ty.Unc_m87D D (Env.hctx Γ Ω) B τ

/-- Proof-only (round m91D): **corner (c3) of the value side** (a definition; not proved): at a
    folded structure as in `Env.FieldsUnc_m87D`, the view of a deeper folded ADT on a loan spine
    of a field (whose index readers are the shared-loan types of the declared field types of its
    constructors) has no covered index reader at its value index.

    Verdict: UNKNOWN (corner (c3) of `reports/bc3-wD-m81.md` cp. 3; declared field types may hold
    shared-loan types, crate R3's `T`). -/
def Env.FoldTyUnc_m91D (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (T₂ : String)
    (αs₂ : List (Option Lifetime)) (θ₂ : BC.Ty) (τs₂ : List BC.Ty) (ws : List Value) (φ₂ : Bool),
    Ω.bindings[i]? = some (.named x, root) → root.FoldedSpineAlong Q →
    Read root Q (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) →
    ¬ Env.CoveredShrIn_m81D Γ Ω root Q ws →
    ∀ j (hj : j < ws.length) (P : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      ws[j].LoanSpineAlong false P → Read ws[j] P (.adt T n false hd τs vs ηs ζ φ) →
      BC.Ty.Unc_m87D D (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ws[j] P)
        (Value.adt T n false hd τs vs ηs ζ φ).toBC

/-- **The value side of H1b** (proved, from the two corners): `Env.FieldsUnc_m87D` from
    `Env.StoredUnc_m91D` (c2) and `Env.FoldTyUnc_m91D` (c3). The absence of a covered visible
    shared loan on the loan spines is `¬ Env.CoveredShrIn_m81D`; the field is well formed at the
    node's value index (`Value.WellFormed.read_at_spine`); then `Value.unc_m91D`. -/
theorem Env.fieldsUnc_m91D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h2 : Env.StoredUnc_m91D D Γ Ω)
    (h3 : Env.FoldTyUnc_m91D D Γ Ω) : Env.FieldsUnc_m87D D Γ Ω := by
  intro i x root Q T₂ αs₂ θ₂ τs₂ ws φ₂ hget hsp hrd hcov j hj
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hnwf := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hnwf
  have hU : Value.UncHyp_m91D D (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ws[j] :=
    { vis := fun P ℓ α w hP hr => by
        by_cases hd : BC.LftDead (Env.hctx Γ Ω) α
        · exact Or.inl hd
        · exact Or.inr fun hc => hcov ⟨j, hj, P, ℓ, α, w, hP, hr, hc⟩
      c2 := fun P N B τ hP hr hst => h2 i x root Q T₂ αs₂ θ₂ τs₂ ws φ₂ hget hsp hrd hcov j hj
        P N B τ hP hr hst
      c3 := fun P T n hd τs vs ηs ζ φ hP hr => h3 i x root Q T₂ αs₂ θ₂ τs₂ ws φ₂ hget hsp hrd
        hcov j hj P T n hd τs vs ηs ζ φ hP hr }
  exact Value.unc_m91D _ ws[j] rfl _ _ (Values.WellFormed.get hvs j hj) hU _
    BC.LftSet.CovSub_m91D.refl

/-- **H1b — the plain form of the residual obligation, from the corners** (proved, from the two
    BC replay hypotheses of round m87D and the corners (c2), (c3)). -/
theorem Env.noCoveredTyped_m91D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hF : BC.ForgetReplay_m87D D Δ.toBC)
    (hS : BC.CoreReplay_m87D D Δ.toBC) (h2 : Env.StoredUnc_m91D D Γ Ω)
    (h3 : Env.FoldTyUnc_m91D D Γ Ω) : Env.NoCoveredTyped_m81D D Δ Γ Ω :=
  Env.noCoveredTyped_m87D hs hF hS (Env.fieldsUnc_m91D hs h2 h3)

/-- **The residual obligation `Env.HideNt_m81D` from the corners** (proved). -/
theorem Env.hideNt_m91D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hF : BC.ForgetReplay_m87D D Δ.toBC)
    (hS : BC.CoreReplay_m87D D Δ.toBC) (h2 : Env.StoredUnc_m91D D Γ Ω)
    (h3 : Env.FoldTyUnc_m91D D Γ Ω) : Env.HideNt_m81D D Δ Γ Ω :=
  Env.hideNt_m87D hs hF hS (Env.fieldsUnc_m91D hs h2 h3)


/-- **H1b at well-formed sources** (proved): the plain form of the residual obligation from the
    ADT instances of the forgettability replay (`BC.ForgetReplayAdt_m91D`; every other head is
    proved, `BC.forgetReplayWF_of_adt_m91D`), the core replay at well-formed sources
    (`BC.CoreReplayWF_m91D`) and the two corners (c2), (c3). The proof of
    `Env.noCoveredTyped_m87D`, with `BC.SubtypeTF.replayAllWF_m91D`. -/
theorem Env.noCoveredTypedWF_m91D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hA : BC.ForgetReplayAdt_m91D D Δ.toBC)
    (hS : BC.CoreReplayWF_m91D D Δ.toBC) (h2 : Env.StoredUnc_m91D D Γ Ω)
    (h3 : Env.FoldTyUnc_m91D D Γ Ω) : Env.NoCoveredTyped_m81D D Δ Γ Ω := by
  intro i x root Q T₂ αs₂ θ₂ τs₂ ws φ₂ T_d₂ Α' hget hsp hrd hT₂ _ hcov j hj hj'
  have hD : D.WellFormed := hs.1.declsWf
  have hF := BC.forgetReplayWF_of_adt_m91D hD hA
  have hU := Env.fieldsUnc_m91D hs h2 h3 i x root Q T₂ αs₂ θ₂ τs₂ ws φ₂ hget hsp hrd hcov j hj
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hnwf := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hnwf
  cases hT.unique hT₂
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have he : T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some) =
      T_d₂.fieldTypes 0 αs₂ τs₂ := by
    rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
      BC.TypeDecl.fieldTypesExists_replicate_none]
  have hj'' : j < (T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some)).length := by
    rw [he]
    exact hj'
  have hwj : (ws[j]'hj).toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs j hj).weak hD).toBCWF
  have h1 : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (ws[j]'hj).toBC (T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some))[j] :=
    hty trivial j hj hj''
  simp only [he] at h1
  exact ((BC.Subtype.toTransFree hD hwj h1).replayAllWF_m91D hD hF hS hU hwj Α').toSubtype

/-- **The residual obligation `Env.HideNt_m81D` at well-formed sources** (proved). -/
theorem Env.hideNtWF_m91D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hA : BC.ForgetReplayAdt_m91D D Δ.toBC)
    (hS : BC.CoreReplayWF_m91D D Δ.toBC) (h2 : Env.StoredUnc_m91D D Γ Ω)
    (h3 : Env.FoldTyUnc_m91D D Γ Ω) : Env.HideNt_m81D D Δ Γ Ω :=
  Env.hideNt_of_noCoveredTyped_m81D hs (Env.noCoveredTypedWF_m91D hs hA hS h2 h3)

end BorrowCheck.LLBCA

end
