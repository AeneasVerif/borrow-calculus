module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActDesc470

/-!
# FILTER-KILL on the tracked descent (round m575A, X12-DR step 4)

`reports/bc3-wA-m575.md`; step 4 of design X12-DR (`reports/bc3-wI-m562.md`), route (a) of
`reports/bc3-wB-m565.md` (checkpoint 4).

The HbvNF leftover of round m565B (`Env.HbvNFTr_m565B`) bounds the index `Α'` reached at `M` only
against the node's (stale) START index (`BC.LftSet.ArlBound`), so the filter of a source mutable
borrow crossed between the node and `M` was invisible. This file tracks it:

* `BC.Ty.SrcFilt_m575A Γ τ σ P Α'` — for every source mutable borrow `&c mut …` crossed on `P`
  (`P = P₁ ++ deref :: P₂`, `Ty.LoanAtFP σ P₁ (&c mut …)`), every member of `Α'` is below `c` or
  below a lifetime of the target `τ` (`BC.LftSet.ArlBound Γ {c} τ Α'`);
* `BC.LoanCongrFP.srcFilt_m575A` (the congruent decomposition), **`BC.SubtypeTF.fieldDescTrF_m575A`**
  (DESC-TRACK `BC.SubtypeTF.fieldDescTr_m457I` with the filter tracking: same induction, the
  Subtype-MutableBorrow congruence filters the content's index by the SOURCE region), its
  LLBCα wrappers `Value.actDescTrF_m575A` / `Value.fieldDescTrF_of_wf_m575A`;
* **`BC.SubtypeTF.reachedMBTrRF_m575A`** — the target peels at `M` (`reachedMBTrR_m473A`) keep it
  (SharedLoan-Right inserts a lifetime of the target);
* **`BC.LftSet.ArlBound.filterKill_m575A`** — the refutation: no `Hd` lifetime `γ ≤ a` below a
  member of `Α'` when `Α'` is filter-bounded by a `c` with no such `γ ≤ c` and `τ`'s lifetimes are
  good (the walk's `hGF`).

Proof-only; no rule or invariant changed. The file sits below `X12DR565` (hence below `ExitLive` and
the fold pass), so both sides read it.
-/

@[expose] public section

namespace BorrowCheck.BC

/-! ### The filter of the crossed source mutable borrows -/

/-- Proof-only (round m575A): **every source mutable borrow crossed on `P` filters the reached
    index** — for each `&c mut (τ_p | τ_c)` of `σ` at a prefix `P₁` of `P` entered by `deref`,
    every member of `Α'` is below `c` or below a lifetime of `τ`. -/
def Ty.SrcFilt_m575A (Γ : LftCtx) (τ σ : Ty) (P : PathElems) (Α' : LftSet) : Prop :=
  ∀ (P₁ P₂ : PathElems) (c : Option Lifetime) (τ_p τ_c : Ty), P = P₁ ++ .deref :: P₂ →
    Ty.LoanAtFP σ P₁ (.mutBorrow (LftVar.ofOpt c) τ_p τ_c) → LftSet.ArlBound Γ {c} τ Α'

namespace Ty.SrcFilt_m575A

variable {Γ : LftCtx}

theorem nil {τ σ : Ty} {Α' : LftSet} : Ty.SrcFilt_m575A Γ τ σ [] Α' := by
  intro P₁ P₂ c τ_p τ_c h _
  simp at h

/-- A larger target. -/
theorem lift {τ τ₀ σ : Ty} {P : PathElems} {Α' : LftSet} (h : Ty.SrcFilt_m575A Γ τ₀ σ P Α')
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) : Ty.SrcFilt_m575A Γ τ σ P Α' :=
  fun P₁ P₂ c τ_p τ_c hP hn => (h P₁ P₂ c τ_p τ_c hP hn).mono hs

/-- A SharedLoan-Right peel inserts a region of the target. -/
theorem insert {τ σ : Ty} {P : PathElems} {Α' : LftSet} (h : Ty.SrcFilt_m575A Γ τ σ P Α')
    {ρ : Option Lifetime} (hρ : ∀ z, ρ = some z → z ∈ τ.lifetimes) :
    Ty.SrcFilt_m575A Γ τ σ P (insert ρ Α') :=
  fun P₁ P₂ c τ_p τ_c hP hn => (h P₁ P₂ c τ_p τ_c hP hn).insert_of_mem_m457I hρ

/-- One source step `e` into the child `σ₀` (index `Α₀` there): the node itself (a mutable borrow
    entered by `deref` filters `Α₀` by its region) and the child's crossings. -/
theorem cons {Α₀ Α' : LftSet} {τ τ₀ σ σ₀ : Ty} {e : PathElem} {P : PathElems}
    (hheadF : ∀ (c : Option Lifetime) (τ_p τ_c : Ty), e = .deref →
      σ = .mutBorrow (LftVar.ofOpt c) τ_p τ_c → ∀ x ∈ Α₀, LftLe Γ x c)
    (hinv : ∀ {Q n}, Ty.LoanAtFP σ (e :: Q) n → Ty.LoanAtFP σ₀ Q n)
    (h : Ty.SrcFilt_m575A Γ τ₀ σ₀ P Α') (hB : LftSet.ArlBound Γ Α₀ τ₀ Α')
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) : Ty.SrcFilt_m575A Γ τ σ (e :: P) Α' := by
  intro P₁ P₂ c τ_p τ_c hP hn
  cases P₁ with
  | nil =>
      simp only [List.nil_append, List.cons.injEq] at hP
      obtain ⟨rfl, -⟩ := hP
      have hx := hheadF c τ_p τ_c rfl hn.nil_inv.symm
      intro b hb
      obtain ⟨δ, hbδ, hδ⟩ := hB b hb
      rcases hδ with hδ | hδ
      · exact ⟨c, hbδ.trans (hx δ hδ), .inl (Finset.mem_singleton_self c)⟩
      · exact ⟨δ, hbδ, .inr fun z hz => hs (hδ z hz)⟩
  | cons e' P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      exact (h P₁ P₂ c τ_p τ_c hP (hinv hn)).mono hs

/-- Two source steps: the variant and the field of a set of variants (no borrow entered; round
    m639A). -/
theorem consV {Α' : LftSet} {τ τ₀ σ σ₀ : Ty} {n k : Nat} {P : PathElems}
    (hinv : ∀ {Q x}, Ty.LoanAtFP σ (.field n :: .field k :: Q) x → Ty.LoanAtFP σ₀ Q x)
    (h : Ty.SrcFilt_m575A Γ τ₀ σ₀ P Α') (hs : τ₀.lifetimes ⊆ τ.lifetimes) :
    Ty.SrcFilt_m575A Γ τ σ (.field n :: .field k :: P) Α' := by
  intro P₁ P₂ c τ_p τ_c hP hn
  rcases P₁ with _ | ⟨e₁, _ | ⟨e₂, P₁⟩⟩
  · simp at hP
  · simp at hP
  · simp only [List.cons_append, List.cons.injEq] at hP
    obtain ⟨rfl, rfl, hP⟩ := hP
    exact (h P₁ P₂ c τ_p τ_c hP (hinv hn)).mono hs

end Ty.SrcFilt_m575A

/-- The head fact at a Subtype-MutableBorrow congruence: the content's index is filtered by the
    source region. -/
theorem Ty.SrcFilt_m575A.head_mutBorrow {Γ : LftCtx} {Α : LftSet} {α : Option Lifetime}
    {τ_p τ_c : Ty} (c : Option Lifetime) (τ_p' τ_c' : Ty)
    (h : Ty.mutBorrow (α : Option LftVar) τ_p τ_c = .mutBorrow (LftVar.ofOpt c) τ_p' τ_c') :
    ∀ x ∈ LftSet.filterLe Γ α Α, LftLe Γ x c := by
  intro x hx
  simp only [Ty.mutBorrow.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
  obtain ⟨rfl, -, -⟩ := h
  exact LftSet.le_of_mem_filterLe hx

/-- **The congruent decomposition tracks the filters** (Subtype-MutableBorrow congruence: the
    content's index filtered by the source region). -/
theorem LoanCongrFP.srcFilt_m575A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {σ τ u t : Ty} {P : PathElems} (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') :
    Ty.SrcFilt_m575A Γ τ σ P Α' := by
  induction h with
  | nil _ => exact .nil
  | box hc ih =>
      exact .cons (fun _ _ _ _ h => by cases h) (fun h => by cases h with | box h => exact h) ih
        hc.track_m457I.2 (by simp only [Ty.lifetimes]; exact fun _ h => h)
  | mutBorrow _ _ _ hc ih =>
      exact .cons (fun c p q _ h => Ty.SrcFilt_m575A.head_mutBorrow c p q h)
        (fun h => by cases h with | mutBorrow h => exact h) ih hc.track_m457I.2
        Ty.lifetimes_child_m457I.2.1
  | tuple hget hget' _ _ hc ih =>
      refine .cons (fun _ _ _ he _ => by cases he) (fun h => ?_) ih hc.track_m457I.2
        (Ty.lifetimes_tuple_m457I (List.mem_of_getElem? hget'))
      cases h with
      | tuple hg h' =>
          rw [hget] at hg
          cases hg
          exact h'
  | cons hget hget' _ _ _ _ _ hc ih =>
      refine .cons (fun _ _ _ he _ => by cases he) (fun h => ?_) ih hc.track_m457I.2
        (Ty.lifetimes_cons_m457I (List.mem_of_getElem? hget'))
      cases h with
      | cons hg h' =>
          rw [hget] at hg
          cases hg
          exact h'
  | mutLoan _ hc ih =>
      exact .cons (fun _ _ _ he _ => by cases he) (fun h => by cases h with | mutLoan h => exact h)
        ih hc.track_m457I.2 Ty.lifetimes_child_m457I.2.2.1
  | shrLoan _ hc ih =>
      exact .cons (fun _ _ _ he _ => by cases he) (fun h => by cases h with | shrLoan h => exact h)
        ih hc.track_m457I.2 Ty.lifetimes_child_m457I.2.2.2
  | ite0 _ hc ih =>
      refine .cons (fun _ _ _ he _ => by cases he) (fun h => by cases h with | ite0 h => exact h) ih
        hc.track_m457I.2 fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inl hx
  | ite1 _ hc ih =>
      refine .cons (fun _ _ _ he _ => by cases he) (fun h => by cases h with | ite1 h => exact h) ih
        hc.track_m457I.2 fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | variants _ _ hl hl' hσ hτ _ _ ih =>
      refine Ty.SrcFilt_m575A.consV (fun h => ?_) ih fun x hx => Ty.mem_lifetimes_variants.mpr
        ⟨_, Variants.lookup_mem hl', _, List.mem_of_getElem? hτ, hx⟩
      cases h with
      | variants hl₀ hk₀ h' =>
          rw [hl] at hl₀
          cases hl₀
          rw [hσ] at hk₀
          cases hk₀
          exact h'

/-! ### DESC-TRACK with the filter tracking -/

/-- Proof-only (round m575A): **`SubtypeTF.FieldDescTr_m457I` with the filters tracked** in the
    reached outcome (`Ty.SrcFilt_m575A`); the prefix-judgement outcome is unchanged. -/
def SubtypeTF.FieldDescTrF_m575A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (P : PathElems) (u : Ty) : Prop :=
  (∃ t Α', SubtypeTF D Δ Γ Α' u t ∧ SubtypeTF.DescTgt_m186B D Δ τ t ∧
    Ty.TgtAlong_m457I D τ P t ∧ LftSet.ArlBound Γ Α τ Α' ∧ Ty.SrcSLB_m457I Γ Α τ σ P ∧
    Ty.SrcFilt_m575A Γ τ σ P Α' ∧
    ∀ w σ', Ty.LoanReplaceFP σ P u w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ P₁ P₂ u₁ t Α', P = P₁ ++ P₂ ∧ Ty.LoanAtFP σ P₁ u₁ ∧ SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧
    SubtypeTF.DescTgt_m186B D Δ τ t ∧ Ty.TgtAlong_m457I D τ P₁ t ∧
    LftSet.ArlBound Γ Α τ Α' ∧ Ty.SrcSLB_m457I Γ Α τ σ P₁ ∧
    ∀ w σ', Ty.LoanReplaceFP σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ)

namespace SubtypeTF.FieldDescTrF_m575A

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- Forget the filter tracking. -/
theorem toTr {Α : LftSet} {σ τ u : Ty} {P : PathElems}
    (h : SubtypeTF.FieldDescTrF_m575A D Δ Γ Α σ τ P u) :
    SubtypeTF.FieldDescTr_m457I D Δ Γ Α σ τ P u := by
  rcases h with ⟨t, Β, hs, ht, hT, hB, hS, -, hr⟩ | h
  · exact .inl ⟨t, Β, hs, ht, hT, hB, hS, hr⟩
  · exact .inr h

/-- Through a target peel (no path element). -/
theorem peel {Α Α' : LftSet} {σ τ τ' u : Ty} {P : PathElems}
    (h : SubtypeTF.FieldDescTrF_m575A D Δ Γ Α' σ τ' P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ')
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ' Q t → Ty.TgtAlong_m457I D τ Q t)
    (hs : τ'.lifetimes ⊆ τ.lifetimes) (hB : LftSet.ArlBound Γ Α τ Α')
    (hreb : ∀ {s}, SubtypeTF D Δ Γ Α' s τ' → SubtypeTF D Δ Γ Α s τ) :
    SubtypeTF.FieldDescTrF_m575A D Δ Γ Α σ τ P u := by
  rcases h with ⟨t, Β, hs', ht, hT', hB', hS, hF, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT', hB', hS, hr⟩
  · exact .inl ⟨t, Β, hs', hτ.trans ht, hT hT', hB'.lift_m457I hB hs, hS.lift hB hs, hF.lift hs,
      fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩
  · exact .inr ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, hτ.trans ht, hT hT', hB'.lift_m457I hB hs,
      hS.lift hB hs, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩

/-- Through a source step `e` into the child `σ₀` (a congruence or a source peel). -/
theorem down {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {e : PathElem} {P : PathElems}
    (h : SubtypeTF.FieldDescTrF_m575A D Δ Γ Α₀ σ₀ τ₀ P u)
    (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t → Ty.TgtAlong_m457I D τ (e :: Q) t)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) (hB : LftSet.ArlBound Γ Α τ Α₀)
    (hhead : ∀ x σ₁, e = .loan → σ = .shrLoan (LftVar.ofOpt x) σ₁ → LftSet.SLB_m457I Γ Α τ x)
    (hheadF : ∀ (c : Option Lifetime) (τ_p τ_c : Ty), e = .deref →
      σ = .mutBorrow (LftVar.ofOpt c) τ_p τ_c → ∀ x ∈ Α₀, LftLe Γ x c)
    (hinv : ∀ {Q n}, Ty.LoanAtFP σ (e :: Q) n → Ty.LoanAtFP σ₀ Q n)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (e :: Q) x)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (e :: Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ)) :
    SubtypeTF.FieldDescTrF_m575A D Δ Γ Α σ τ (e :: P) u := by
  rcases h with ⟨t, Β, hs', ht, hT', hB', hS, hF, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT', hB', hS, hr⟩
  · refine .inl ⟨t, Β, hs', hτ.trans ht, hT hT', hB'.lift_m457I hB hs,
      Ty.SrcSLB_m457I.cons hhead hinv hS hB hs, Ty.SrcFilt_m575A.cons hheadF hinv hF hB' hs,
      fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨e :: P₁, P₂, u₁, t, Β, by rw [hP]; rfl, hstep hst, hj, hτ.trans ht, hT hT',
      hB'.lift_m457I hB hs, Ty.SrcSLB_m457I.cons hhead hinv hS hB hs, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

/-- Through the two source steps into a field of a present variant of a set of variants (round
    m639A). -/
theorem downV_m639 {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {n k : Nat} {P : PathElems}
    (h : SubtypeTF.FieldDescTrF_m575A D Δ Γ Α₀ σ₀ τ₀ P u)
    (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t → Ty.TgtAlong_m457I D τ (.field n :: .field k :: Q) t)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) (hB : LftSet.ArlBound Γ Α τ Α₀)
    (hinv : ∀ {Q x}, Ty.LoanAtFP σ (.field n :: .field k :: Q) x → Ty.LoanAtFP σ₀ Q x)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (.field n :: .field k :: Q) x)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (.field n :: .field k :: Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ)) :
    SubtypeTF.FieldDescTrF_m575A D Δ Γ Α σ τ (.field n :: .field k :: P) u := by
  rcases h with ⟨t, Β, hs', ht, hT', hB', hS, hF, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT', hB', hS, hr⟩
  · refine .inl ⟨t, Β, hs', hτ.trans ht, hT hT', hB'.lift_m457I hB hs,
      Ty.SrcSLB_m457I.consV hinv hS hB hs, Ty.SrcFilt_m575A.consV hinv hF hs,
      fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨.field n :: .field k :: P₁, P₂, u₁, t, Β, by rw [hP]; rfl, hstep hst, hj,
      hτ.trans ht, hT hT', hB'.lift_m457I hB hs, Ty.SrcSLB_m457I.consV hinv hS hB hs,
      fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

end SubtypeTF.FieldDescTrF_m575A

/-- **DESC-TRACK with the filter tracking** (round m575A): `SubtypeTF.fieldDescTr_m457I`, whose
    reached outcome also records `Ty.SrcFilt_m575A` (the Subtype-MutableBorrow congruence filters
    the content's index by the source region; every other case passes the child's tracking up). -/
theorem SubtypeTF.fieldDescTrF_m575A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) : ∀ (n m : Nat) {Α : LftSet} {σ τ : Ty} {P : PathElems} {u : Ty},
      σ.size < n → τ.size < m → Ty.LoanAtFP σ P u → σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ τ → SubtypeTF.FieldDescTrF_m575A D Δ Γ Α σ τ P u := by
  intro n
  induction n with
  | zero =>
      intro m Α σ τ P u hn
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ihn =>
  intro m
  induction m with
  | zero =>
      intro Α σ τ P u hn hm
      exact absurd hm (Nat.not_lt_zero _)
  | succ m ihm =>
  intro Α σ τ P u hn hm hσ hwf h
  have child : ∀ {Α₀ : LftSet} {σ₀ τ₀ : Ty} {P₀ : PathElems}, σ₀.size < σ.size →
      Ty.LoanAtFP σ₀ P₀ u → σ₀.WellFormed D Δ → SubtypeTF D Δ Γ Α₀ σ₀ τ₀ →
      SubtypeTF.FieldDescTrF_m575A D Δ Γ Α₀ σ₀ τ₀ P₀ u := fun {_ _ τ₀ _} hlt hσ₀ hw₀ h₀ =>
    ihn (τ₀.size + 1) (by omega) (Nat.lt_succ_self _) hσ₀ hw₀ h₀
  cases P with
  | nil =>
      cases hσ.nil_inv
      refine .inl ⟨τ, Α, h, .refl, .nil, .refl, .nil, .nil, fun w σ' hr hw => ?_⟩
      cases hr
      exact hw
  | cons e P =>
  /- round m639A: a set of variants of the source, entered at a field of a present variant (as
     `SubtypeTF.fieldDescTr_m457I`) -/
  have vcase : ∀ {T τs V}, σ = .variants T τs V →
      ((∃ T' τs' V', τ = .variants T' τs' V') ∨ (∃ T' αs' τs', τ = .adt T' αs' τs') ∨
        ∃ T' n' τs' υs', τ = .cons T' n' τs' υs') →
      SubtypeTF.FieldDescTrF_m575A D Δ Γ Α σ τ (e :: P) u := by
    intro T τs V hσv hstr
    subst hσv
    cases hσ with
    | @variants _ _ _ nv υs k σ₀ _ P' hl hk hσ' =>
        obtain ⟨τ₀, hc, hτ, hvs, hreb⟩ := SubtypeTF.variants_fieldStep_m638 hD hwf h hstr hl hk
        obtain ⟨hkl, e₀⟩ := List.getElem?_eq_some_iff.mp hk
        have hlt : σ₀.size < (Ty.variants T τs V).size := by
          have h₁ := Tys.size_lt_of_mem (List.mem_of_getElem? hk)
          have h₂ := Variants.size_lt_of_mem (Variants.lookup_mem hl)
          simp only [Ty.size]
          omega
        have hw₀ : σ₀.WellFormed D Δ := by
          rw [← e₀]
          exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hkl
        exact (child hlt hσ' hw₀ hc).downV_m639 hτ (fun h' => .srcVariants hvs h')
          (Ty.VariantsFieldStep_m638.lifetimes_subset hvs) .refl
          (fun h' => by
            cases h' with
            | variants hl₀ hk₀ h'' =>
                rw [hl] at hl₀
                cases hl₀
                rw [hk] at hk₀
                cases hk₀
                exact h'')
          (fun h' => .variants hl hk h')
          (fun hr => by
            cases hr with
            | variants hl₀ hk₀ hr' =>
                rw [hl] at hl₀
                cases hl₀
                rw [hk] at hk₀
                cases hk₀
                exact ⟨_, hr', hreb _⟩)
  cases h with
  | variants h0 h1 => exact vcase h0 (.inl ⟨_, _, _, h1⟩)
  | variantsAdt h0 h1 => exact vcase h0 (.inr (.inl ⟨_, _, _, h1⟩))
  | variantsCons h0 h1 => exact vcase h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | variantsStruct h0 h1 => exact vcase h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | refl he =>
      subst he
      obtain ⟨Α', hcg⟩ := LoanCongrFP.refl_fwv hD (Γ := Γ) (Α := Α) hσ hwf
      obtain ⟨hT, hB⟩ := hcg.track_m457I
      exact .inl ⟨u, Α', hcg.leaf,
        ⟨fun _ hw' => hσ.wellFormed hw', fun _ hv => hσ.allValid hv⟩, hT, hB, hcg.srcSL_m457I,
        hcg.srcFilt_m575A, fun w σ' hr hw => hcg.replace hr hw⟩
  | ifThenElse h0 h1 hc₀ hc₁ =>
      subst h0 h1
      have hw := Ty.WellFormed.ifThenElse_iff.mp hwf
      cases hσ with
      | ite0 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.1 hc₀).down .ite0 .ite0
            (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union]; exact .inl hx) .refl
            (fun _ _ he _ => by cases he) (fun _ _ _ he _ => by cases he)
            (fun h => by cases h with | ite0 h => exact h)
            .ite0 fun hr => ?_
          cases hr with
          | ite0 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc hc₁⟩
      | ite1 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.2 hc₁).down .ite1 .ite1
            (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx) .refl
            (fun _ _ he _ => by cases he) (fun _ _ _ he _ => by cases he)
            (fun h => by cases h with | ite1 h => exact h)
            .ite1 fun hr => ?_
          cases hr with
          | ite1 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc₀ hc⟩
  | mutBorrow h0 h1 hge hp hc hwfp =>
      subst h0 h1
      cases hσ with
      | mutBorrow hσ' =>
          have hwc := (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutBorrow .mutBorrow
            Ty.lifetimes_child_m457I.2.1 .filterLe_m457I (fun _ _ he _ => by cases he)
            (fun c p q _ h => Ty.SrcFilt_m575A.head_mutBorrow c p q h)
            (fun h => by cases h with | mutBorrow h => exact h) .mutBorrow fun hr => ?_
          cases hr with
          | mutBorrow hr' => exact ⟨_, hr', fun hc' => .mutBorrow rfl rfl hge hp hc' hwfp⟩
  | mutLoan h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutLoan .mutLoan
            Ty.lifetimes_child_m457I.2.2.1 .refl (fun _ _ _ h => by cases h)
            (fun _ _ _ he _ => by cases he)
            (fun h => by cases h with | mutLoan h => exact h) .mutLoan fun hr => ?_
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoan rfl rfl hle hc'⟩
  | @shrLoan _ _ _ _ α β τ₂ τ₂' h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .shrLoan .shrLoan
            Ty.lifetimes_child_m457I.2.2.2
            (by simpa only [LftVar.monadLift_eq_ofOpt] using LftSet.ArlBound.insert_shrLoan)
            (fun x σ₁ _ h => by
              simp only [Ty.shrLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inr ⟨β, hle, .inr fun z hz => by subst hz; simp [Ty.lifetimes]⟩)
            (fun _ _ _ he _ => by cases he)
            (fun h => by cases h with | shrLoan h => exact h)
            .shrLoan fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoan rfl rfl hle hc'⟩
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      simp only [LftVar.monadLift_eq_ofOpt] at hsub hm ⊢
      have hlt : Ty.size (.mutLoan (LftVar.ofOpt β) τ_f) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      refine (ihm hn hlt hσ hwf hsub).peel .resLoan .peelRes (fun x hx => ?_) .refl
        fun h' => .resLoanRight (α := α) (β := β)
          (by simp only [LftVar.monadLift_eq_ofOpt]) hd hc₁ hc₂
          (by simpa only [LftVar.monadLift_eq_ofOpt] using h') hw₁ hw₂
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inr hx)
      · exact .inr hx
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      refine (ihm hn hlt hσ hwf hsub).peel .resBorrow .peelRB (fun x hx => ?_) .refl
        fun h' => .resBorrowRight rfl h' hwτ
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | @shrLoanSubsumed _ _ _ _ α β τ₂ τ₂' h0 h1 hβ hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .srcLoan
            (Finset.Subset.refl _) .refl
            (fun x σ₁ _ h => by
              simp only [Ty.shrLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inr ⟨β, hle, .inl hβ⟩)
            (fun _ _ _ he _ => by cases he)
            (fun h => by cases h with | shrLoan h => exact h) .shrLoan fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanSubsumed rfl rfl hβ hle hc'⟩
  | box h0 h1 hc =>
      subst h0 h1
      cases hσ with
      | box hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ'
            (Ty.WellFormed.box_iff.mp hwf) hc).down .box .box
            (by simp only [Ty.lifetimes]; exact Finset.Subset.refl _) .refl
            (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
            (fun h => by cases h with | box h => exact h)
            .box fun hr => ?_
          cases hr with
          | box hr' => exact ⟨_, hr', fun hc' => .box rfl rfl hc'⟩
  | @tuple _ _ _ _ τs τs' h0 h1 hlen hall =>
      subst h0 h1
      cases hσ with
      | @tuple _ i σ₀ _ _ hget hσ' =>
          obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hc := hall i hi
          rw [e₀] at hc
          have hlt : σ₀.size < (Ty.tuple τs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          refine (child hlt hσ' (Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_of_getElem? hget))
            hc).down (.tuple (List.getElem_mem _)) (.tuple (List.getElem?_eq_getElem _))
            (Ty.lifetimes_tuple_m457I (List.getElem_mem _)) .refl (fun _ _ he _ => by cases he)
            (fun _ _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | tuple hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .tuple hget h) fun hr => ?_
          cases hr with
          | tuple hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .tuple rfl rfl (by simpa using hlen) fun j hj => ?_⟩
              have hj' : j < τs.length := by simpa using hj
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hji)]
                exact hall j hj'
  | @bot _ _ _ _ _ A h0 h1 hf hc hwA =>
      subst h0 h1
      exact .inr ⟨[], e :: P, σ, _, Α, rfl, .nil, .inl ⟨A, rfl, .bot rfl rfl hf hc hwA⟩, .refl,
        .nil, .refl, .nil, fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | mutLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .srcLoan
            (Finset.Subset.refl _) .refl (fun _ _ _ h => by cases h)
            (fun _ _ _ he _ => by cases he)
            (fun h => by cases h with | mutLoan h => exact h) .mutLoan fun hr => ?_
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoanDeadLeft rfl rfl hd hc'⟩
  | @shrLoanDeadLeft _ _ _ _ α τ₂ τ₂' h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .srcLoan
            (Finset.Subset.refl _) .refl
            (fun x σ₁ _ h => by
              simp only [Ty.shrLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inl hd)
            (fun _ _ _ he _ => by cases he)
            (fun h => by cases h with | shrLoan h => exact h) .shrLoan fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanDeadLeft rfl rfl hd hc'⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : LftDead Γ ρ
      · rw [LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [Ty.size] at hm
          omega
        exact (ihm hn hlt hσ hwf hsub).peel .mutLoan .peelMut Ty.lifetimes_child_m457I.2.2.1 .refl
          (.mutLoanRight rfl rfl)
      · exact .inr ⟨[], e :: P, σ, _, Α, rfl, .nil,
          .inr (.inl ⟨ρ, τ', rfl, hρ, hsub, hf⟩),
          by simpa only [LftVar.monadLift_eq_ofOpt] using SubtypeTF.DescTgt_m186B.refl,
          by simpa only [LftVar.monadLift_eq_ofOpt] using Ty.TgtAlong_m457I.nil, .refl, .nil,
          fun w σ' hr hw => by
            cases hr
            simpa only [LftVar.monadLift_eq_ofOpt] using hw⟩
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .mutLoan .peelMut Ty.lifetimes_child_m457I.2.2.1 .refl
        (.mutLoanRight rfl rfl)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .shrLoan .peelShr Ty.lifetimes_child_m457I.2.2.2
        (by simpa only [LftVar.monadLift_eq_ofOpt] using LftSet.ArlBound.insert_shrLoan)
        (.shrLoanRight rfl rfl)
  | @cons _ _ _ _ T n τs τs' υs υs' h0 h1 hlenτ hcomp hlenυ hall hwf' =>
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hc := hall k hk
          rw [e₀] at hc
          have hlt : σ₀.size < (Ty.cons T n τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hc).down (.cons (List.getElem_mem _))
            (.cons (List.getElem?_eq_getElem _)) (Ty.lifetimes_cons_m457I (List.getElem_mem _))
            .refl (fun _ _ he _ => by cases he) (fun _ _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | cons hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .cons hget h) fun hr => ?_
          cases hr with
          | cons hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .cons rfl rfl hlenτ hcomp (by simpa using hlenυ)
                (fun j hj => ?_) hwf'⟩
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @consAdt _ _ _ _ T T_d n' αs' τs τs' υs τf hlenTV h0 h1 hd hl hlenτ hc hw hnc hex hf hlenυ hall =>
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hck := hall k hk
          rw [e₀] at hck
          have hlt : σ₀.size < (Ty.cons T n' τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          have hkf : k < τf.length := hlenυ ▸ hk
          have hF : (T_d.fieldTypes n' αs' τs')[k]? = some τf[k] := by
            subst hf
            exact List.getElem?_eq_getElem _
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down (by subst hf; exact .consAdt hd hlenTV _)
            (.consAdt hd hex hF) (Ty.ArlPathAt.fieldType_lifetimes_subset hF) .refl
            (fun _ _ he _ => by cases he) (fun _ _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | cons hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .cons hget h) fun hr => ?_
          cases hr with
          | cons hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .consAdt hlenTV rfl rfl hd hl hlenτ hc hw hnc hex hf
                (by simpa using hlenυ) fun j hj => ?_⟩
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @consVariants _ _ _ _ T n' τs τs' υs υs' V' h0 h1 hcore hlk hlenυ hall =>
      /- merge m638: a constructor below a set of variants (Subtype-Cons-Variants), as
         `SubtypeTF.fieldDescTr_m457I` -/
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hk' : k < υs'.length := hlenυ ▸ hk
          have hck := hall k hk
          rw [e₀] at hck
          have hlt : σ₀.size < (Ty.cons T n' τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          have hτ : SubtypeTF.DescTgt_m186B D Δ (.variants T τs' V') υs'[k] :=
            ⟨fun _ hw => (Ty.WellFormed.variants_inv hw).2 n' υs' hlk k hk',
              fun _ hv => Ty.ValidLifetimes_variants.mp hv υs' (Variants.lookup_mem hlk) _
                (List.getElem_mem hk')⟩
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down hτ
            (fun h => .variants hlk (List.getElem?_eq_getElem _) h)
            (fun x hx => Ty.mem_lifetimes_variants.mpr
              ⟨_, Variants.lookup_mem hlk, _, List.getElem_mem hk', hx⟩) .refl
            (fun _ _ he _ => by cases he) (fun _ _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | cons hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .cons hget h) fun hr => ?_
          cases hr with
          | @cons _ _ _ _ _ _ σ₀' _ _ _ hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => ?_⟩
              have hfld : ∀ j (hj : j < (υs.set k σ₀').length) (hj' : j < υs'.length),
                  SubtypeTF D Δ Γ Α (υs.set k σ₀')[j] υs'[j] := by
                intro j hj hj'
                have hj₀ : j < υs.length := by simpa using hj
                by_cases hjk : j = k
                · subst hjk
                  simp only [List.getElem_set_self]
                  exact hc'
                · simp only [List.getElem_set_ne (Ne.symm hjk)]
                  exact hall j hj₀
              have hlen' : (υs.set k σ₀').length = υs'.length := by simpa using hlenυ
              exact .consVariants rfl rfl
                (Subtype.cons_variants_fields hD hcore hwf hlk hlen'
                  fun j hj hj' => (hfld j hj hj').toSubtype)
                hlk hlen' fun j hj => hfld j hj (hlen' ▸ hj)
  | mutBorrowDeadRight h1 hd hf _ hc =>
      exact .inr ⟨[], e :: P, σ, τ, Α, rfl, .nil, .inr (.inr ⟨.inl ⟨_, _, _, h1, hd⟩, hf, h1 ▸ hc⟩),
        .refl, .nil, .refl, .nil, fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | shrBorrowDeadRight h1 hd hf hc =>
      exact .inr ⟨[], e :: P, σ, τ, Α, rfl, .nil, .inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩),
        .refl, .nil, .refl, .nil, fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | _ =>
      subst_vars
      cases hσ

/-! ### FILTER-KILL -/

/-- **FILTER-KILL on a filter-bounded index** (round m575A; m562I's FILTER-KILL on the BC side):
    when every member of `Α'` is below `c` or below a lifetime of `τ`, no `Hd` lifetime `γ ≤ a` is
    below a member of `Α'` — provided none is below `c`, none below a lifetime of `τ` (the walk's
    `hGF`) and none below `∅`. -/
theorem LftSet.ArlBound.filterKill_m575A {Γ : LftCtx} {c : Option Lifetime} {τ : Ty}
    {Α' : LftSet} (h : LftSet.ArlBound Γ {c} τ Α') {Hd : Lifetime → Prop} {a : Lifetime}
    (hc : ∀ γ, Hd γ → LftLe Γ (some γ) (some a) → ¬ LftLe Γ (some γ) c)
    (hτ : ∀ l ∈ τ.lifetimes, ∀ γ, Hd γ → LftLe Γ (some γ) (some a) →
      ¬ LftLe Γ (some γ) (some l))
    (hnone : ∀ γ, Hd γ → ¬ LftLe Γ (some γ) none) :
    ¬ ∃ γ, Hd γ ∧ LftLe Γ (some γ) (some a) ∧ ∃ b ∈ Α', LftLe Γ (some γ) b := by
  rintro ⟨γ, hγ, hγa, b, hb, hγb⟩
  obtain ⟨δ, hbδ, hδ⟩ := h b hb
  rcases hδ with hδ | hδ
  · rw [Finset.mem_singleton] at hδ
    subst hδ
    exact hc γ hγ hγa (hγb.trans hbδ)
  · cases δ with
    | none => exact hnone γ hγ (hγb.trans hbδ)
    | some z => exact hτ z (hδ z rfl) γ hγ hγa (hγb.trans hbδ)

/-- Proof-only (round m575A): **`γ` is below every source mutable borrow crossed on `P`** — for
    each `&c mut …` of `σ` at a prefix `P₁` of `P` entered by `deref`, `γ ≤ c`. -/
def Ty.CrossLe_m575A (Γ : LftCtx) (γ : Lifetime) (σ : Ty) (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (c : Option Lifetime) (τ_p τ_c : Ty), P = P₁ ++ .deref :: P₂ →
    Ty.LoanAtFP σ P₁ (.mutBorrow (LftVar.ofOpt c) τ_p τ_c) → LftLe Γ (some γ) c

/-- **A live lifetime below a member of a filter-tracked index is below every crossed borrow**,
    when it is below no lifetime of the target `τ` (the walk's `hGF`). -/
theorem Ty.SrcFilt_m575A.crossLe {Γ : LftCtx} {τ σ : Ty} {P : PathElems} {Α' : LftSet}
    (h : Ty.SrcFilt_m575A Γ τ σ P Α') {γ : Lifetime} (hγl : LftLiveOpt Γ (some γ))
    {b : Option Lifetime} (hb : b ∈ Α') (hγb : LftLe Γ (some γ) b)
    (hτ : ∀ l ∈ τ.lifetimes, ¬ LftLe Γ (some γ) (some l)) : Ty.CrossLe_m575A Γ γ σ P := by
  intro P₁ P₂ c τ_p τ_c hP hn
  obtain ⟨δ, hbδ, hδ⟩ := h P₁ P₂ c τ_p τ_c hP hn b hb
  rcases hδ with hδ | hδ
  · rw [Finset.mem_singleton] at hδ
    subst hδ
    exact hγb.trans hbδ
  · cases δ with
    | none => exact (hγl.not_le_none (hγb.trans hbδ)).elim
    | some z => exact (hτ z (hδ z rfl) (hγb.trans hbδ)).elim

end BorrowCheck.BC

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- **A value-level mutable borrow crossed on an `SLPathFP` path is a crossed source mutable
    borrow of its BC image**: `M` below the `MB` read at the value prefix `S₁` (`S = S₁ ++ deref ::
    S₂`) gives the image split `S' = S₁' ++ deref :: S₂'` with the `MB`'s view `&α mut (τ_p | ·)`
    at `S₁'` of `c.toBC`. -/
theorem Value.SLPathFP.mbCross_m575A {c : Value} {S : PathElems} {S' : BC.PathElems}
    (h : c.SLPathFP S S') {S₁ S₂ : PathElems} (hS : S = S₁ ++ .deref :: S₂) {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read c S₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ S₁' S₂', S' = S₁' ++ .deref :: S₂' ∧
      BC.Ty.LoanAtFP c.toBC S₁' (.mutBorrow (BC.LftVar.ofOpt α) τ_p w.toBC) := by
  obtain ⟨S₁', S₂'', hS', hs₁, hrest⟩ := h.splitV_m457I hS
  have hm := hrest _ hr
  cases hm with
  | mutBorrow hm' =>
      refine ⟨S₁', _, hS', ?_⟩
      have := hs₁.read_toBC hr
      simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using this

/-! ### The target peels at `M` keep the filter tracking -/

/-- Proof-only (round m575A): **`BC.SubtypeTF.ReachedMBTrR_m473A` with the filters tracked** in
    its congruence outcome (`BC.Ty.SrcFilt_m575A` on the index reached at `M`). -/
def BC.SubtypeTF.ReachedMBTrRF_m575A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α : BC.LftSet) (σ τ : BC.Ty) (P : BC.PathElems) (u : BC.Ty) : Prop :=
  (∃ (A : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ Γ Α' u (.bot A) ∧
    ∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' → BC.SubtypeTF D Δ Γ Α' w (.bot A) →
      BC.SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ (ρ : Option Lifetime) (τ' : BC.Ty) (Α' : BC.LftSet), ¬ BC.LftDead Γ ρ ∧
    BC.SubtypeTF D Δ (Γ.killOpt ρ) Α' u τ' ∧ BC.Forgettable D Δ Γ Α' true u ∧
    BC.Ty.TgtAlong_m457I D τ P (.mutLoan (BC.LftVar.ofOpt ρ) τ') ∧
    ∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' →
      BC.SubtypeTF D Δ Γ Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') → BC.SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧
    (∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' → BC.SubtypeTF D Δ Γ Α' w t →
      BC.SubtypeTF D Δ Γ Α σ' τ) ∧
    ((∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ' ∧ BC.LftDead Γ β) ∧
      BC.Forgettable D Δ Γ Α' false u ∧ BC.Compat D u t)) ∨
  (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Α' : BC.LftSet),
    BC.SubtypeTF D Δ Γ Α' u (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow β τ'_p τ'_c) ∧
    BC.Ty.TgtAlong_m457I D τ P (.mutBorrow β τ'_p τ'_c) ∧ BC.LftSet.ArlBound Γ Α τ Α' ∧
    BC.Ty.SrcFilt_m575A Γ τ σ P Α' ∧
    (∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' →
      BC.SubtypeTF D Δ Γ Α' w (.mutBorrow β τ'_p τ'_c) → BC.SubtypeTF D Δ Γ Α σ' τ))

/-- Forget the filter tracking. -/
theorem BC.SubtypeTF.ReachedMBTrRF_m575A.toR {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}
    (h : BC.SubtypeTF.ReachedMBTrRF_m575A D Δ Γ Α σ τ P u) :
    BC.SubtypeTF.ReachedMBTrR_m473A D Δ Γ Α σ τ P u := by
  rcases h with h | h | h | ⟨β, p, q, Β, hs, ht, hT, hB, -, hr⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨β, p, q, Β, hs, ht, hT, hB, hr⟩))

/-- **The target peels at a reached mutable borrow keep the filter tracking** (round m575A;
    `BC.SubtypeTF.reachedMBTrR_m473A` with `BC.Ty.SrcFilt_m575A` carried: SharedLoan-Right inserts
    a lifetime of the target, `BC.Ty.SrcFilt_m575A.insert`). -/
theorem BC.SubtypeTF.reachedMBTrRF_m575A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {a : Option Lifetime} {p c : BC.Ty} :
    ∀ (m : Nat) {Α' : BC.LftSet} {t : BC.Ty}, t.size < m →
      BC.SubtypeTF D Δ Γ Α' (.mutBorrow a p c) t → BC.SubtypeTF.DescTgt_m186B D Δ τ t →
      BC.Ty.TgtAlong_m457I D τ P t → BC.LftSet.ArlBound Γ Α τ Α' →
      BC.Ty.SrcFilt_m575A Γ τ σ P Α' →
      (∀ w σ', BC.Ty.LoanReplaceFP σ P (.mutBorrow a p c) w σ' →
        BC.SubtypeTF D Δ Γ Α' w t → BC.SubtypeTF D Δ Γ Α σ' τ) →
      BC.SubtypeTF.ReachedMBTrRF_m575A D Δ Γ Α σ τ P (.mutBorrow a p c) := by
  intro m
  induction m with
  | zero =>
      intro Α' t ht
      exact absurd ht (Nat.not_lt_zero _)
  | succ m ih =>
  intro Α' t ht h htg hT hB hF hrb
  have h₀ := h
  cases h with
  | refl he =>
      subst he
      exact .inr (.inr (.inr ⟨a, p, c, Α', h₀, htg, hT, hB, hF, hrb⟩))
  | mutBorrow _ h1 =>
      subst h1
      exact .inr (.inr (.inr ⟨_, _, _, Α', h₀, htg, hT, hB, hF, hrb⟩))
  | mutBorrowDeadRight h1 =>
      subst h1
      exact .inr (.inr (.inr ⟨_, _, _, Α', h₀, htg, hT, hB, hF, hrb⟩))
  | shrBorrowDeadRight h1 hd hf hcomp =>
      subst h1
      exact .inr (.inr (.inl ⟨_, Α', htg, hrb, ⟨_, _, rfl, hd⟩, hf, hcomp⟩))
  | bot h0 h1 =>
      subst h0 h1
      exact .inl ⟨_, Α', h₀, hrb⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : BC.LftDead Γ ρ
      · rw [BC.LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [BC.Ty.size] at ht
          omega
        exact ih hlt hsub (htg.trans .mutLoan) (hT.append_nil (.peelMut .nil)) hB hF
          fun w σ' hr hw => hrb w σ' hr (.mutLoanRight rfl rfl hw)
      · exact .inr (.inl ⟨ρ, τ', Α', hρ, hsub, hf,
          by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hT, fun w σ' hr hw => hrb w σ' hr
          (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hw)⟩)
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      exact ih hlt hsub (htg.trans .mutLoan) (hT.append_nil (.peelMut .nil)) hB hF
        fun w σ' hr hw => hrb w σ' hr (.mutLoanRight rfl rfl hw)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [BC.Ty.size] at ht
        omega
      have hρ : ∀ z, ρ = some z → z ∈ τ.lifetimes := by
        intro z hz
        apply hT.lifetimes_subset
        subst hz
        simp [BC.Ty.lifetimes]
      exact ih hlt hsub (htg.trans .shrLoan) (hT.append_nil (.peelShr .nil))
        (hB.insert_of_mem_m457I hρ) (hF.insert hρ)
        fun w σ' hr hw => hrb w σ' hr (.shrLoanRight rfl rfl hw)
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      have hlt : BC.Ty.size (.mutLoan (β >>= fun b => pure (BC.LftVar.free b)) τ_f) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resLoan) (hT.append_nil (.peelRes .nil)) hB hF
        fun w σ' hr hw => hrb w σ' hr (.resLoanRight rfl hd hc₁ hc₂ hw hw₁ hw₂)
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : BC.Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [BC.Ty.size] at ht ⊢
        omega
      exact ih hlt hsub (htg.trans .resBorrow) (hT.append_nil (.peelRB .nil)) hB hF
        fun w σ' hr hw => hrb w σ' hr (.resBorrowRight rfl hw hwτ)
  | _ => simp only [reduceCtorEq] at *

/-! ### The LLBCα wrappers -/

/-- **DESC-TRACK with filters at an activated node** (`Value.actDescTr_of_wf_m470I` with the filter
    tracking). -/
theorem Value.actDescTrF_m575A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u c n : Value} {τ_s : BC.Ty} {R : PathElems} {R' : BC.PathElems}
    (hD : D.WellFormed) (hwfu : u.WellFormed D Δ Γh Α ad) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hsR : c.SLPathFP R R') (hrn : Read c R n) :
    BC.SubtypeTF.FieldDescTrF_m575A D Δ.toBC Γh Α c.toBC τ_s R' n.toBC := by
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hfwf : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hty : HasType D Δ Γh Α c τ_s := by
    cases u with
    | activatedResBorrow =>
        simp only [Value.actStored, Value.childAt, Option.some.injEq] at hs hc
        subst hs hc
        exact hwfu.2.2
    | activatedResLoan =>
        simp only [Value.actStored, Value.childAt, Option.some.injEq] at hs hc
        subst hs hc
        exact hwfu.2.2.2
    | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
      | ifThenElse => simp [Value.actStored] at hs
  exact BC.SubtypeTF.fieldDescTrF_m575A hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (hsR.read_toBC hrn) hfwf (BC.Subtype.toTransFree hD hfwf hty)

/-- **DESC-TRACK with filters at a folded field** (`Value.fieldDescTr_of_wf_m457I` with the filter
    tracking). -/
theorem Value.fieldDescTrF_of_wf_m575A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {k : Nat} {R : PathElems} {R' : BC.PathElems} {u : Value} (hD : D.WellFormed)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γh Α ad)
    (hk : k < vs.length) (hsR : vs[k].SLPathFP R R') (hru : Read vs[k] R u) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.FieldDescTrF_m575A D Δ.toBC Γh Α vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R' u.toBC := by
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  exact ⟨T_d, hT, hk', BC.SubtypeTF.fieldDescTrF_m575A hD _ _ (Nat.lt_succ_self _)
    (Nat.lt_succ_self _) (hsR.read_toBC hru) hfwf ((hty trivial k hk hk').toTransFree hD hfwf)⟩

end BorrowCheck.LLBCA

end
