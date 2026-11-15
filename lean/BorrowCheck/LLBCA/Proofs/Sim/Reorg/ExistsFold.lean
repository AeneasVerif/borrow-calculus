/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExistsFold — the fold stage of BC's Reorg-Subtype-Exists
  (route R2 of `reports/report-reveal.md`, Checkpoint 28) at an LLBCα value.

  BC's fold stage, once its forget nodes are moved into the plain stage
  (`SpineFolds.preForget`), consists of Cons-Adt folds under congruences (`SpineConsFolds`).
  Read on an LLBCα value whose BC view is its source, every fold node met along a plain path
  (boxes, mutable borrows, the current of a reserved loan, tuples, unfolded ADTs) is an unfolded
  ADT, folded by Subtype-Adt at BC's binders (`Subtype.foldExists`), which become hidden.
  Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExistsUnfold
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.ConsFolds
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeFoldExists
public import BorrowCheck.LLBCA.Proofs.RetargetComplete
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Lists grown by a pool -/

/-- `v'` keeps the hidden lists of `v` and adds lifetimes of the pool `H` only: from
    `ListsWf(v)` and `lists(v) ∩ H = ∅`, `ListsWf(v')` and `lists(v') ⊆ lists(v) ∪ H`.
    Proof-only. -/
def Value.ListsGrown (H : Finset Lifetime) (v v' : Value) : Prop :=
  v.ListsWf → Disjoint v.hiddenLists H → v'.ListsWf ∧ v'.hiddenLists ⊆ v.hiddenLists ∪ H

theorem Value.ListsGrown.refl {H : Finset Lifetime} {v : Value} : Value.ListsGrown H v v :=
  fun hw _ => ⟨hw, Finset.subset_union_left⟩

/-- A node whose own list is empty or new (from `H₀`), whose children grow the lists of the
    children of `v` at the same edges by pairwise disjoint parts of the pool, disjoint from
    `H₀`. -/
theorem Value.ListsGrown.of_node {H H₀ : Finset Lifetime} {v v' : Value}
    (Hc : PathElem → Finset Lifetime)
    (hown : v'.ownList = [] ∨ (v'.ownList.Nodup ∧ v'.ownList.toFinset ⊆ H₀)) (hH₀ : H₀ ⊆ H)
    (hch : ∀ e c', v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧
      Value.ListsGrown (Hc e) c c' ∧ Hc e ⊆ H ∧ Disjoint (Hc e) H₀)
    (hdis : ∀ e e' c c', e ≠ e' → v'.childAt e = some c → v'.childAt e' = some c' →
      Disjoint (Hc e) (Hc e')) :
    Value.ListsGrown H v v' := by
  intro hw hd
  have hk : ∀ e c', v'.childAt e = some c' → ∃ c, v.childAt e = some c ∧
      c'.ListsWf ∧ c'.hiddenLists ⊆ c.hiddenLists ∪ Hc e ∧ Hc e ⊆ H ∧ Disjoint (Hc e) H₀ := by
    intro e c' h
    obtain ⟨c, hc, hg, hsub, hdis₀⟩ := hch e c' h
    have hdc : Disjoint c.hiddenLists (Hc e) :=
      Finset.disjoint_of_subset_left (Value.hiddenLists_childAt hc)
        (Finset.disjoint_of_subset_right hsub hd)
    obtain ⟨hw', hs'⟩ := hg (hw.child hc) hdc
    exact ⟨c, hc, hw', hs', hsub, hdis₀⟩
  have hownH : v'.ownList.toFinset ⊆ H₀ := by
    rcases hown with h | h
    · rw [h]
      exact Finset.empty_subset _
    · exact h.2
  refine ⟨.of_node ?_ ?_ ?_, ?_⟩
  · rcases hown with h | h
    · rw [h]
      exact List.nodup_nil
    · exact h.1
  · intro e c' hc'
    obtain ⟨c, hc, hwc', hsub, hHc, hdis₀⟩ := hk e c' hc'
    refine ⟨hwc', Finset.disjoint_iff_inter_eq_empty.mp ?_⟩
    refine Finset.disjoint_of_subset_left hownH ?_
    refine Finset.disjoint_of_subset_right hsub (Finset.disjoint_union_right.mpr ⟨?_, ?_⟩)
    · exact Finset.disjoint_of_subset_left hH₀
        (Finset.disjoint_of_subset_right (Value.hiddenLists_childAt hc) hd.symm)
    · exact hdis₀.symm
  · intro e e' c₁' c₂' hne hc₁' hc₂'
    obtain ⟨c₁, hc₁, -, hsub₁, hH₁, -⟩ := hk e c₁' hc₁'
    obtain ⟨c₂, hc₂, -, hsub₂, hH₂, -⟩ := hk e' c₂' hc₂'
    refine Finset.disjoint_iff_inter_eq_empty.mp ?_
    refine Finset.disjoint_of_subset_left hsub₁ (Finset.disjoint_of_subset_right hsub₂ ?_)
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, hdis e e' c₁' c₂' hne hc₁' hc₂'⟩⟩
    · exact Finset.disjoint_iff_inter_eq_empty.mpr (hw.child_inter_child hne hc₁ hc₂)
    · exact Finset.disjoint_of_subset_left (Value.hiddenLists_childAt hc₁)
        (Finset.disjoint_of_subset_right hH₂ hd)
    · exact Finset.disjoint_of_subset_right (Value.hiddenLists_childAt hc₂)
        (Finset.disjoint_of_subset_left hH₁ hd.symm)
  · refine Value.hiddenLists_subset_of (fun T n cons αs? τs υs ηs τ_h_0? he η hη => ?_) ?_
    · subst he
      exact Finset.mem_union_right _ (hH₀ (hownH (List.mem_toFinset.mpr hη)))
    · intro e c' hc'
      obtain ⟨c, hc, -, hsub, hHc, -⟩ := hk e c' hc'
      exact hsub.trans (Finset.union_subset_union (Value.hiddenLists_childAt hc) hHc)

/-- A node with no own list and a single child edge. -/
theorem Value.ListsGrown.unary {H : Finset Lifetime} {v v' c c' : Value} {e₀ : PathElem}
    (hown : v'.ownList = []) (hc : v.childAt e₀ = some c)
    (hch : ∀ e x, v'.childAt e = some x → e = e₀ ∧ x = c') (hg : Value.ListsGrown H c c') :
    Value.ListsGrown H v v' := by
  refine Value.ListsGrown.of_node (H₀ := ∅) (fun _ => H) (.inl hown) (Finset.empty_subset _)
    (fun e x hx => ?_) (fun e e' x x' hne hx hx' => ?_)
  · obtain ⟨rfl, rfl⟩ := hch e x hx
    exact ⟨c, hc, hg, subset_rfl, Finset.disjoint_empty_right _⟩
  · exact absurd ((hch e x hx).1.trans (hch e' x' hx').1.symm) hne

/-! ### The fold stage at a value -/

/-- BC's fold stage (`SpineConsFolds`) read on an LLBCα value `v` whose BC view is the source:
    `u` is `toBC(v)` with Cons-Adt folds at binders `γ⃗` of the pool `H`, where every fold node
    is an unfolded ADT met along a plain path (boxes, mutable borrows, the current of a reserved
    loan, tuples, unfolded ADTs). Proof-only. -/
inductive PlainFolds (D : BC.DeclCtx) : Finset Lifetime → Value → BC.Value → Prop where
  | refl : ∀ {H : Finset Lifetime} {v : Value} {u : BC.Value},
      u = v.toBC →
      PlainFolds D H v u
  | box : ∀ {H : Finset Lifetime} {v w : Value} {u b : BC.Value},
      v = .box w →
      u = .box b →
      PlainFolds D H w b →
      PlainFolds D H v u
  | mutBorrow : ∀ {H : Finset Lifetime} {v w : Value} {u b : BC.Value} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      u = .mutBorrow α τ_p b →
      PlainFolds D H w b →
      PlainFolds D H v u
  | resLoan : ∀ {H : Finset Lifetime} {v w : Value} {u b : BC.Value} {ℓ : LoanId}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime} {vis : Bool} {τ_p τ_f : BC.Value}
      {τs : List BC.Value},
      v = .resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs →
      u = .resLoan α τ_p b β (latestFuture τ_f τs) →
      PlainFolds D H w b →
      PlainFolds D H v u
  | tuple : ∀ {H : Finset Lifetime} {v : Value} {u : BC.Value} {ws : List Value}
      {bs : List BC.Value} {Hs : List (Finset Lifetime)},
      v = .tuple ws →
      u = .tuple bs →
      (hlen : ws.length = bs.length) →
      PoolSplit H Hs →
      (hlenH : Hs.length = ws.length) →
      (∀ k (hk : k < ws.length), PlainFolds D (Hs[k]'(by omega)) ws[k] (bs[k]'(by omega))) →
      PlainFolds D H v u
  | cons : ∀ {H : Finset Lifetime} {v : Value} {u : BC.Value} {T : String} {n : Nat}
      {τs : List BC.Value} {ws : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
      {bs : List BC.Value} {Hs : List (Finset Lifetime)},
      v = .adt T n true none τs ws ηs τ_h_0? →
      u = .cons T n τs bs →
      (hlen : ws.length = bs.length) →
      PoolSplit H Hs →
      (hlenH : Hs.length = ws.length) →
      (∀ k (hk : k < ws.length), PlainFolds D (Hs[k]'(by omega)) ws[k] (bs[k]'(by omega))) →
      PlainFolds D H v u
  /-- A Cons-Adt fold at the binders `γ⃗` of the pool, of an unfolded ADT. -/
  | consAdt : ∀ {H : Finset Lifetime} {v : Value} {u : BC.Value} {T : String}
      {T_d : BC.TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
      {τs τs' τf : List BC.Value} {ws : List Value} {ηs γs : List Lifetime}
      {τ_h_0? : Option BC.Value} {Hs : List (Finset Lifetime)},
      v = .adt T n true none τs ws ηs τ_h_0? →
      u = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      n < T_d.constructors.length →
      γs.length = (T_d.ctorExists n).length →
      γs.toFinset ⊆ H →
      γs.Nodup →
      T_d.fieldTypes n αs' τs' (γs.map some) = τf →
      ws.length = (T_d.ctor n).fields.length →
      PoolSplit (H \ γs.toFinset) Hs →
      (hlenH : Hs.length = ws.length) →
      (∀ k (hk : k < ws.length) (hk' : k < τf.length),
        PlainFolds D (Hs[k]'(by omega)) ws[k] τf[k]) →
      PlainFolds D H v u

/-- The result of the fold stage at `v`: an LLBCα subtype `w` of `v` in `Γ` (for every loan
    set containing those of `v`) whose BC view is `u`, valid where `v` and `u` are, whose lists
    grow by the pool `H`. Proof-only. -/
def FoldOut (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (H : Finset Lifetime) (v : Value)
    (u : BC.Value) : Prop :=
  ∃ w : Value,
    (∀ Λ : Finset LoanId, v.loanSet ⊆ Λ → Subtype D Δ Γ ∅ Λ v w) ∧
    w.toBC = u ∧
    (v.AllValidLifetimes Γ → BC.Value.AllValidLifetimes Γ u → w.AllValidLifetimes Γ) ∧
    Value.ListsGrown H v w

private theorem loanSet_childAt {v c : Value} {e : PathElem} (h : v.childAt e = some c) :
    c.loanSet ⊆ v.loanSet := by
  intro ℓ hmem
  have hr : Read v [e] c := Read.cons_iff.mpr ⟨c, h, .base rfl rfl⟩
  have hmem' : ℓ ∈ c.loans := by simpa [Value.loanSet] using hmem
  simpa [Value.loanSet] using hr.loans_subset ℓ hmem'

private theorem childAt_box {t c : Value} {e : PathElem}
    (h : (Value.box t).childAt e = some c) : e = .deref ∧ c = t := by
  cases e with
  | deref => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {t c : Value} {e : PathElem}
    (h : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p t).childAt e = some c) : e = .deref ∧ c = t := by
  cases e with
  | deref => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

private theorem childAt_resLoan {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {t c : Value}
    {e : PathElem}
    (h : (Value.resLoan res ℓ α₀ α τ_p t vis β₀ β τ_f τs).childAt e = some c) :
    e = .loan ∧ c = t := by
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj h).symm⟩
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

/-- The children of a tuple or of an ADT value are its fields. -/
private theorem childAt_fields {mk : List Value → Value} {ws : List Value}
    (hmk : ∀ e, (mk ws).childAt e = match e with | .field k => ws[k]? | _ => none)
    {e : PathElem} {c : Value} (h : (mk ws).childAt e = some c) :
    ∃ k, ∃ hk : k < ws.length, e = .field k ∧ c = ws[k] := by
  rw [hmk e] at h
  cases e with
  | field k =>
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
      exact ⟨k, hk, rfl, rfl⟩
  | var | deref | loan | cycle | bot | ifThenElse => simp at h

private theorem childAt_tuple_eq (ws : List Value) (e : PathElem) :
    (Value.tuple ws).childAt e = match e with | .field k => ws[k]? | _ => none := by
  cases e with
  | field k => rfl
  | var | deref | loan | cycle | bot | ifThenElse => rfl

private theorem childAt_adt_eq (T : String) (n : Nat) (cons : Bool)
    (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (ws : List Value)
    (ηs : List Lifetime) (τ_h_0? : Option BC.Value) (e : PathElem) :
    (Value.adt T n cons αs? τs ws ηs τ_h_0?).childAt e =
      match e with | .field k => ws[k]? | _ => none := by
  cases e with
  | field k => rfl
  | var | deref | loan | cycle | bot | ifThenElse => rfl

/-- The part of the pool given to the child at an edge. -/
private def fieldPool (Hs : List (Finset Lifetime)) : PathElem → Finset Lifetime
  | .field k => Hs[k]?.getD ∅
  | _ => ∅

/-- `Value.ListsGrown.of_node` for a node whose children are its fields, grown by the parts of
    a pool split. -/
private theorem listsGrown_fields {H H₀ : Finset Lifetime} {v v' : Value}
    {ws ws' : List Value} {Hs : List (Finset Lifetime)}
    (hown : v'.ownList = [] ∨ (v'.ownList.Nodup ∧ v'.ownList.toFinset ⊆ H₀)) (hH₀ : H₀ ⊆ H)
    (hv : ∀ e, v.childAt e = match e with | .field k => ws[k]? | _ => none)
    (hv' : ∀ e, v'.childAt e = match e with | .field k => ws'[k]? | _ => none)
    (hlen : ws'.length = ws.length) (hlenH : Hs.length = ws.length)
    (hP : PoolSplit (H \ H₀) Hs)
    (hg : ∀ k (hk : k < ws.length),
      Value.ListsGrown (Hs[k]'(by omega)) ws[k] (ws'[k]'(by omega))) :
    Value.ListsGrown H v v' := by
  refine Value.ListsGrown.of_node (fieldPool Hs) hown hH₀ (fun e c' hc' => ?_)
    (fun e e' c₁ c₂ hne hc₁ hc₂ => ?_)
  · obtain ⟨k, hk, rfl, rfl⟩ := childAt_fields (mk := fun _ => v') (ws := ws') hv' hc'
    have hkH : k < Hs.length := by omega
    have hpool : fieldPool Hs (.field k) = Hs[k] := by
      simp only [fieldPool, List.getElem?_eq_getElem hkH, Option.getD_some]
    have hsub : Hs[k] ⊆ H \ H₀ := hP.1 k hkH
    refine ⟨ws[k]'(by omega), ?_, ?_, ?_, ?_⟩
    · rw [hv]
      exact List.getElem?_eq_getElem _
    · rw [hpool]
      exact hg k (by omega)
    · rw [hpool]
      exact hsub.trans Finset.sdiff_subset
    · rw [hpool]
      exact Finset.disjoint_of_subset_left hsub Finset.sdiff_disjoint
  · obtain ⟨k, hk, rfl, -⟩ := childAt_fields (mk := fun _ => v') (ws := ws') hv' hc₁
    obtain ⟨j, hj, rfl, -⟩ := childAt_fields (mk := fun _ => v') (ws := ws') hv' hc₂
    have hkj : k ≠ j := fun he => hne (he ▸ rfl)
    simp only [fieldPool, List.getElem?_eq_getElem (show k < Hs.length by omega),
      List.getElem?_eq_getElem (show j < Hs.length by omega), Option.getD_some]
    exact hP.2 k j (by omega) (by omega) hkj

/-- Choosing the results at the fields. -/
private theorem exists_vals {n : Nat} {P : (i : Nat) → i < n → Value → Prop}
    (h : ∀ i (hi : i < n), ∃ w, P i hi w) :
    ∃ ws : List Value, ws.length = n ∧ ∀ i (hi : i < n) (h₁ : i < ws.length), P i hi ws[i] := by
  classical
  refine ⟨List.ofFn fun i : Fin n => Classical.choose (h i i.2), by simp, fun i hi _ => ?_⟩
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h i hi)

private theorem values_allValid_of_get {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih fun i hi => h (i + 1) (by simpa using hi)⟩

/-- The fields of a list of field results, written as a value list. -/
private theorem fields_fold {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ws : List Value}
    {bs : List BC.Value} {Hs : List (Finset Lifetime)} (hlen : ws.length = bs.length)
    (hlenH : Hs.length = ws.length)
    (h : ∀ k (hk : k < ws.length),
      FoldOut D Δ Γ (Hs[k]'(by omega)) ws[k] (bs[k]'(by omega))) :
    ∃ ws' : List Value, ∃ hlen' : ws'.length = ws.length,
      (∀ k (hk : k < ws.length) (Λ : Finset LoanId), ws[k].loanSet ⊆ Λ →
        Subtype D Δ Γ ∅ Λ ws[k] (ws'[k]'(by omega))) ∧
      ws'.map Value.toBC = bs ∧
      (∀ k (hk : k < ws.length), ws[k].AllValidLifetimes Γ →
        BC.Value.AllValidLifetimes Γ (bs[k]'(by omega)) →
        (ws'[k]'(by omega)).AllValidLifetimes Γ) ∧
      (∀ k (hk : k < ws.length),
        Value.ListsGrown (Hs[k]'(by omega)) ws[k] (ws'[k]'(by omega))) := by
  obtain ⟨ws', hlen', hP⟩ := exists_vals (n := ws.length)
    (P := fun k hk w => (∀ Λ : Finset LoanId, ws[k].loanSet ⊆ Λ → Subtype D Δ Γ ∅ Λ ws[k] w) ∧
      w.toBC = bs[k]'(by omega) ∧
      (ws[k].AllValidLifetimes Γ → BC.Value.AllValidLifetimes Γ (bs[k]'(by omega)) →
        w.AllValidLifetimes Γ) ∧
      Value.ListsGrown (Hs[k]'(by omega)) ws[k] w) h
  refine ⟨ws', hlen', fun k hk => (hP k hk (by omega)).1, ?_,
    fun k hk => (hP k hk (by omega)).2.2.1, fun k hk => (hP k hk (by omega)).2.2.2⟩
  refine List.ext_getElem (by simp [hlen', hlen]) fun k h₁ h₂ => ?_
  simp only [List.getElem_map]
  exact (hP k (by simp at h₁; omega) (by simp at h₁; omega)).2.1

/-- **The fold stage at a value**: every fold node is folded by Subtype-Adt at BC's binders,
    which are hidden in `Γ`. -/
theorem PlainFolds.fold {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    (hseal : Γ.sealed = false) {H : Finset Lifetime} {v : Value} {u : BC.Value}
    (h : PlainFolds D H v u) :
    v.WellFormed D Δ Γ ∅ → H ⊆ Γ.hidden → (∀ γ ∈ H, BC.LftLive Γ.toLftCtx γ) →
      FoldOut D Δ Γ H v u := by
  induction h with
  | refl hu =>
      intro _ _ _
      subst hu
      exact ⟨_, fun _ _ => .refl rfl, rfl, fun h _ => h, .refl⟩
  | @box H v w u b hv hu _ ih =>
      intro hwf hH hHl
      subst hv hu
      obtain ⟨w', hs, he, hal, hg⟩ := ih hwf hH hHl
      refine ⟨.box w', fun Λ hΛ => .box rfl rfl (hs Λ hΛ), ?_, ?_, ?_⟩
      · simp only [Value.toBC, he]
      · intro h₁ h₂
        rw [BC.Value.AllValidLifetimes_box] at h₂
        exact hal h₁ h₂
      · exact Value.ListsGrown.unary rfl rfl (fun e x hx => childAt_box hx) hg
  | @mutBorrow H v w u b ℓ α₀ α τ_p_0 τ_p hv hu _ ih =>
      intro hwf hH hHl
      subst hv hu
      have hwfw : w.WellFormed D Δ Γ ∅ := by
        have h := hwf.2.2.2.1
        rwa [BC.LftSet.filterLe_empty] at h
      obtain ⟨w', hs, he, hal, hg⟩ := ih hwfw hH hHl
      have hc : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).childAt .deref = some w := rfl
      refine ⟨.mutBorrow ℓ α₀ α τ_p_0 τ_p w', fun Λ hΛ => ?_, ?_, ?_, ?_⟩
      · refine .mutBorrow rfl rfl (.refl rfl) (BC.Subtype.refl' _) ?_
        rw [BC.LftSet.filterLe_empty]
        exact hs _ ((loanSet_childAt hc).trans (hΛ.trans (Finset.subset_insert _ _)))
      · simp only [Value.toBC, he]
      · intro h₁ h₂
        rw [BC.Value.AllValidLifetimes_mutBorrow] at h₂
        exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, hal h₁.2.2.2.2 h₂.2.2⟩
      · exact Value.ListsGrown.unary rfl hc (fun e x hx => childAt_mutBorrow hx) hg
  | @resLoan H v w u b ℓ α₀ β₀ α β vis τ_p τ_f τs hv hu _ ih =>
      intro hwf hH hHl
      subst hv hu
      have hwfw : w.WellFormed D Δ Γ ∅ := by
        have h := hwf.2.2.2.1
        rwa [BC.LftSet.filterLe_empty] at h
      obtain ⟨w', hs, he, hal, hg⟩ := ih hwfw hH hHl
      have hc : (Value.resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs).childAt .loan = some w := rfl
      have hread : PlainRead (.resLoan true ℓ α₀ α τ_p w vis β₀ β τ_f τs) [.loan] w :=
        .resLoan rfl rfl (.base rfl rfl)
      refine ⟨.resLoan true ℓ α₀ α τ_p w' vis β₀ β τ_f τs, fun Λ hΛ => ?_, ?_, ?_, ?_⟩
      · refine hread.subtype_write (.resLoan rfl rfl rfl (.base rfl rfl)) hwf hΛ ?_
        rw [hread.alphaAt_empty]
        exact hs _ ((loanSet_childAt hc).trans hΛ)
      · simp only [Value.toBC, he]
      · intro h₁ h₂
        rw [BC.Value.AllValidLifetimes_resLoan] at h₂
        exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.1, hal h₁.2.2.2.2.1 h₂.2.2.2.1,
          h₁.2.2.2.2.2⟩
      · exact Value.ListsGrown.unary rfl hc (fun e x hx => childAt_resLoan hx) hg
  | @tuple H v u ws bs Hs hv hu hlen hP hlenH _ ih =>
      intro hwf hH hHl
      subst hv hu
      have hHk : ∀ k (hk : k < Hs.length), Hs[k] ⊆ H := hP.1
      obtain ⟨ws', hlen', hs, hto, hal, hg⟩ := fields_fold (Δ := Δ) (Γ := Γ) hlen hlenH
        fun k hk => ih k hk (Values.WellFormed.get hwf k hk) ((hHk k (by omega)).trans hH)
          fun γ hγ => hHl γ (hHk k (by omega) hγ)
      refine ⟨.tuple ws', fun Λ hΛ => ?_, ?_, ?_, ?_⟩
      · refine .tuple rfl rfl hlen'.symm fun k hk => hs k hk _ ?_
        have hc : (Value.tuple ws).childAt (.field k) = some ws[k] := by
          simp [Value.childAt]
        exact (loanSet_childAt hc).trans (hΛ.trans
          (Finset.subset_union_left.trans Finset.subset_union_left))
      · simp only [Value.toBC, hto]
      · intro h₁ h₂
        rw [BC.Value.AllValidLifetimes_tuple] at h₂
        refine values_allValid_of_get fun k hk => hal k (by omega)
          (Values.AllValidLifetimes.get h₁ k (by omega)) (h₂ _ (List.getElem_mem _))
      · exact listsGrown_fields (H₀ := ∅) (.inl rfl) (Finset.empty_subset _)
          (childAt_tuple_eq ws) (childAt_tuple_eq ws') hlen' hlenH
          (by rwa [Finset.sdiff_empty]) hg
  | @cons H v u T n τs ws ηs τ_h_0? bs Hs hv hu hlen hP hlenH _ ih =>
      intro hwf hH hHl
      subst hv hu
      have hHk : ∀ k (hk : k < Hs.length), Hs[k] ⊆ H := hP.1
      obtain ⟨ws', hlen', hs, hto, hal, hg⟩ := fields_fold (Δ := Δ) (Γ := Γ) hlen hlenH
        fun k hk => ih k hk (Values.WellFormed.get hwf.1 k hk) ((hHk k (by omega)).trans hH)
          fun γ hγ => hHl γ (hHk k (by omega) hγ)
      refine ⟨.adt T n true none τs ws' [] none, fun Λ hΛ => ?_, ?_, ?_, ?_⟩
      · refine .adt rfl rfl (by simp) (by simp) (Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩)
          (fun _ h => (h rfl).elim) rfl (fun _ _ => BC.Compat.refl rfl)
          (fun _ _ h => by cases h) (fun _ => rfl) (fun _ h => by cases h.1) hlen'.symm
          (fun k hk => hs k hk _ ?_) (fun h => by cases h)
        have hc : (Value.adt T n true none τs ws ηs τ_h_0?).childAt (.field k) = some ws[k] := by
          simp [Value.childAt]
        exact (loanSet_childAt hc).trans (hΛ.trans
          (Finset.subset_union_left.trans Finset.subset_union_left))
      · simp only [Value.toBC, hto]
      · intro h₁ h₂
        rw [BC.Value.AllValidLifetimes_cons] at h₂
        refine ⟨values_allValid_of_get fun k hk => hal k (by omega)
          (Values.AllValidLifetimes.get h₁.1 k (by omega)) (h₂ _ (List.getElem_mem _)), ?_⟩
        intro η hη
        cases hη
      · exact listsGrown_fields (H₀ := ∅) (.inl rfl) (Finset.empty_subset _)
          (childAt_adt_eq T n true none τs ws ηs τ_h_0?)
          (childAt_adt_eq T n true none τs ws' [] none) hlen' hlenH
          (by rwa [Finset.sdiff_empty]) hg
  | @consAdt H v u T T_d n αs' τs τs' τf ws ηs γs τ_h_0? Hs hv hu hT hlenα hlenτ hc hn hlenγ
      hγ hnd hτf hlenw hP hlenH _ ih =>
      intro hwf hH hHl
      subst hv hu
      have hlenf : τf.length = ws.length := by
        rw [← hτf, hlenw]
        simp [BC.TypeDecl.fieldTypes, BC.Constructor.types]
      have hHk : ∀ k (hk : k < Hs.length), Hs[k] ⊆ H := fun k hk =>
        (hP.1 k hk).trans Finset.sdiff_subset
      obtain ⟨ws', hlen', hs, hto, hal, hg⟩ := fields_fold (Δ := Δ) (Γ := Γ) hlenf.symm hlenH
        fun k hk => ih k hk (by omega) (Values.WellFormed.get hwf.1 k hk)
          ((hHk k (by omega)).trans hH) fun γ hγ => hHl γ (hHk k (by omega) hγ)
      have htypes : ∀ k (hk : k < ws'.length)
          (hk' : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length),
          ws'[k].toBC = (T_d.fieldTypes n αs' τs' (γs.map some))[k] := by
        intro k hk hk'
        have h := congrArg (fun l => l[k]?) hto
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
          ← hτf, List.getElem?_eq_getElem hk'] at h
        exact Option.some.inj h
      refine ⟨.adt T n false (some αs') τs' ws' γs
          (if γs ≠ [] then some (.adt T αs' τs') else none), fun Λ hΛ => ?_, ?_, ?_, ?_⟩
      · refine Subtype.foldExists hT hlenα hn hlenτ hc (hγ.trans hH) hnd hlenγ
          (fun _ => hseal) hlen'.symm (fun k hk => hs k hk _ ?_) htypes
        have hc' : (Value.adt T n true none τs ws ηs τ_h_0?).childAt (.field k) = some ws[k] := by
          simp [Value.childAt]
        exact (loanSet_childAt hc').trans (hΛ.trans
          (Finset.subset_union_left.trans (Finset.subset_union_left.trans
            Finset.subset_union_left)))
      · simp only [Value.toBC, coeLft_eq_map]
      · intro h₁ h₂
        have h₂' := h₂
        rw [BC.Value.AllValidLifetimes_adt] at h₂
        have hαs : ∀ α ∈ αs', BC.LftLiveOpt Γ.toLftCtx α :=
          fun α hα => BC.LftLiveOptV_ofOpt.mp (h₂.1 _ (List.mem_map_of_mem hα))
        refine ⟨hαs, h₂.2, values_allValid_of_get fun k hk => ?_, fun η hη =>
          hHl η (hγ (List.mem_toFinset.mpr hη)), fun τ_h_0 hpin => ?_⟩
        · refine hal k (by omega) (Values.AllValidLifetimes.get h₁.1 k (by omega)) ?_
          refine BC.TypeDecl.fieldTypes_allLive hD hT hαs h₂.2 n (fun γ hmem => ?_)
            (by rw [hτf]; exact List.getElem_mem _)
          obtain ⟨γ', hγ', rfl⟩ := List.mem_map.mp hmem
          exact hHl γ' (hγ (List.mem_toFinset.mpr hγ'))
        · by_cases hne : γs ≠ []
          · rw [if_pos hne] at hpin
            cases hpin
            rw [coeLft_eq_map]
            exact h₂'
          · rw [if_neg hne] at hpin
            cases hpin
      · exact listsGrown_fields (H₀ := γs.toFinset) (.inr ⟨hnd, subset_rfl⟩) hγ
          (childAt_adt_eq T n true none τs ws ηs τ_h_0?)
          (childAt_adt_eq T n false (some αs') τs' ws' γs _) hlen' hlenH hP hg

/-- **The fold stage at a value, retargeted**: the fold of `PlainFolds.fold`, followed by the
    strict cleanup (`Value.strictify`, as in `BC.Subtype.retargetValueSeal`), with the
    obligations of a retargeted binding. -/
theorem PlainFolds.retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hD : D.WellFormed) (hseal : Γ.sealed = false) {H : Finset Lifetime} {v : Value}
    {u : BC.Value} (h : PlainFolds D H v u) (hwt : v.WellFormed D Δ Γ ∅)
    (hal : v.AllValidLifetimes Γ) (hmb : v.MutBorrowLinked D Δ Γ Ω)
    (hsb : v.SharedBorrowLinked D Δ Γ Ω) (hfree : v.ListsFree Γ.toLftCtx)
    (hcon : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden)
    (hH : H ⊆ Γ.hidden) (hHl : ∀ γ ∈ H, BC.LftLive Γ.toLftCtx γ)
    (hu : BC.Value.AllValidLifetimes Γ.toLftCtx u) :
    ∃ t : Value, (∀ Λ : Finset LoanId, v.loanSet ⊆ Λ → Subtype D Δ Γ ∅ Λ v t) ∧
      t.toBC = u ∧ t.AllValidLifetimes Γ ∧ t.WellFormed D Δ Γ ∅ ∧ t.MutLoanLinked D Δ Γ ∧
      t.MutBorrowLinked D Δ Γ Ω ∧ t.SharedBorrowLinked D Δ Γ Ω ∧ Value.ListsGrown H v t := by
  obtain ⟨w, hs, he, halw, hg⟩ := h.fold (Δ := Δ) hD hseal hwt hH hHl
  have hs₀ := hs v.loanSet subset_rfl
  have hwP : w.WellFormed D Δ Γ ∅ true := hwt.subtype hD hs₀
  have hl : w.AllValidLifetimes Γ := halw hal hu
  have hisl : w.StrictIslands D Δ Γ := hs₀.strictIslands hD hwt.strictIslands
  have hfreeW : w.ListsFree Γ.toLftCtx :=
    Value.ListsFree.of_subset_union_hidden hfree hcon hs₀.hiddenLists_subset
  obtain ⟨hstrict, hcleanup⟩ := w.strictify (Γ := Γ.seal) hD
    ((Value.WellFormed.seal_iff hD).mpr hwP) hl ((Value.StrictIslands.seal_iff hD w).mpr hisl)
    hfreeW hcon
  have hcomb : ∀ Λ : Finset LoanId, v.loanSet ⊆ Λ → Subtype D Δ Γ ∅ Λ v w.strictView :=
    fun Λ hΛ => .transRule (hs Λ hΛ) (hcleanup (Λ ∪ v.loanSet)).unseal
  have hstrictΓ := (Value.WellFormed.seal_iff hD).mp hstrict
  obtain ⟨hmb', hsb'⟩ := (hcomb v.loanSet subset_rfl).linked hmb hsb
  refine ⟨w.strictView, hcomb, w.strictView_toBC.trans he, Value.strictView_allLive hl,
    hstrictΓ, hstrictΓ.mutLoanLinked, hmb', hsb', fun hw hd => ?_⟩
  obtain ⟨hw', hs'⟩ := hg hw hd
  obtain ⟨ht, hst⟩ := (Subtype.listsKept (hcleanup ∅) rfl) hw'
  exact ⟨ht, hst.trans hs'⟩

/-! ### The fold stage on the current frame -/

/-- `PlainFolds` binding by binding over the bindings of the current frame: the BC environment
    lists the named bindings, each folded at its own part of the pool `H`. Proof-only. -/
def BindingsPlainFolds (D : BC.DeclCtx) :
    Finset Lifetime → List (Binder × Value) → List (String × BC.Value) → Prop
  | _, [], [] => True
  | H, (.anon, _) :: bs, us => BindingsPlainFolds D H bs us
  | H, (.named x, v) :: bs, (y, u) :: us =>
      x = y ∧ ∃ H₁ H₂, H₁ ⊆ H ∧ H₂ ⊆ H ∧ Disjoint H₁ H₂ ∧
        PlainFolds D H₁ v u ∧ BindingsPlainFolds D H₂ bs us
  | _, _, _ => False

theorem PoolSplit.cons {H H₂ A : Finset Lifetime} {As : List (Finset Lifetime)}
    (hA : A ⊆ H) (hH₂ : H₂ ⊆ H) (hd : Disjoint A H₂) (h : PoolSplit H₂ As) :
    PoolSplit H (A :: As) := by
  refine ⟨fun k hk => ?_, fun k j hk hj hkj => ?_⟩
  · cases k with
    | zero => exact hA
    | succ k => exact (h.1 k (by simpa using hk)).trans hH₂
  · cases k with
    | zero =>
        cases j with
        | zero => exact absurd rfl hkj
        | succ j => exact Finset.disjoint_of_subset_right (h.1 j (by simpa using hj)) hd
    | succ k =>
        cases j with
        | zero => exact (Finset.disjoint_of_subset_right (h.1 k (by simpa using hk)) hd).symm
        | succ j => exact h.2 k j (by simpa using hk) (by simpa using hj) (fun he => hkj (he ▸ rfl))

private theorem RetargetedBindings.append' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Λ : Finset LoanId} {source target source' target' : List (Binder × Value)}
    (h : RetargetedBindings D Δ Γ Ω Λ source target)
    (h' : ∀ Λ' : Finset LoanId, RetargetedBindings D Δ Γ Ω Λ' source' target') :
    RetargetedBindings D Δ Γ Ω Λ (source ++ source') (target ++ target') := by
  induction h with
  | nil => exact h' _
  | cons hhead hsub _ ih => exact .cons hhead hsub ih

/-- The identity retargeting of a suffix of the bindings. -/
private theorem retargetId {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) :
    ∀ (pre suffix : List (Binder × Value)), Ω.bindings = pre ++ suffix →
      ∀ Λ : Finset LoanId, RetargetedBindings D Δ Γ Ω Λ suffix suffix
  | _, [], _, _ => .nil
  | pre, (b, v) :: tail, hbindings, Λ => by
      have hget : Ω.bindings[pre.length]? = some (b, v) := by
        rw [hbindings]
        simp
      have hread : EnvRead Ω ⟨pre.length, []⟩ v :=
        EnvRead.base (by unfold Env.lookup; rw [hget]; rfl) (Read.base rfl rfl)
      have hwt : Value.WellFormed D Δ Γ ∅ v := hwf.bindingsWf (b, v) (List.mem_of_getElem? hget)
      exact .cons ⟨rfl, fun _ hf => hf, .refl rfl, hwf.allLive_of_envRead hread, hwt,
          hwt.mutLoanLinked (hD := hwf.declsWf), hwf.mutBorrowLinked_of_envRead hread,
          hwf.sharedBorrowLinked_of_envRead hread⟩ (.refl rfl)
        (retargetId hwf (pre ++ [(b, v)]) tail (by simpa [List.append_assoc] using hbindings) _)

/-- **The fold stage on bindings**: each named binding of `suffix` is folded by
    `PlainFolds.retarget` at its own part of the pool. -/
private theorem foldBindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hD : D.WellFormed) (hseal : Γ.sealed = false) (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hfree : ∀ (π : Path) (v : Value), EnvRead Ω π v → v.ListsFree Γ.toLftCtx)
    (hcon : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden) :
    ∀ (pre suffix post : List (Binder × Value)) (targets : List (String × BC.Value))
      (H : Finset Lifetime) (Λ : Finset LoanId),
      Ω.loanSet ⊆ Λ → Ω.bindings = pre ++ suffix ++ post →
      BindingsPlainFolds D H suffix targets → H ⊆ Γ.hidden →
      (∀ γ ∈ H, BC.LftLive Γ.toLftCtx γ) →
      (∀ p ∈ targets, BC.Value.AllValidLifetimes Γ.toLftCtx p.2) →
      ∃ (out : List (Binder × Value)) (As : List (Finset Lifetime)),
        RetargetedBindings D Δ Γ Ω Λ suffix out ∧ bindingsToBC out = targets ∧
        ∃ (hlen : out.length = suffix.length) (hlenA : As.length = suffix.length),
          PoolSplit H As ∧
          ∀ k (hk : k < suffix.length), Value.ListsGrown (As[k]'(by omega)) suffix[k].2
            (out[k]'(by omega)).2
  | _, [], _, [], _, _, _, _, _, _, _, _ =>
      ⟨[], [], .nil, rfl, rfl, rfl, ⟨fun k hk => by simp at hk, fun k _ hk => by simp at hk⟩,
        fun k hk => by simp at hk⟩
  | _, [], _, _ :: _, _, _, _, _, h, _, _, _ => by simp [BindingsPlainFolds] at h
  | pre, (b, v) :: tail, post, targets, H, Λ, hΛ, hbindings, hf, hH, hHl, hall => by
      have hget : Ω.bindings[pre.length]? = some (b, v) := by
        rw [hbindings]
        simp [List.append_assoc]
      have hread : EnvRead Ω ⟨pre.length, []⟩ v :=
        EnvRead.base (by unfold Env.lookup; rw [hget]; rfl) (Read.base rfl rfl)
      have hal_v := hwf.allLive_of_envRead hread
      have hwt_v : Value.WellFormed D Δ Γ ∅ v := hwf.bindingsWf (b, v) (List.mem_of_getElem? hget)
      have hmut_v : v.MutLoanLinked D Δ Γ := hwt_v.mutLoanLinked (hD := hwf.declsWf)
      have hborrow_v : v.MutBorrowLinked D Δ Γ Ω := hwf.mutBorrowLinked_of_envRead hread
      have hshared_v : v.SharedBorrowLinked D Δ Γ Ω := hwf.sharedBorrowLinked_of_envRead hread
      have hbindings_tail : Ω.bindings = (pre ++ [(b, v)]) ++ tail ++ post := by
        simpa [List.append_assoc] using hbindings
      cases b with
      | anon =>
          simp only [BindingsPlainFolds] at hf
          obtain ⟨out, As, hout, hto, hlen, hlenA, hP, hg⟩ :=
            foldBindings hD hseal hwf hfree hcon (pre ++ [(.anon, v)]) tail post targets H
              (Λ ∪ v.loanSet) (hΛ.trans Finset.subset_union_left) hbindings_tail hf hH hHl hall
          refine ⟨(.anon, v) :: out, ∅ :: As,
            .cons ⟨rfl, fun _ hforget => hforget, .refl rfl, hal_v, hwt_v, hmut_v, hborrow_v,
              hshared_v⟩ (.refl rfl) hout, by simpa [bindingsToBC] using hto,
            by simp [hlen], by simp [hlenA],
            PoolSplit.cons (Finset.empty_subset _) subset_rfl (Finset.disjoint_empty_left _) hP,
            fun k hk => ?_⟩
          cases k with
          | zero => exact fun hw _ => ⟨hw, Finset.subset_union_left⟩
          | succ k => exact hg k (by simpa using hk)
      | named x =>
          cases targets with
          | nil => simp [BindingsPlainFolds] at hf
          | cons tgt targets =>
              obtain ⟨y, u⟩ := tgt
              simp only [BindingsPlainFolds] at hf
              obtain ⟨rfl, H₁, H₂, hH₁, hH₂, hd, hfv, hrest⟩ := hf
              obtain ⟨t, hs, hto_t, hal_t, hwt_t, hmut_t, hborrow_t, hshared_t, hg_t⟩ :=
                hfv.retarget (Ω := Ω) hD hseal hwt_v hal_v hborrow_v hshared_v
                  (hfree _ _ hread) hcon (hH₁.trans hH) (fun γ hγ => hHl γ (hH₁ hγ))
                  (hall (x, u) (List.mem_cons_self ..))
              have hvΛ : v.loanSet ⊆ Λ := hread.loanSet_subset.trans hΛ
              obtain ⟨out, As, hout, hto, hlen, hlenA, hP, hg⟩ :=
                foldBindings hD hseal hwf hfree hcon (pre ++ [(.named x, v)]) tail post targets
                  H₂ (Λ ∪ t.loanSet) (hΛ.trans Finset.subset_union_left) hbindings_tail hrest
                  (hH₂.trans hH) (fun γ hγ => hHl γ (hH₂ hγ))
                  (fun p hp => hall p (List.mem_cons_of_mem _ hp))
              refine ⟨(.named x, t) :: out, H₁ :: As,
                .cons ⟨rfl, by simp, (hs Ω.loanSet hread.loanSet_subset), hal_t, hwt_t, hmut_t,
                  hborrow_t, hshared_t⟩ (hs Λ hvΛ) hout, ?_, by simp [hlen], by simp [hlenA],
                PoolSplit.cons hH₁ hH₂ hd hP, fun k hk => ?_⟩
              · simp only [bindingsToBC, List.filterMap_cons]
                change (x, t.toBC) :: bindingsToBC out = (x, u) :: targets
                rw [hto_t, hto]
              · cases k with
                | zero => exact hg_t
                | succ k => exact hg k (by simpa using hk)

/-- `Γ` with the lifetimes `Α` hidden: the record context of Reorg-Subtype-Exists with `Β = ∅`
    and `𝒞 = ∅`, when no constraint of `Γ` mentions `Α`. Proof-only. -/
def LftCtx.hideSet (Γ : LftCtx) (Α : Finset Lifetime) : LftCtx :=
  { Γ with hidden := Γ.hidden ∪ Α }

/-- The binding at position `i` of `Ω` with its current frame replaced by `out` is the matching
    binding of `out`, or the unchanged binding of `Ω` past the current frame. -/
private theorem lookup_withCurFrame {Ω : Env} {out : List (Binder × Value)}
    (hlen : out.length = Ω.curFrame.bindings.length) {i : Nat} {v' : Value}
    (h : (Ω.withCurFrame out).lookup i = some v') :
    (∃ hi : i < out.length, v' = (out[i]'hi).2 ∧
        Ω.lookup i = some (Ω.curFrame.bindings[i]'(by omega)).2) ∨
      (out.length ≤ i ∧ Ω.lookup i = some v') := by
  unfold Env.lookup at h ⊢
  rw [Env.bindings_withCurFrame] at h
  rw [Ω.bindings_eq_curFrame_append]
  by_cases hi : i < out.length
  · left
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at h
    refine ⟨hi, (Option.some.inj h).symm, ?_⟩
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  · right
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_right (by omega)] at h
    rw [List.getElem?_append_right (by omega), ← hlen]
    exact h

/-- **The fold stage**: LLBCα Reorg-Subtype-Exists hiding `Α` (`Β = ∅`, `𝒞 = ∅`) folds every
    named binding of the current frame (`PlainFolds`) at its own part of `Α`, reaching BC's
    environment `Ω'`, valid in the hidden context. -/
theorem foldStage_sim {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Ω : Env} {Α : Finset Lifetime} {Ω' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (hΑ : Α ⊆ Γ.toBC.live) (hΑfrozen : Α ∩ Γ.frozen = ∅)
    (hcons : ∀ c ∈ Γ.constraints, c.shorter ∉ Α ∧ c.longer ∉ Α)
    (hfolds : BindingsPlainFolds D Α Ω.curFrame.bindings Ω'.bindings)
    (hvalid : BC.Env.AllValidLifetimes (Γ.hideSet Α).toBC Ω') :
    ∃ Ω_f : Env, Reorg D Δ Γ Ω (Γ.hideSet Α) Ω_f ∧
      Env.SimInvariant D Δ (Γ.hideSet Α) [] Ω_f ∧ Ω_f.toBC = Ω' ∧
      Env.VarsFrozenKept Ω Ω_f ∧ Ω_f.outFrames = Ω.outFrames := by
  have hconsΩ : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhid : Env.HiddenWf Γ Ω := hconsΩ ▸ hinv.core.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hconsΩ ▸ hinv.core.wellFormedAndLive
  have hctx : Γ.HiddenCtxWf := hinv.hiddenCtxWf
  set Γf := Γ.hideSet Α with hΓf
  have heq : Γ.toLftCtx = Γf.toLftCtx := rfl
  have hΑl : ∀ z ∈ Α, z ∈ Γ.live ∧ z ∉ Γ.hidden := by
    intro z hz
    have h := hΑ hz
    rw [hctx.toBC_live, Finset.mem_sdiff] at h
    exact h
  have hfilter : Γ.constraints.filter (fun c => c.shorter ∉ Α ∧ c.longer ∉ Α) = Γ.constraints :=
    Finset.filter_true_of_mem fun c hc => hcons c hc
  have hrec : Γf.IsRecord Γ.live Γ.frozen
      (Γ.constraints.filter (fun c => c.shorter ∉ Α ∧ c.longer ∉ Α) ∪ ∅)
      ((Γ.hidden \ ∅) ∪ Α) := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · rw [hfilter, Finset.union_empty]
      rfl
    · simp [Γf, LftCtx.hideSet]
  have hctxf : Γf.HiddenCtxWf :=
    hctx.subtypeExists (Β := ∅) (C := ∅) hΑ hΑfrozen (Finset.empty_subset _) (by simp) hrec
  have hwff : Env.WellFormedAndLive D Δ Γf Ω := hwf.of_toLftCtx_eq heq
  have hcon : ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γf.constraints →
      α ∉ Γf.hidden ∧ β ∉ Γf.hidden := hctxf.2.2
  have hall : ∀ p ∈ Ω'.bindings, BC.Value.AllValidLifetimes Γf.toLftCtx p.2 :=
    fun p hp => hctxf.allValid (hvalid p hp)
  obtain ⟨out, As, hout, hto, hlen, hlenA, hP, hg⟩ :=
    foldBindings (Δ := Δ) (Γ := Γf) hD hseal hwff (fun _ _ h => hhid.listsFree h) hcon []
      Ω.curFrame.bindings
      Ω.afterCurFrame.bindings Ω'.bindings Α Ω.loanSet subset_rfl
      (by simpa using Ω.bindings_eq_curFrame_append) hfolds
      (fun z hz => Finset.mem_union_right _ hz) (fun z hz => (hΑl z hz).1) hall
  set Ω_f := Ω.withCurFrame out with hΩf
  have hbindings : RetargetedBindings D Δ Γf Ω Ω.loanSet Ω.bindings Ω_f.bindings := by
    rw [hΩf, Env.bindings_withCurFrame]
    conv => lhs; rw [Ω.bindings_eq_curFrame_append]
    exact hout.append' (retargetId hwff Ω.curFrame.bindings Ω.afterCurFrame.bindings
      Ω.bindings_eq_curFrame_append)
  have hframes : Ω.frames = Ω_f.frames := (Env.frames_withCurFrame Ω out hlen).symm
  have htoBC : Ω_f.toBC = Ω' := by
    cases Ω' with
    | mk targets =>
        unfold Env.toBC
        rw [hΩf, Env.curFrame_bindings_withCurFrame]
        exact congrArg BC.Env.mk hto
  -- the lists of the folded environment
  let A : Nat → Finset Lifetime := fun i => if h : i < As.length then As[i] else ∅
  have hA : ∀ i, A i ⊆ Α := by
    intro i
    by_cases h : i < As.length
    · simp only [A, dif_pos h]
      exact hP.1 i h
    · simp only [A, dif_neg h]
      exact Finset.empty_subset _
  have hAdisj : ∀ i j, j ≠ i → ∀ z, z ∈ A i → z ∈ A j → False := by
    intro i j hji z hzi hzj
    by_cases hi : i < As.length
    · by_cases hj : j < As.length
      · simp only [A, dif_pos hi, dif_pos hj] at hzi hzj
        exact Finset.disjoint_left.mp (hP.2 i j hi hj (Ne.symm hji)) hzi hzj
      · simp [A, dif_neg hj] at hzj
    · simp [A, dif_neg hi] at hzi
  have hlistsΩ : Env.ListsIn Γ.hidden Ω := hhid.2.1
  have hhide : ∀ (i : Nat) (v' : Value), Ω_f.lookup i = some v' →
      ∃ v, Ω.lookup i = some v ∧ v'.ListsWf ∧ v'.hiddenLists ⊆ v.hiddenLists ∪ A i := by
    intro i v' hl'
    rcases lookup_withCurFrame hlen hl' with ⟨hi, rfl, hl⟩ | ⟨hi, hl⟩
    · obtain ⟨hwv, hsubv⟩ := hlistsΩ.read (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
      have hAi : A i = As[i]'(by omega) := by simp only [A, dif_pos (show i < As.length by omega)]
      have hd : Disjoint (Ω.curFrame.bindings[i]'(by omega)).2.hiddenLists (As[i]'(by omega)) :=
        Finset.disjoint_left.mpr fun z hz hzA => (hΑl z (hP.1 i (by omega) hzA)).2 (hsubv hz)
      obtain ⟨hw', hs'⟩ := hg i (by omega) hwv hd
      exact ⟨_, hl, hw', hAi ▸ hs'⟩
    · obtain ⟨hwv, -⟩ := hlistsΩ.read (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
      exact ⟨v', hl, hwv, Finset.subset_union_left⟩
  have hLsub : Ω_f.hiddenLists ⊆ Ω.hiddenLists ∪ Α := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := Env.mem_hiddenLists.mp hz
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
    have hl' : Ω_f.lookup i = some p.2 := by
      unfold Env.lookup
      rw [List.getElem?_eq_getElem hi, hpi]
      rfl
    obtain ⟨v, hl, -, hsub⟩ := hhide i p.2 hl'
    rcases Finset.mem_union.mp (hsub hzp) with h | h
    · exact Finset.mem_union_left _ (Env.hiddenLists_subset_of_lookup hl h)
    · exact Finset.mem_union_right _ (hA i h)
  have hX : Γ.hidden \ Ω.hiddenLists ⊆ Γf.hidden \ Ω_f.hiddenLists := by
    intro x hx
    obtain ⟨hxH, hxL⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxH, fun hxL' => ?_⟩
    rcases Finset.mem_union.mp (hLsub hxL') with h | h
    · exact hxL h
    · exact (hΑl x h).2 hxH
  have hout' : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω_f.outFrames.bindings →
      (.named x, v) ∈ Ω.outFrames.bindings := by
    intro x v hmem
    rwa [hΩf, Env.outFrames_bindings_withCurFrame] at hmem
  have hview : Env.OuterFramesViewFrozen Γf Ω_f := by
    have h : Env.OuterFramesViewFrozen Γ (Env.consAnonList [] Ω) := hinv.core.outerView
    rw [hconsΩ] at h
    exact h.of_subset subset_rfl hX hout'
  have hkept : Env.OuterFramesInitsKept Γf Ω_f := by
    have h : Env.OuterFramesInitsKept Γ (Env.consAnonList [] Ω) := hinv.core.outerKept
    rw [hconsΩ] at h
    exact h.of_subset subset_rfl hX hout'
  have havoid := hctxf.envAvoids_of_allValid hvalid
  have hnamed : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω_f.bindings →
      v.toBC.lifetimes ∩ Γf.hidden = ∅ := by
    intro x v hm
    rw [hΩf, Env.bindings_withCurFrame] at hm
    rcases List.mem_append.mp hm with hm | hm
    · have hbc : (x, v.toBC) ∈ Ω'.bindings := by
        rw [← htoBC]
        unfold Env.toBC
        rw [hΩf, Env.curFrame_bindings_withCurFrame]
        exact List.mem_filterMap.mpr ⟨(.named x, v), hm, rfl⟩
      exact Lifetimes.inter_eq_empty_of fun z hz hzH => havoid _ hbc z hzH hz
    · have hmo : (.named x, v) ∈ Ω.outFrames.bindings := by
        rw [Env.outFrames_bindings]
        exact hm
      have hvf : Env.OuterFramesViewFrozen Γ (Env.consAnonList [] Ω) := hinv.core.outerView
      rw [hconsΩ] at hvf
      have hfrz := (hvf x v hmo).1
      have hold := hhid.2.2 x v (by rw [Ω.bindings_eq_curFrame_append]; exact List.mem_append_right _ hm)
      refine Lifetimes.inter_eq_empty_of fun z hz hzH => ?_
      rcases Finset.mem_union.mp hzH with h | h
      · exact Lifetimes.not_mem_of_inter_empty hold hz h
      · have hzF : z ∈ Α ∩ Γ.frozen := Finset.mem_inter.mpr ⟨h, hfrz hz⟩
        rw [hΑfrozen] at hzF
        exact Finset.notMem_empty z hzF
  have hhid' : Env.HiddenWf Γf Ω_f :=
    hhid.subtypeExists (Β := ∅) (C := ∅) (Ω₁ := Ω) hΑ hΑfrozen (Finset.empty_subset _)
      (by simp) hrec (List.forall₂_same.mpr fun _ _ => .refl)
      (fun _ _ _ _ _ h => Finset.notMem_empty _ h) A hA hAdisj hhide hnamed
  have hinv' : Env.SimInvariant D Δ Γf [] Ω_f :=
    hbindings.simInvariant_of_permissive_hiddenWf hD hwff.mono_allowDead
      (Env.AnonDroppable.of_toLftCtx_eq heq (hconsΩ ▸ hinv.core.anonDroppable))
      (hconsΩ ▸ hinv.closedCycles) hinv.borrowDepAcyclic hview hkept hhid'
  have hsubf : EnvSubtype D Δ Γf Ω Ω_f := hbindings.envSubtype hframes
  refine ⟨Ω_f, Reorg.single ?_, hinv', htoBC, .of_envSubtype hsubf,
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame Ω out)⟩
  exact DirectReorg.subtypeExists (Α := Α) (Β := ∅) (C := ∅) (Γ₁ := Γf) hΑ hΑfrozen
    (Finset.empty_subset _) (fun c hc _ => hcons c hc) (by simp) hrec
    hsubf hinv'.core.wellFormedAndLive.allLive rfl

end BorrowCheck.LLBCA

end
