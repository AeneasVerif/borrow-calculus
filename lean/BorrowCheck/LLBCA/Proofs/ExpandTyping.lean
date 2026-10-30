/-
  LLBCα typing judgements are preserved by conditional simplification
  (`Value.expandFn`) when every conditional on the guard selects the
  simplified branch (doc/Proofs/llbca.typ, Eval-Switch-Symbolic).
-/
module

public import BorrowCheck.LLBCA.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.ExpandSubtyping
public import BorrowCheck.BC.Proofs.ExtExpand
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.LLBCA.Proofs.Typing.PositionalWrite
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBounded
public import BorrowCheck.BC.Proofs.SubstDeclMono
public import BorrowCheck.LLBCA.Proofs.Typing.EndPadding

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A set disjoint from `C` elementwise. -/
private theorem inter_eq_empty_of_forall {A C : Finset Lifetime} (h : ∀ γ ∈ A, γ ∉ C) :
    A ∩ C = ∅ := by
  ext γ
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  exact h γ

private theorem not_mem_of_inter_eq_empty {A C : Finset Lifetime} (h : A ∩ C = ∅) {γ : Lifetime}
    (hA : γ ∈ A) : γ ∉ C := by
  intro hC
  have hm : γ ∈ A ∩ C := Finset.mem_inter.mpr ⟨hA, hC⟩
  rw [h] at hm
  exact Finset.notMem_empty γ hm

/-- The steps of a chain bind lifetimes of `exists(Γ) ∪ Y`, none of them consumed. -/
private theorem chain_step_disjoint {Γ : BC.ExtLftCtx} {Y : Multiset Lifetime}
    {X : Finset Lifetime} (hX : (Γ.exists ∪ Y.toFinset) ∩ Γ.consumed = ∅)
    (hb : LftMultiset.Bounds Y X) :
    (Γ.withExists (Γ.exists ∪ X)).exists ∩ (Γ.withExists (Γ.exists ∪ X)).consumed = ∅ := by
  refine inter_eq_empty_of_forall (fun γ hγ => not_mem_of_inter_eq_empty hX ?_)
  rcases Finset.mem_union.mp hγ with h | h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hb γ h)))

/-- A context binding nothing has no bindable consumed lifetime. -/
theorem exists_inter_consumed_of_empty {Γ : BC.ExtLftCtx} (hX : Γ.exists = ∅) :
    Γ.exists ∩ Γ.consumed = ∅ := by
  rw [hX, Finset.empty_inter]

/-- The lifetimes a chain may bind in a context binding nothing are those of its budget. -/
theorem chain_disjoint_of_empty {Γ : BC.ExtLftCtx} {Y : Multiset Lifetime}
    (hX : Γ.exists = ∅) (hY : Y.toFinset ∩ Γ.consumed = ∅) :
    (Γ.exists ∪ Y.toFinset) ∩ Γ.consumed = ∅ := by
  rw [hX, Finset.empty_union]
  exact hY

/-- Killing a lifetime in a context binding nothing binds nothing. -/
theorem kill_exists_empty {Γ : BC.ExtLftCtx} (hX : Γ.exists = ∅) (α : Option Lifetime) :
    (Γ.kill α).exists = ∅ := by
  change Γ.exists ∩ _ = ∅
  rw [hX, Finset.empty_inter]

/-- A sealed context binds nothing. -/
theorem seal_exists_inter_consumed (Γ : BC.ExtLftCtx) :
    Γ.seal.exists ∩ Γ.seal.consumed = ∅ := by
  simp [BC.ExtLftCtx.seal]

/-- `ext(Γ₀)` binds and consumes nothing. -/
theorem ext_exists_inter_consumed (Γ₀ : BC.LftCtx) :
    (BC.ExtLftCtx.ext Γ₀).exists ∩ (BC.ExtLftCtx.ext Γ₀).consumed = ∅ := by
  simp [BC.ExtLftCtx.ext]

/-- Adding constraints to a context binding nothing binds nothing. -/
theorem extendC_exists_empty {Γ : BC.ExtLftCtx} (hX : Γ.exists = ∅)
    (C : List BC.LftOptConstraint) : (Γ.extendC C).exists = ∅ := by
  simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hX]

/-- A chain is preserved by conditional simplification of its types (closed world), when the
    lifetimes it may bind are not consumed. -/
theorem Chain.expandRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Y : Multiset Lifetime} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {a b : BC.Value} (s : SymbolId) (c : Bool) (h : Chain D Δ Γ Y Α m a b)
    (hw : a.WellFormedL D Δ.toBC) (hc : a.Closed)
    (hX : (Γ.exists ∪ Y.toFinset) ∩ Γ.consumed = ∅) :
    Chain D Δ Γ Y Α m (a.expandFn s c) (b.expandFn s c) :=
  h.mapInv (fun a => a.WellFormedL D Δ.toBC ∧ a.Closed) (BC.Value.expandFn s c)
    ⟨hw, hc⟩ (fun _ => le_rfl)
    (fun _ hb _ _ ⟨hwa, hca⟩ hab =>
      ⟨⟨(hab.wellFormedL_iff hD hca).mp hwa, (hab.closed_iff hD).mp hca⟩,
        hab.expandRec hD s c hwa hca (chain_step_disjoint hX hb)⟩)

/-- A pinned relation is preserved by conditional simplification of its types (closed
    world), in a context consuming nothing (a pinned step may bind any lifetime). -/
theorem Pin.expandRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {a b : BC.Value} (s : SymbolId) (c : Bool) (h : Pin D Δ Γ Α m a b)
    (hw : a.WellFormedL D Δ.toBC) (hc : a.Closed) (hX : Γ.consumed = ∅) :
    Pin D Δ Γ Α m (a.expandFn s c) (b.expandFn s c) :=
  h.mapInv (fun a => a.WellFormedL D Δ.toBC ∧ a.Closed) (BC.Value.expandFn s c)
    ⟨hw, hc⟩
    (fun _ _ hA => ⟨hA.1, hA.2.1, fun f hf hm => hA.2.2.1 f hf (by
      simp only [Finset.mem_union] at hm ⊢
      rcases hm with (hm | hm) | hm
      · exact Or.inl (Or.inl hm)
      · exact Or.inl (Or.inr (BC.Value.allLifetimes_expand s c _ f hm))
      · exact Or.inr (BC.Value.allLifetimes_expand s c _ f hm)), hA.2.2.2⟩)
    (fun _ _ _ m₁ _ _ _ _ ⟨hwa, hca⟩ hm₁ hab =>
      ⟨⟨(hab.wellFormedL_iff hD hca).mp hwa, (hab.closed_iff hD).mp hca⟩, m₁, hm₁,
        hab.expandRec hD s c hwa hca (inter_eq_empty_of_forall (fun γ _ hγ => by
          change γ ∈ Γ.consumed at hγ
          rw [hX] at hγ
          exact Finset.notMem_empty γ hγ))⟩)

/-- `chainForgetAt` is preserved by conditional simplification of its type (closed world), in
    a context whose bindable lifetimes are not consumed: the chain by `Chain.expandRec`, the
    final BC forgettability by `BC.ExtForgettable.expandRec`; the chain end `τ'` is simplified
    too, and stays compatible with the original end. -/
theorem chainForgetAt.expandRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {τ τ' : BC.Value} (s : SymbolId) (c : Bool)
    (h : chainForgetAt D Δ Γ μ Α Y inside τ τ') (hw : τ.WellFormedL D Δ.toBC)
    (hc : τ.Closed) (hX : Γ.exists ∩ Γ.consumed = ∅) :
    chainForgetAt D Δ Γ μ Α Y inside (τ.expandFn s c) (τ'.expandFn s c) ∧
      BC.Compat D (τ'.expandFn s c) τ' := by
  obtain ⟨Y₁, X, hY, hcs, hch, hf⟩ := h
  have hP := hch.induction (fun a => a.WellFormedL D Δ.toBC ∧ a.Closed) ⟨hw, hc⟩
    (fun _ _ _ _ hab ⟨hwa, hca⟩ => ⟨(hab.wellFormedL_iff hD hca).mp hwa, (hab.closed_iff hD).mp hca⟩)
  have hY₁ : (Γ.exists ∪ Y₁.toFinset) ∩ Γ.consumed = ∅ := by
    refine inter_eq_empty_of_forall (fun γ hγ => ?_)
    rcases Finset.mem_union.mp hγ with h | h
    · exact not_mem_of_inter_eq_empty hX h
    · exact not_mem_of_inter_eq_empty hcs
        (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp h))))
  have hXf : (Γ.withExists (Γ.exists ∪ X)).exists ∩ (Γ.withExists (Γ.exists ∪ X)).consumed = ∅ := by
    refine inter_eq_empty_of_forall (fun γ hγ => ?_)
    rcases Finset.mem_union.mp hγ with h | h
    · exact not_mem_of_inter_eq_empty hX h
    · exact not_mem_of_inter_eq_empty hcs
        (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr h)))
  exact ⟨⟨Y₁, X, hY, hcs, hch.expandRec hD s c hw hc hY₁,
      hf.expandRec hD s c hP.1 hP.2 hXf⟩,
    BC.Value.compat_expandRec s c τ' hP.1 hP.2.toLCv⟩

/-- `chain_forget` is preserved by conditional simplification (`chainForgetAt.expandRec`). -/
theorem chainForget.expandRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {τ : BC.Value} (s : SymbolId) (c : Bool)
    (h : chainForget D Δ Γ μ Α Y inside τ) (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed)
    (hX : Γ.exists ∩ Γ.consumed = ∅) :
    chainForget D Δ Γ μ Α Y inside (τ.expandFn s c) := by
  obtain ⟨τ', h'⟩ := h.to_at
  exact chainForget.of_at (h'.expandRec hD s c hw hc hX).1

theorem Value.GuardsAgree.child {s : SymbolId} {c : Bool} {v w : Value} {e : PathElem}
    (h : v.GuardsAgree s c) (hc : v.childAt e = some w) : w.GuardsAgree s c :=
  fun hr => h (Read.cons_iff.mpr ⟨w, hc, hr⟩)

theorem latestFuture_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f : BC.Value}
    {τs : List BC.Value} (hf : τ_f.WellFormedL D Δ) (hs : ∀ τ ∈ τs, τ.WellFormedL D Δ) :
    (latestFuture τ_f τs).WellFormedL D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hs _ hm

theorem latestFuture_compat {D : BC.DeclCtx} {τ τ_f : BC.Value} {τs : List BC.Value}
    (hf : BC.Compat D τ τ_f) (hs : ∀ τ' ∈ τs, BC.Compat D τ_f τ') :
    BC.Compat D τ (latestFuture τ_f τs) := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hf.trans (hs _ hm)

private theorem wf_lcv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Value}
    (h : τ.WellFormed D Δ) : τ.LCv [] :=
  BC.Value.ClosedIn.toLCv (BC.Value.WellFormed.closed _ h)

private theorem latestFuture_wellFormed' {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f : BC.Value}
    {τs : List BC.Value} (hf : τ_f.WellFormed D Δ) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (latestFuture τ_f τs).WellFormed D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hs _ hm

private theorem lc_ofOpt (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (BC.LftVar.ofOpt a) := by
  cases a with
  | none => trivial
  | some _ => trivial

private theorem lc_bind (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (do let x ← a; pure (BC.LftVar.free x)) := by
  cases a with
  | none => trivial
  | some _ => trivial

/-- Local closure of a lifetime of an LLBCα value, whichever way it is
    converted to a BC lifetime. -/
local macro "lc_opt" : tactic =>
  `(tactic| first | exact lc_bind _ _ | exact lc_ofOpt _ _ | trivial)

mutual
/-- Simplification keeps the hidden lifetimes of a value. -/
theorem Value.hiddenAdt_expandFn (s : SymbolId) (b : Bool) :
    ∀ v : Value, (v.expandFn s b).hiddenAdt = v.hiddenAdt
  | .lit .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.expandFn, Value.hiddenAdt]
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v _ | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .ghost v _
  | .bot (some v) _ => by
      simp only [Value.expandFn, Value.hiddenAdt]
      exact Value.hiddenAdt_expandFn s b v
  | .tuple vs => by
      simp only [Value.expandFn, Value.hiddenAdt]
      exact Values.hiddenAdt_expandFn s b vs ∅
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.expandFn, Value.hiddenAdt]
      rw [Values.hiddenAdt_expandFn s b vs ∅]
  | .ifThenElse s' _ v _ _ => by
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, if_true, Value.hiddenAdt]
        exact Value.hiddenAdt_expandFn s' b v
      · simp only [Value.expandFn, hs, if_false, Value.hiddenAdt]
        exact Value.hiddenAdt_expandFn s b v

/-- `Value.hiddenAdt_expandFn`, folded over a list of values. -/
theorem Values.hiddenAdt_expandFn (s : SymbolId) (b : Bool) :
    ∀ (vs : List Value) (acc : Finset Lifetime),
      (vs.map (Value.expandFn s b)).foldl (fun acc v => acc ∪ v.hiddenAdt) acc =
        vs.foldl (fun acc v => acc ∪ v.hiddenAdt) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [List.map_cons, List.foldl_cons]
      rw [Value.hiddenAdt_expandFn s b v]
      exact Values.hiddenAdt_expandFn s b vs _
end

mutual
/-- Simplification keeps the retained lists. -/
theorem Value.retained_expandFn (s : SymbolId) (b : Bool) :
    ∀ v : Value, (v.expandFn s b).retained = v.retained
  | .lit .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.expandFn, Value.retained]
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v _ | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ => by
      simp only [Value.expandFn, Value.retained]
      rw [Value.retained_expandFn s b v]
  | .ghost v _ => by
      simp only [Value.expandFn, Value.retained]
      rw [Value.retained_expandFn s b v]
  | .tuple vs => by
      simp only [Value.expandFn, Value.retained]
      exact Values.retained_expandFn s b vs 0
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.expandFn, Value.retained]
      exact Values.retained_expandFn s b vs 0
  | .ifThenElse s' _ v _ _ => by
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, if_true, Value.retained]
        exact Value.retained_expandFn s' b v
      · simp only [Value.expandFn, hs, if_false, Value.retained]
        exact Value.retained_expandFn s b v

/-- `Value.retained_expandFn`, folded over a list of values. -/
theorem Values.retained_expandFn (s : SymbolId) (b : Bool) :
    ∀ (vs : List Value) (acc : Multiset Lifetime),
      (vs.map (Value.expandFn s b)).foldl (fun acc v => acc + v.retained) acc =
        vs.foldl (fun acc v => acc + v.retained) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [List.map_cons, List.foldl_cons]
      rw [Value.retained_expandFn s b v]
      exact Values.retained_expandFn s b vs _
end

/-- Simplification keeps the hidden lifetimes (ADT hidden lists and retained lists). -/
theorem Value.hiddenOf_expandFn (s : SymbolId) (b : Bool) (v : Value) :
    (v.expandFn s b).hiddenOf = v.hiddenOf := by
  simp only [Value.hiddenOf, Value.hiddenAdt_expandFn, Value.retained_expandFn]

/-- **Simplification preserves LLBCα forgettability.** -/
theorem ForgettableU.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {inside : Bool} {v : Value}
    (hf : ForgettableU D Δ Γ μ Α Y U inside v) (hw : v.WeakWellFormed D Δ)
    {Γv : BC.LftCtx} (hv : v.AllValidLifetimes Γv) (hg : v.GuardsAgree s c)
    (hX : Γ.exists = ∅) :
    ForgettableU D Δ Γ μ Α Y U inside (v.expandFn s c) := by
  have key : ∀ n : Nat, ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool} {v : Value},
      sizeOf v < n → ForgettableU D Δ Γ μ Α Y U inside v → v.WeakWellFormed D Δ →
      v.AllValidLifetimes Γv → v.GuardsAgree s c → Γ.exists = ∅ →
      ForgettableU D Δ Γ μ Α Y U inside (v.expandFn s c) := by
    intro m
    induction m with
    | zero => intro Γ μ Α Y U inside v hsz; omega
    | succ m ih =>
      intro Γ μ Α Y U inside v hsz hf hw hv hg hX
      cases hf with
      | fnPtr he =>
          subst he
          simp only [Value.expandFn]
          exact .fnPtr rfl
      | var he hforget =>
          subst he
          simp only [Value.expandFn]
          exact .var rfl hforget
      | lit he =>
          subst he
          simp only [Value.expandFn]
          exact .lit rfl
      | deadMutBorrow he hnf =>
          subst he
          simp only [Value.expandFn]
          exact .deadMutBorrow rfl hnf
      | mutLoan he hbc =>
          subst he
          rename_i vis ℓ β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan (some β) (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.1.toL (fun τ hτ => ((hw.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutLoan (some β) (latestFuture f ts)).Closed :=
            ⟨by lc_opt, latestFuture_closed hw.1.closed (fun τ hτ => ((hw.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
            (exists_inter_consumed_of_empty hX)
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .mutLoan rfl hbc'
      | cyclicMutLoan he hbc =>
          subst he
          rename_i vis ℓ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan β (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.1.toL (fun τ hτ => ((hw.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutLoan β (latestFuture f ts)).Closed :=
            ⟨by lc_opt, latestFuture_closed hw.1.closed (fun τ hτ => ((hw.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
            (exists_inter_consumed_of_empty hX)
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .cyclicMutLoan rfl hbc'
      | cyclicMutBorrow he hY hcs hchain hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn]
          exact .cyclicMutBorrow rfl hY hcs
            (hchain.expandRec hD s c hw.2.2.2.2.1.toL hw.2.2.2.2.1.closed
              (chain_disjoint_of_empty hX hcs))
            (by
              rw [Value.hiddenOf_expandFn]
              exact ih (by simp at hsz; omega) hin hw.2.2.1 hv.2.2.2.2.2.2
                (hg.child (e := .cycle) rfl) hX)
      | virtualMutLoan he hbc hin =>
          subst he
          rename_i w β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan (some β) (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.2.1.toL (fun τ hτ => ((hw.2.2.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutLoan (some β) (latestFuture f ts)).Closed :=
            ⟨by lc_opt, latestFuture_closed hw.2.2.1.closed (fun τ hτ => ((hw.2.2.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
            (exists_inter_consumed_of_empty hX)
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .virtualMutLoan rfl hbc'
            (ih (by simp at hsz; omega) hin hw.1 hv.2.2.1 (hg.child (e := .loan) rfl) hX)
      | fakeMutLoan he hdead hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          simp only [Value.AllValidLifetimes] at hv
          exact .fakeMutLoan rfl hdead
            (ih (by simp at hsz; omega) hin hw hv.2 (hg.child (e := .loan) rfl) hX)
      | shrLoan he hvis hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          simp only [Value.AllValidLifetimes] at hv
          exact .shrLoan rfl hvis
            (ih (by simp at hsz; omega) hin hw hv.2 (hg.child (e := .loan) rfl) hX)
      | shrBorrow he =>
          subst he
          simp only [Value.expandFn]
          exact .shrBorrow rfl
      | deadShrBorrow he =>
          subst he
          rename_i β τ ow
          simp only [Value.expandFn]
          exact .deadShrBorrow rfl
      | resBorrow he hbcT hbcF =>
          subst he
          rename_i res ℓ α₀ α β₀ β p f₀ f ts
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          cases res with
          | false =>
            have hwf : (BC.Value.mutBorrow β f (latestFuture p ts)).WellFormedL D Δ.toBC :=
              BC.Value.WellFormedL.mutBorrow_iff.mpr
                ⟨latestFuture_compat hw.1.symm (fun τ hτ => (hw.2.2.2.2.2 τ hτ).2),
                  hw.2.2.1.toL, latestFuture_wellFormed hw.2.1.toL (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).toL)⟩
            have hlc : (BC.Value.mutBorrow β f (latestFuture p ts)).Closed :=
              ⟨by lc_opt, hw.2.2.1.closed, latestFuture_closed hw.2.1.closed (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).closed)⟩
            have hbc' := (hbcF rfl).expandRec hD s c hwf (by lcv_close)
              (exists_inter_consumed_of_empty hX)
            simp only [BC.Value.expandFn] at hbc'
            rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
            simp only [Value.expandFn]
            exact .resBorrow rfl (fun h => by cases h) (fun _ => hbc')
          | true =>
            have hwf : (BC.Value.resBorrow (some α) (latestFuture p ts) β f).WellFormedL D Δ.toBC :=
              BC.Value.WellFormedL.resBorrow_iff.mpr
                ⟨(latestFuture_compat hw.1.symm (fun τ hτ => (hw.2.2.2.2.2 τ hτ).2)).symm,
                  latestFuture_wellFormed hw.2.1.toL (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).toL),
                  hw.2.2.1.toL⟩
            have hlc : (BC.Value.resBorrow (some α) (latestFuture p ts) β f).Closed :=
              ⟨by lc_opt, latestFuture_closed hw.2.1.closed (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).closed),
                by lc_opt, hw.2.2.1.closed⟩
            have hbc' := (hbcT rfl).expandRec hD s c hwf (by lcv_close)
              (exists_inter_consumed_of_empty hX)
            simp only [BC.Value.expandFn] at hbc'
            rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
            simp only [Value.expandFn]
            exact .resBorrow rfl (fun _ => hbc') (fun h => by cases h)
      | activatedResBorrow he hbc hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          have hbc' := hbc.expandRec hD s c hw.1.toL (by lcv_close)
            (exists_inter_consumed_of_empty hX)
          simp only [BC.Value.expandFn] at hbc'
          simp only [Value.expandFn]
          exact .activatedResBorrow rfl hbc'
            (ih (by simp at hsz; omega) hin hw.2.1 hv.2.2.1 (hg.child (e := .loan) rfl) hX)
      | cyclicResBorrow he hbc =>
          subst he
          rename_i Α_c ℓ β₀ β f₀ f p ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutBorrow β f (latestFuture p ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutBorrow_iff.mpr
              ⟨latestFuture_compat hw.1 (fun τ hτ => (hw.2.2.2.2.2 τ hτ).2),
                hw.2.1.toL, latestFuture_wellFormed hw.2.2.2.2.1.toL
                  (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).toL)⟩
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutBorrow β f (latestFuture p ts)).Closed :=
            ⟨by lc_opt, hw.2.1.closed, latestFuture_closed hw.2.2.2.2.1.closed (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
            (exists_inter_consumed_of_empty hX)
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .cyclicResBorrow rfl hbc'
      | resLoan he hY hcs hsub hnf hin hbc =>
          subst he
          rename_i w res vis ℓ α₀ β₀ α β p f ts _
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hsub' := hsub.expandRec hD s c hw.1.toBC (by lcv_close)
            (chain_disjoint_of_empty (kill_exists_empty hX _) hcs)
          rw [← Value.toBC_expand s c w hgw] at hsub'
          have hwf : (BC.Value.mutLoan β (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.2.2.2.1.toL (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).toL))
          have hlc : (BC.Value.mutLoan β (latestFuture f ts)).Closed :=
            ⟨by lc_opt, latestFuture_closed hw.2.2.2.2.1.closed (fun τ hτ => ((hw.2.2.2.2.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
            (exists_inter_consumed_of_empty hX)
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .resLoan rfl hY hcs hsub'
            (by rw [Value.toBC_expand s c w hgw]; exact hnf.expandFn s c)
            (ih (by simp at hsz; omega) hin hw.1 hv.2.2.2.2.1 hgw hX) hbc'
      | activatedResLoan he hnf hloan hin =>
          subst he
          rename_i v_l α β τ_p τ_c τ_f ηs
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          have hr := BC.Value.WellFormed.resLoan_iff.mp hw.1
          have hloan' := hloan.expandRec hD s c
            (BC.Value.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2.1.toL) (by lcv_close)
            (exists_inter_consumed_of_empty hX)
          simp only [BC.Value.expandFn] at hloan'
          simp only [Value.expandFn]
          exact .activatedResLoan rfl hnf hloan'
            (ih (by simp at hsz; omega) hin hw.2.1 hv.2.2.1 (hg.child (e := .loan) rfl) hX)
      | ghost he hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn]
          exact .ghost rfl
            (ih (by simp at hsz; omega) hin hw hv (hg.child (e := .loan) rfl) hX)
      | cyclicResLoan he hbc =>
          subst he
          rename_i w vis ℓ β₀ β f ts
          simp only [Value.WeakWellFormed] at hw
          have hwf : (BC.Value.mutLoan (some β) (latestFuture f ts)).WellFormedL D Δ.toBC :=
            BC.Value.WellFormedL.mutLoan_iff.mpr
              (latestFuture_wellFormed hw.2.1.toL (fun τ hτ => ((hw.2.2 τ hτ).1).toL))
          simp only [Value.AllValidLifetimes] at hv
          have hlc : (BC.Value.mutLoan (some β) (latestFuture f ts)).Closed :=
            ⟨by lc_opt, latestFuture_closed hw.2.1.closed (fun τ hτ => ((hw.2.2 τ hτ).1).closed)⟩
          have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
            (exists_inter_consumed_of_empty hX)
          simp only [BC.Value.expandFn] at hbc'
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hbc'
          simp only [Value.expandFn]
          exact .cyclicResLoan rfl hbc'
      | box he hin =>
          subst he
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          simp only [Value.AllValidLifetimes] at hv
          exact .box rfl (ih (by simp at hsz; omega) hin hw hv (hg.child (e := .deref) rfl) hX)
      | bot he =>
          subst he
          rename_i ow τ
          cases ow with
          | none =>
              simp only [Value.expandFn]
              exact .bot rfl
          | some w =>
              simp only [Value.expandFn]
              exact .bot rfl
      | tuple he hlenY hsumY hfund hlenU hsumU hUs hin =>
          subst he
          rename_i vs Ys Us
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          refine .tuple rfl (by simpa only [List.length_map] using hlenY) hsumY ?_
            (by simpa only [List.length_map] using hlenU) hsumU hUs ?_
          · intro i hi hi'
            simp only [List.length_map] at hi
            simpa only [List.getElem_map, Value.hiddenOf_expandFn] using hfund i hi hi'
          intro i hi hi' hi''
          simp only [List.length_map] at hi
          have hwi : vs[i].WeakWellFormed D Δ := hw.mem (List.getElem_mem hi)
          simp only [Value.AllValidLifetimes] at hv
          have hvi : vs[i].AllValidLifetimes Γv := hv.get i hi
          have hlt : sizeOf vs[i] < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simpa only [List.getElem_map] using
            ih (by simp only [Value.tuple.sizeOf_spec] at hsz; omega) (hin i hi hi' hi'') hwi hvi
              (hg.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi])) hX
      | mutBorrow he hY hcs hsub hnf hin =>
          subst he
          rename_i w ℓ β₀ β p₀ p _
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .deref) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hsub' := hsub.expandRec hD s c hw.2.1.toBC (by lcv_close)
            (chain_disjoint_of_empty (kill_exists_empty hX _) hcs)
          rw [← Value.toBC_expand s c w hgw] at hsub'
          simp only [Value.expandFn]
          exact .mutBorrow rfl hY hcs hsub'
            (by rw [Value.toBC_expand s c w hgw]; exact hnf.expandFn s c)
            (ih (by simp at hsz; omega) hin hw.2.1 hv.2.2.2.2 hgw hX)
      | adt he hd hshape hlenτ hn hlenvs hfold hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs
          hin =>
          subst he
          rename_i T T_d n cons αs ts vs ηs γs Γ' Ys Us
          simp only [Value.WeakWellFormed] at hw
          simp only [Value.expandFn]
          refine .adt rfl hd hshape ?_ hn (by simpa only [List.length_map] using hlenvs) ?_ hnil hγ
            hγcs hΓ'
            (by simpa only [List.length_map] using hlenY)
            (by simpa only [List.length_map] using hlenU) ?_ ?_ hUs ?_
          · cases cons with
            | true => simpa only [↓reduceIte] using hlenτ
            | false => simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using hlenτ
          · intro hcons
            subst hcons
            obtain ⟨αs', hαs, hlen, hbc⟩ := hfold rfl
            subst hαs
            have hwf : (BC.Value.adt T αs' ts).WellFormedL D Δ.toBC :=
              BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simpa using hlen, hlenτ⟩, (fun _x _hx => (hw.2.2 _x _hx).toL)⟩
            simp only [Value.AllValidLifetimes] at hv
            have hlc : (BC.Value.adt T αs' ts).Closed := by
              simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff]
              refine ⟨fun α hα => ?_, fun τ hτ => (hw.2.2 τ hτ).closed⟩
              simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_pure] at hα
              obtain ⟨a, -, rfl⟩ := hα
              exact lc_ofOpt a []
            rw [coeLft_eq_map] at hwf hlc
            have hbc' := hbc.expandRec hD s c hwf (by lcv_close)
              (exists_inter_consumed_of_empty hX)
            simp only [BC.Value.expandFn] at hbc'
            exact ⟨αs', rfl, hlen, by simpa only [Bool.false_eq_true, ↓reduceIte] using hbc'⟩
          · intro hcons
            refine ⟨(hconsY hcons).1, (hconsY hcons).2.1, fun k hk hk' => ?_⟩
            simp only [List.length_map] at hk
            simpa only [List.getElem_map, Value.hiddenOf_expandFn] using
              (hconsY hcons).2.2 k hk hk'
          · intro hcons k hk hk'
            simp only [List.length_map] at hk
            simpa only [List.getElem_map, Value.hiddenOf_expandFn] using hnconsY hcons k hk hk'
          · intro k hk hk' hk''
            simp only [List.length_map] at hk
            have hwk : vs[k].WeakWellFormed D Δ := hw.2.1.mem (List.getElem_mem hk)
            have hvk : vs[k].AllValidLifetimes Γv := by
              cases αs with
              | none =>
                  simp only [Value.AllValidLifetimes] at hv
                  exact hv.1.get k hk
              | some αs₀ =>
                  simp only [Value.AllValidLifetimes] at hv
                  exact hv.2.2.1.get k hk
            have hlt : sizeOf vs[k] < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hk)
            simpa only [List.getElem_map] using
              ih (by simp only [Value.adt.sizeOf_spec] at hsz; omega) (hin k hk hk' hk'') hwk hvk
                (hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk]))
                (by rw [hΓ']; exact extendC_exists_empty hX _)
      | ifThenElse he hin hbc =>
          subst he
          rename_i w s' b τ_i_0 τ
          simp only [Value.WeakWellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .ifThenElse) rfl
          simp only [Value.AllValidLifetimes] at hv
          by_cases hs : s = s'
          · subst s'
            simpa only [Value.expandFn, ↓reduceIte] using
              ih (by simp at hsz; omega) hin hw.1 hv.1 hgw hX
          · simp only [Value.expandFn, hs, ↓reduceIte]
            exact .ifThenElse rfl (ih (by simp at hsz; omega) hin hw.1 hv.1 hgw hX)
              (hbc.expandRec hD s c hw.2.1.toL (by lcv_close) (exists_inter_consumed_of_empty hX))
  exact key _ (Nat.lt_succ_self _) hf hw hv hg hX

/-- `ForgettableU.expandFn` at `U = Y`. -/
theorem Forgettable.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {v : Value}
    (hf : Forgettable D Δ Γ μ Α Y inside v) (hw : v.WeakWellFormed D Δ)
    {Γv : BC.LftCtx} (hv : v.AllValidLifetimes Γv) (hg : v.GuardsAgree s c)
    (hX : Γ.exists = ∅) :
    Forgettable D Δ Γ μ Α Y inside (v.expandFn s c) :=
  ForgettableU.expandFn hD s c hf hw hv hg hX

theorem subtypeSequence.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : BC.ExtLftCtx} {Α : BC.LftSet} :
    ∀ {τ : BC.Value} {τs : List BC.Value}, τ.WellFormedL D Δ.toBC →
      (∀ τ' ∈ τs, τ'.WellFormedL D Δ.toBC) → τ.Closed → (∀ τ' ∈ τs, τ'.Closed) →
      subtypeSequence D Δ Γ Α τ τs →
      subtypeSequence D Δ Γ Α (τ.expandFn s c) (τs.map (BC.Value.expandFn s c))
  | _, [], _, _, _, _, _ => trivial
  | τ, τ' :: τs, hw, hws, hc, hcs, h => by
      simp only [subtypeSequence, List.map_cons] at h ⊢
      exact ⟨h.1.expandRec hD s c hw hc (seal_exists_inter_consumed Γ),
        subtypeSequence.expandFn hD s c (hws τ' (List.mem_cons_self ..))
          (fun τ'' h'' => hws τ'' (List.mem_cons_of_mem _ h''))
          (hcs τ' (List.mem_cons_self ..))
          (fun τ'' h'' => hcs τ'' (List.mem_cons_of_mem _ h'')) h.2⟩

theorem CompatType.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx}
    (s : SymbolId) (c : Bool) {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) (hτ : τ.WellFormedL D Δ.toBC) (hlc : τ.LCv [])
    (hg : v.GuardsAgree s c)
    (h : CompatType D v τ) (hD : D.WellFormed := by assumption) :
    CompatType D (v.expandFn s c) (τ.expandFn s c) := by
  unfold CompatType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact (BC.Value.compat_expandRec s c _ hw.toBC (BC.Value.ClosedIn.toLCv hw.toBC_closed)).trans
    (h.trans (BC.Value.compat_expandRec s c τ hτ hlc).symm)

theorem CompatType.expand_left {D : BC.DeclCtx} {Δ : TyVarCtx}
    (s : SymbolId) (c : Bool) {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) (hg : v.GuardsAgree s c)
    (h : CompatType D v τ) (hD : D.WellFormed := by assumption) :
    CompatType D (v.expandFn s c) τ := by
  unfold CompatType at h ⊢
  rw [Value.toBC_expand s c v hg]
  exact (BC.Value.compat_expandRec s c _ hw.toBC (BC.Value.ClosedIn.toLCv hw.toBC_closed)).trans h

/-- Simplification does not introduce lifetimes. -/
theorem _root_.BorrowCheck.BC.Value.lifetimes_expandFn_subset (s : SymbolId) (c : Bool)
    (τ : BC.Value) : (τ.expandFn s c).lifetimes ⊆ τ.lifetimes := by
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot => simp only [BC.Value.expandFn, subset_refl]
  | tuple τs ih =>
      intro γ hγ
      simp only [BC.Value.expandFn, BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff,
        Finset.notMem_empty, false_or, List.mem_map] at hγ ⊢
      obtain ⟨_, ⟨τ, hτ, rfl⟩, hγτ⟩ := hγ
      exact ⟨τ, hτ, ih τ hτ hγτ⟩
  | mutBorrow α p q ihp ihq =>
      simp only [BC.Value.expandFn, BC.Value.lifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union subset_rfl ihp) ihq
  | shrBorrow α τ ih =>
      simp only [BC.Value.expandFn, BC.Value.lifetimes]
      exact Finset.union_subset_union subset_rfl ih
  | mutLoan α τ ih =>
      simp only [BC.Value.expandFn, BC.Value.lifetimes]
      exact Finset.union_subset_union subset_rfl ih
  | shrLoan α τ ih =>
      simp only [BC.Value.expandFn, BC.Value.lifetimes]
      exact Finset.union_subset_union subset_rfl ih
  | resLoan α p q β f ihp ihq ihf =>
      simp only [BC.Value.expandFn, BC.Value.lifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union subset_rfl ihp) ihq) subset_rfl) ihf
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.expandFn, BC.Value.lifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union
        (Finset.union_subset_union subset_rfl ihp) subset_rfl) ihf
  | box τ ih =>
      simpa only [BC.Value.expandFn, BC.Value.lifetimes] using ih
  | adt T αs τs ih =>
      intro γ hγ
      simp only [BC.Value.expandFn, BC.Value.lifetimes, Finset.mem_union,
        BC.Values.mem_foldl_lifetimes_iff, Finset.notMem_empty, false_or, List.mem_map] at hγ ⊢
      rcases hγ with hγ | ⟨_, ⟨τ, hτ, rfl⟩, hγτ⟩
      · exact Or.inl hγ
      · exact Or.inr ⟨τ, hτ, ih τ hτ hγτ⟩
  | cons T n τs υs _ ihυ =>
      intro γ hγ
      simp only [BC.Value.expandFn, BC.Value.lifetimes, BC.Values.mem_foldl_lifetimes_iff,
        Finset.notMem_empty, false_or, List.mem_map] at hγ ⊢
      obtain ⟨_, ⟨υ, hυ, rfl⟩, hγυ⟩ := hγ
      exact ⟨υ, hυ, ihυ υ hυ hγυ⟩
  | fnPtr n C τs τ ihs ih =>
      intro γ hγ
      simp only [BC.Value.expandFn, BC.Value.lifetimes, Finset.mem_union,
        BC.Values.mem_foldl_lifetimes_iff, Finset.notMem_empty, false_or, List.mem_map] at hγ ⊢
      rcases hγ with (hγ | ⟨_, ⟨τ', hτ', rfl⟩, hγτ⟩) | hγ
      · exact Or.inl (Or.inl hγ)
      · exact Or.inl (Or.inr ⟨τ', hτ', ihs τ' hτ' hγτ⟩)
      · exact Or.inr (ih hγ)
  | ifThenElse s' τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.expandFn]
      by_cases hs : s = s'
      · subst hs
        cases c with
        | true =>
            simp only [if_true, BC.Value.lifetimes]
            exact ih₀.trans Finset.subset_union_left
        | false =>
            simp only [if_true, Bool.false_eq_true, if_false, BC.Value.lifetimes]
            exact ih₁.trans Finset.subset_union_right
      · simp only [hs, if_false, BC.Value.lifetimes]
        exact Finset.union_subset_union ih₀ ih₁

private theorem noForbidden_expandFn (s : SymbolId) (c : Bool) {Γ : BC.ExtLftCtx}
    {τ : BC.Value} (h : Γ.NoForbidden τ) : Γ.NoForbidden (τ.expandFn s c) := by
  unfold BC.ExtLftCtx.NoForbidden at h ⊢
  exact Finset.subset_empty.mp (h ▸ Finset.inter_subset_inter
    (BC.Value.lifetimes_expandFn_subset s c τ) subset_rfl)

private theorem disj_expandFn (s : SymbolId) (c : Bool) {X : Finset Lifetime}
    {τ : BC.Value} (h : X ∩ τ.lifetimes = ∅) : X ∩ (τ.expandFn s c).lifetimes = ∅ :=
  BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset h (BC.Value.lifetimes_expandFn_subset s c τ)

/-- Simplification keeps the list held by the root, except at a resolved conditional (which
    holds none). -/
private theorem Value.own_expandFn (s : SymbolId) (c : Bool) :
    ∀ v : Value, (v.expandFn s c).own = v.own ∨ v.own = []
  | .ifThenElse _ _ _ _ _ => Or.inr rfl
  | .adt _ _ true _ _ _ _ => Or.inl (by simp only [Value.expandFn, Value.own, if_true])
  | .adt _ _ false _ _ _ _ => Or.inl (by simp only [Value.expandFn, Value.own])
  | .cyclicMutBorrow .. =>
      Or.inl (by simp only [Value.expandFn, Value.own, Value.hiddenOf_expandFn])
  | .bot none _ | .bot (some _) _ | .var .. | .tuple .. | .mutBorrow .. | .cyclicMutLoan ..
  | .virtualMutLoan .. | .fakeMutLoan .. | .shrLoan ..
  | .activatedResBorrow .. | .cyclicResBorrow .. | .resLoan .. | .activatedResLoan ..
  | .ghost .. | .cyclicResLoan .. | .box .. | .lit .. | .mutLoan .. | .shrBorrow ..
  | .deadMutBorrow .. | .deadShrBorrow .. | .resBorrow .. | .fnPtr .. =>
      Or.inl (by simp only [Value.expandFn, Value.own])

private theorem Value.exactBudget_expandFn (s : SymbolId) (c : Bool) (v : Value) :
    (v.expandFn s c).hiddenOf - ((v.expandFn s c).own : Multiset Lifetime) ≤
      v.hiddenOf - (v.own : Multiset Lifetime) := by
  rw [Value.hiddenOf_expandFn]
  rcases Value.own_expandFn s c v with h | h
  · rw [h]
  · rw [h, Multiset.coe_nil, tsub_zero]
    exact Multiset.sub_le_self _ _

/-- The immediate children of a value inherit its weak well-formedness, lifetime validity
    and guard agreement. -/
private theorem Value.expand_child {D : BC.DeclCtx} {Δ : TyVarCtx} {Γv : BC.LftCtx}
    {s : SymbolId} {c : Bool} {v w : Value} {e : PathElem} (hc : v.childAt e = some w)
    (hw : v.WeakWellFormed D Δ) (hv : v.AllValidLifetimes Γv) (hg : v.GuardsAgree s c) :
    w.WeakWellFormed D Δ ∧ w.AllValidLifetimes Γv ∧ w.GuardsAgree s c := by
  have hr : Read v [e] w := Read.cons_iff.mpr ⟨w, hc, .base rfl rfl⟩
  exact ⟨hw.read hr, hv.read hr, hg.child hc⟩

/-- Simplification keeps the list held by a dead mutable borrow or an activated reserved
    loan. -/
private theorem Value.Bindable.expandFn {v : Value} {ηs : List Lifetime} (h : v.Bindable ηs)
    (s : SymbolId) (b : Bool) : (v.expandFn s b).Bindable ηs := by
  cases h with
  | deadMutBorrow hv =>
    subst hv
    exact .deadMutBorrow (by simp only [Value.expandFn]; rfl)
  | activatedResLoan hv =>
    subst hv
    exact .activatedResLoan (by simp only [Value.expandFn]; rfl)

/-- **Simplification keeps a positional typing.** -/
theorem HasTypeY.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γv : BC.LftCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value} (h : HasTypeY D Δ Γ Α Y U v τ) :
    Γ.exists = ∅ → v.WeakWellFormed D Δ → v.AllValidLifetimes Γv → v.GuardsAgree s c →
      HasTypeY D Δ Γ Α Y U (v.expandFn s c) (τ.expandFn s c) := by
  induction h with
  | @exact Γ Α Y U v _ htgt hY hnf =>
    intro _ hw _ hg
    subst htgt
    refine .exact (Value.toBC_expand s c v hg).symm
      ((Value.exactBudget_expandFn s c v).trans hY) ?_
    rw [Value.toBC_expand s c v hg]
    exact noForbidden_expandFn s c hnf
  | @tail Γ Α Y U Y₁ U₁ Y₂ v τ τ' h₁ hch hY hU hU₁ hbind hcons hnf ih =>
    intro hΓ hw hv hg
    have hτ : τ.WellFormed D Δ.toBC := (h₁.toChain hΓ).wf_fwd hD hw.toBCWF
    refine .tail (ih hΓ hw hv hg)
      (hch.expandRec hD s c hτ.toL hτ.closed (chain_disjoint_of_empty hΓ hcons)) hY hU hU₁
      (fun hne => ?_) hcons (noForbidden_expandFn s c hnf)
    obtain ⟨ηs, hb, hle⟩ := hbind hne
    exact ⟨ηs, hb.expandFn s c, hle⟩
  | @tuple Γ Α Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
    intro hΓ hw hv hg
    subst hsrc htgt
    have hch : ∀ i (hi : i < vs.length), vs[i].WeakWellFormed D Δ ∧
        vs[i].AllValidLifetimes Γv ∧ vs[i].GuardsAgree s c := fun i hi =>
      Value.expand_child (e := .field i) (by simp [Value.childAt, hi]) hw hv hg
    refine .tuple (vs := vs.map (Value.expandFn s c)) (τs := τs.map (BC.Value.expandFn s c))
      (by simp only [Value.expandFn]) (by simp only [BC.Value.expandFn]) (by simpa using hlen)
      (by simpa using hlenY) hsum (fun i hi hi' => ?_) (by simpa using hlenU) hsumU hUs
      (fun i hi hi' hi'' hi''' => ?_)
    · simpa [Value.hiddenOf_expandFn] using hfund i (by simpa using hi) hi'
    · have hi₀ : i < vs.length := by simpa using hi
      have hi₁ : i < τs.length := by simpa using hi'
      simpa using ih i hi₀ hi₁ hi'' hi''' hΓ (hch i hi₀).1 (hch i hi₀).2.1 (hch i hi₀).2.2
  | @cons Γ Α Y U _ _ T n αs? τs υs ηs τs' Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs
      _ ih =>
    intro hΓ hw hv hg
    subst hsrc htgt
    have hch : ∀ k (hk : k < υs.length), υs[k].WeakWellFormed D Δ ∧
        υs[k].AllValidLifetimes Γv ∧ υs[k].GuardsAgree s c := fun k hk =>
      Value.expand_child (e := .field k) (by simp [Value.childAt, hk]) hw hv hg
    refine .cons (υs := υs.map (Value.expandFn s c)) (τs' := τs'.map (BC.Value.expandFn s c))
      (by simp only [Value.expandFn, if_true]; rfl) (by simp only [BC.Value.expandFn])
      (by simpa using hlen) (by simpa using hlenY) hsum (fun k hk hk' => ?_)
      (by simpa using hlenU) hsumU hUs (fun k hk hk' hk'' hk''' => ?_)
    · simpa [Value.hiddenOf_expandFn] using hfund k (by simpa using hk) hk'
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < τs'.length := by simpa using hk'
      simpa using ih k hk₀ hk₁ hk'' hk''' hΓ (hch k hk₀).1 (hch k hk₀).2.1 (hch k hk₀).2.2
  | @fold Γ Α Y U _ _ T T_d n αs? αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY hsum hfund hlenU hsumU hUs hdisjU hall ih =>
    intro hΓ hw hv hg
    subst hsrc htgt hσ
    have horig : HasTypeY D Δ Γ Α Y U (.adt T n true αs? τs υs ηs)
        (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
      .fold rfl rfl hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd rfl hlenυ hlenY hsum
        hfund hlenU hsumU hUs hdisjU hall
    have hwT := (horig.toChain hΓ).wf_fwd hD (Value.WeakWellFormed.toBCWF hw hD)
    have hwτ' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ.toBC :=
      fun j hj => (BC.Value.WellFormed.adt_iff.mp hwT).2.1 _ (List.getElem_mem hj)
    have hch : ∀ k (hk : k < υs.length), υs[k].WeakWellFormed D Δ ∧
        υs[k].AllValidLifetimes Γv ∧ υs[k].GuardsAgree s c := fun k hk =>
      Value.expand_child (e := .field k) (by simp [Value.childAt, hk]) hw hv hg
    refine .fold (υs := υs.map (Value.expandFn s c)) (τs' := τs'.map (BC.Value.expandFn s c))
      (by simp only [Value.expandFn, if_true]; rfl) (by simp only [BC.Value.expandFn]) hd hn hlenα
      (by simpa using hlenτ)
      (fun j hj => by
        simp only [List.getElem_map]
        exact BC.Compat.trans (hcompat j hj) (BC.ExpandRel.compat_self (Γ := Γ) (gs := s) (gb := c)
          (BC.ExpandRel.self _) (hwτ' j (by omega)).toL (hwτ' j (by omega)).closed hD))
      hlenη hnodup hcs hnfα
      (fun j hj => by
        simp only [List.getElem_map]
        exact noForbidden_expandFn s c (hnfτ j (by simpa using hj)))
      (Finset.subset_empty.mp (hηd ▸ Finset.inter_subset_inter_left
        (Finset.union_subset_union subset_rfl (fun γ hγ => by
          obtain ⟨τ, hτ, hγτ⟩ := mem_tyLftsUnion.mp hγ
          obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
          exact mem_tyLftsUnion.mpr ⟨σ, hσ, BC.Value.lifetimes_expandFn_subset s c σ hγτ⟩))))
      rfl (by simpa using hlenυ) (by simpa using hlenY) hsum (fun k hk hk' => ?_)
      (by simpa using hlenU) hsumU hUs hdisjU (fun k hk hk' hk'' hk''' => ?_)
    · simpa [Value.hiddenOf_expandFn] using hfund k (by simpa using hk) hk'
    have hk₀ : k < υs.length := by simpa using hk
    have hkf : k < (T_d.fieldTypes n αs' τs' (ηs.map some)).length := by
      simp only [BC.TypeDecl.fieldTypes, List.length_map] at hk' ⊢
      exact hk'
    have hchild := hall k hk₀ hkf hk'' hk'''
    have hres := ih k hk₀ hkf hk'' hk''' hΓ (hch k hk₀).1 (hch k hk₀).2.1 (hch k hk₀).2.2
    have hwf := BC.TypeDecl.fieldTypes_wellFormed (n := n) (γs := ηs.map some) hD hd hwT k hkf
    have hrel := BC.ExpandRel.fieldTypes (Γ := Γ) (gs := s) (gb := c) hD hd hn hwT.toL
      (fun τ hτ => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact (hwτ' j hj).closed)
      (τs₁ := τs'.map (BC.Value.expandFn s c)) (by simp)
      (fun j hj _ => by simpa using BC.ExpandRel.self _)
      (fun τ hτ => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact hnfτ j hj) (Γk := Γ) subset_rfl
      (fun a ha => by
        obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
        exact hnfα i hi a hia)
      (fun a ha => by
        obtain ⟨η, hη, he⟩ := List.mem_map.mp ha
        cases he
        simp only [BC.ExtLftCtx.forbidden, hΓ, Finset.empty_union]
        intro hc
        have hm : a ∈ ηs.toFinset ∩ Γ.consumed :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hη, hc⟩
        rw [hcs] at hm
        exact Finset.notMem_empty _ hm) k hkf hk'
    have hca := BC.Value.ClosedIn.expandFn s c hwf.closed
    have hwa := BC.Value.WellFormedL.expandFn' s c hD hwf.toL hwf.closed
    have hnfk := hchild.noForbidden_target
    have hnfb : (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us k).toFinset)).NoForbidden
        (T_d.fieldTypes n αs' (τs'.map (BC.Value.expandFn s c)) (ηs.map some))[k] :=
      hnfk.of_subset fun _ hx => BC.TypeDecl.fieldTypes_lifetimes_mono rfl
        (fun _ _ _ => Or.inl rfl)
        ⟨by simp, fun j _ _ => by
          simpa only [List.getElem_map] using BC.Value.lifetimes_expandFn_subset s c _⟩
        k hk' hkf hx
    have hstep := (BC.ExtSubtype.of_layout hD hrel.layout hca (hrel.closed hca) hwa
      (hrel.wf hwa) (Γ := Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us k).toFinset)) Α
      .regular hΓ (noForbidden_expandFn s c hnfk) hnfb).1
    simp only [List.getElem_map]
    exact .tail (Y₂ := 0) hres (Chain.of_ext hstep) (by simp) (by simp) (hUs k hk''' hk'')
      (by simp) (by simp) hnfb
  | @cyclicMutBorrow Γ Α Y U Y₂ _ _ ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hsrc htgt hge hnf
      hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc _ ih =>
    intro hΓ hw hv hg
    subst hsrc htgt
    obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .cycle) rfl hw hv hg
    have hτp : τ_p.WellFormed D Δ.toBC := hw.2.2.2.1
    have hτc : τ_c.WellFormed D Δ.toBC := hw.2.2.2.2.1
    have hc' : τ'_p.Closed := (hp.closed_iff hD).mpr hτp.closed
    have hτ'p : τ'_p.WellFormedL D Δ.toBC := (hp.wellFormedL_iff hD hc').mpr hτp.toL
    have hcont := ih rfl hwc hvc hgc
    rw [← Value.hiddenOf_expandFn s c v_c] at hcont
    refine .cyclicMutBorrow (by simp only [Value.expandFn]; rfl) (by simp only [BC.Value.expandFn])
      hge hnf (hp.expandRec hD s c hτ'p hc' (seal_exists_inter_consumed Γ))
      (noForbidden_expandFn s c hnfp) (noForbidden_expandFn s c hnfp')
      (by rw [Value.hiddenOf_expandFn]; exact hY₂) hY₂U hcs ?_
      (hch.expandRec hD s c hτc.toL hτc.closed (chain_disjoint_of_empty hΓ hcs))
      (noForbidden_expandFn s c hnfc_c) (noForbidden_expandFn s c hnfc) hcont
    refine BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hY₂d ?_
    exact Finset.union_subset_union (Finset.union_subset_union subset_rfl
      (BC.Value.lifetimes_expandFn_subset s c τ_p)) (BC.Value.lifetimes_expandFn_subset s c τ'_p)
  | @mutBorrow Γ Α Y U Y_c U_c _ _ ℓ α₀ α β τ_p_0 τ_p τ'_p τ'_c v_c hsrc htgt hge hnf hp hnfp hnfp'
      hYc hUc hUcY hdisj _ ih =>
    intro hΓ hw hv hg
    subst hsrc htgt
    obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .deref) rfl hw hv hg
    have hτp : τ_p.WellFormed D Δ.toBC := hw.2.2.1
    have hc' : τ'_p.Closed := (hp.closed_iff hD).mpr hτp.closed
    have hτ'p : τ'_p.WellFormedL D Δ.toBC := (hp.wellFormedL_iff hD hc').mpr hτp.toL
    refine .mutBorrow (by simp only [Value.expandFn]; rfl) (by simp only [BC.Value.expandFn])
      hge hnf
      (hp.expandRec hD s c hτ'p hc' (seal_exists_inter_consumed Γ)) (noForbidden_expandFn s c hnfp)
      (noForbidden_expandFn s c hnfp') hYc hUc hUcY ?_ (ih hΓ hwc hvc hgc)
    refine BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hdisj ?_
    exact Finset.union_subset_union (Finset.union_subset_union subset_rfl
      (BC.Value.lifetimes_expandFn_subset s c τ_p)) (BC.Value.lifetimes_expandFn_subset s c τ'_p)
  | @resLoan Γ Α Y U Y_c U_c _ _ ℓ α₀ β₀ α α' β β' vis τ_p τ'_p τ'_c τ_f τ'_f τ_s v_c hsrc htgt
      hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj _ ih =>
    intro hΓ hw hv hg
    subst hsrc htgt
    obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hv hg
    have hτp : τ_p.WellFormed D Δ.toBC := hw.2.2.2.1
    have hc' : τ'_p.Closed := (hp.closed_iff hD).mpr hτp.closed
    have hτ'p : τ'_p.WellFormedL D Δ.toBC := (hp.wellFormedL_iff hD hc').mpr hτp.toL
    have hlat : (latestFuture τ_f τ_s).WellFormed D Δ.toBC :=
      BC.Value.WellFormed.latestFuture hw.2.2.2.2.1 (fun τ hτ => (hw.2.2.2.2.2 τ hτ).1)
    have hlatE : (latestFuture τ_f τ_s).expandFn s c =
        latestFuture (τ_f.expandFn s c) (τ_s.map (BC.Value.expandFn s c)) :=
      (latestFuture_map _ _ _).symm
    refine .resLoan (by simp only [Value.expandFn]; rfl) (by simp only [BC.Value.expandFn])
      hge hle
      hnf (hp.expandRec hD s c hτ'p hc' (seal_exists_inter_consumed Γ))
      (hlatE ▸ hf.expandRec hD s c hlat.toL hlat.closed (seal_exists_inter_consumed Γ))
      (noForbidden_expandFn s c hnfp) (noForbidden_expandFn s c hnfp')
      (hlatE ▸ noForbidden_expandFn s c hnff) (noForbidden_expandFn s c hnff') hYc hUc hUcY ?_
      (ih hΓ hwc hvc hgc)
    refine BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hdisj ?_
    rw [← hlatE]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
      (Finset.union_subset_union subset_rfl (BC.Value.lifetimes_expandFn_subset s c τ_p))
      (BC.Value.lifetimes_expandFn_subset s c τ'_p))
      (BC.Value.lifetimes_expandFn_subset s c _)) (BC.Value.lifetimes_expandFn_subset s c τ'_f)
  | @shrLoanHidden Γ Α Y U _ v_c _ ℓ α hsrc _ ih =>
    intro hΓ hw hv hg
    subst hsrc
    obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hv hg
    exact .shrLoanHidden (by simp only [Value.expandFn]; rfl) (ih hΓ hwc hvc hgc)
  | @ghost Γ Α Y U _ v_c _ ηs hsrc _ ih =>
    intro hΓ hw hv hg
    subst hsrc
    obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hv hg
    exact .ghost (by simp only [Value.expandFn]; rfl) (ih hΓ hwc hvc hgc)
  | @box Γ Α Y U _ v_c _ _ hsrc htgt _ ih =>
    intro hΓ hw hv hg
    subst hsrc htgt
    obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .deref) rfl hw hv hg
    exact .box (by simp only [Value.expandFn]) (by simp only [BC.Value.expandFn])
      (ih hΓ hwc hvc hgc)
  | @bot Γ Α Y U Y₁ v _ τ_b τ' X htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    intro hΓ hw hv hg
    subst htgt
    have hbc := Value.toBC_expand s c v hg
    have hat : chainForgetAt D Δ Γ none Α (U ∩ (v.expandFn s c).hiddenOf) false v.toBC τ' :=
      ⟨Y₁, X, by rw [Value.hiddenOf_expandFn]; exact Multiset.le_inter hY hYh, hc, hch, hxf⟩
    obtain ⟨hat', hcomp'⟩ := hat.expandRec hD s c hw.toBC hw.toBC_closed
      (exists_inter_consumed_of_empty hΓ)
    have hf' := hf.expandFn hD s c hw hv hg rfl
    rw [← Value.hiddenOf_expandFn s c v] at hf'
    exact HasTypeY.bot_of_at (by simp only [BC.Value.expandFn]) (hbc ▸ hat')
      (hcomp'.trans hcompat) hf'
      (CompatType.expand_left s c hw hg hct) (hbc ▸ noForbidden_expandFn s c hnf)
  | @ifThenElseTrue Γ Α Y U Y_v U_v _ v_c _ τ_i_0 τ τ' s' hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    intro hΓ hw hv hg
    subst hsrc htgt
    obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .ifThenElse) rfl hw hv hg
    by_cases hs : s = s'
    · subst hs
      have hc : true = c := hg (.base rfl rfl)
      subst hc
      simpa only [Value.expandFn, BC.Value.expandFn, if_true] using
        (ih hΓ hwc hvc hgc).mono_budget hYv hUv
    · simp only [Value.expandFn, BC.Value.expandFn, hs, if_false]
      exact .ifThenElseTrue rfl rfl hYv hUv hUvY (disj_expandFn s c hdisj) (noForbidden_expandFn s c hnf)
        (ih hΓ hwc hvc hgc)
  | @ifThenElseFalse Γ Α Y U Y_v U_v _ v_c _ τ_i_0 τ τ' s' hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    intro hΓ hw hv hg
    subst hsrc htgt
    obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .ifThenElse) rfl hw hv hg
    by_cases hs : s = s'
    · subst hs
      have hc : false = c := hg (.base rfl rfl)
      subst hc
      simpa only [Value.expandFn, BC.Value.expandFn, if_true, Bool.false_eq_true, if_false]
        using (ih hΓ hwc hvc hgc).mono_budget hYv hUv
    · simp only [Value.expandFn, BC.Value.expandFn, hs, if_false]
      exact .ifThenElseFalse rfl rfl hYv hUv hUvY (disj_expandFn s c hdisj) (noForbidden_expandFn s c hnf)
        (ih hΓ hwc hvc hgc)

theorem HasType.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (hw : v.WeakWellFormed D Δ) {Γv : BC.LftCtx} (hv : v.AllValidLifetimes Γv)
    (hg : v.GuardsAgree s c) (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α (v.expandFn s c) (τ.expandFn s c) := by
  unfold HasType at h ⊢
  rw [Value.hiddenOf_expandFn]
  exact HasTypeY.expandFn hD s c h rfl hw hv hg

/-- Simplifying the conditional types preserves closedness. -/
theorem closedIn_expand (s : SymbolId) (c : Bool) (τ : BC.Value) :
    ∀ {A : List Nat}, τ.ClosedIn A → (τ.expandFn s c).ClosedIn A := by
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot => intro A h; simpa only [BC.Value.expandFn] using h
  | tuple τs ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α p q ihp ihq =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihq h.2.2⟩
  | shrBorrow α τ ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | resLoan α p q β f ihp ihq ihf =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ihp h.2.1, ihq h.2.2.1, h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ⟨h.1, ihp h.2.1, h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map] at h ⊢
      exact ⟨h.1, fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map] at h ⊢
      exact ⟨h.1, fun υ hυ => ihυ υ hυ (h.2 υ hυ)⟩
  | fnPtr n C τs τ ihs ih =>
      intro A h
      simp only [BC.Value.expandFn, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map] at h ⊢
      exact ⟨h.1, fun τ' hτ' => ihs τ' hτ' (h.2.1 τ' hτ'), ih h.2.2⟩
  | ifThenElse s' τ₀ τ₁ ih₀ ih₁ =>
      intro A h
      simp only [BC.Value.ClosedIn] at h
      simp only [BC.Value.expandFn]
      by_cases hs : s = s'
      · cases c with
        | true => simpa only [hs, if_true] using ih₀ h.1
        | false => simpa only [hs, if_true, Bool.false_eq_true, if_false] using ih₁ h.2
      · simp only [hs, if_false, BC.Value.ClosedIn]
        exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Simplification preserves the (closed) well-formedness of a BC type. -/
theorem wellFormed_expand {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {τ : BC.Value} (h : τ.WellFormed D Δ) :
    (τ.expandFn s c).WellFormed D Δ :=
  BC.Value.WellFormed.iff_closed_L.mpr
    ⟨closedIn_expand s c τ (BC.Value.WellFormed.closed _ h),
      ((BC.Value.compat_expand s c τ h).wellFormedL_iff hD).mpr h.toL⟩

private theorem forall_wf_map {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (s : SymbolId) (c : Bool)
    (hD : D.WellFormed) {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    ∀ τ ∈ τs.map (BC.Value.expandFn s c), τ.WellFormed D Δ := by
  intro τ hτ
  obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
  exact BC.Value.WellFormed.iff_closed_L.mpr
    ⟨closedIn_expand s c τ₀ (BC.Value.WellFormed.closed _ (h τ₀ h₀)),
      ((BC.Value.compat_expand s c τ₀ (h τ₀ h₀)).wellFormedL_iff hD).mpr (h τ₀ h₀).toL⟩

/-- **Simplification preserves local well-formedness** of values whose conditionals
    on the guard select the simplified branch. Type-variable concretizations are
    symbol free, hence unchanged. -/
theorem Value.WellFormed.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hsym : ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.symbols = ∅)
    (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hw : v.WellFormed D Δ Γ Α allowDead) {Γv : LftCtx} (hv : v.AllValidLifetimes Γv)
    (hg : v.GuardsAgree s c) :
    (v.expandFn s c).WellFormed D Δ Γ Α allowDead := by
  have hτL := fun {τ : BC.Value} (h : τ.WellFormedL D Δ.toBC) (hlc : τ.Closed) =>
    ((BC.Value.compat_expandRec s c τ h (BC.Value.ClosedIn.toLCv hlc)).wellFormedL_iff hD
      (BC.Value.ClosedIn.expandFn s c hlc)).mpr h
  have hτ := fun {τ : BC.Value} (h : τ.WellFormed D Δ.toBC) => wellFormed_expand hD s c h
  have key : ∀ m : Nat, ∀ {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value},
      sizeOf v < m → v.WellFormed D Δ Γ Α allowDead → v.AllValidLifetimes Γv →
      v.GuardsAgree s c → (v.expandFn s c).WellFormed D Δ Γ Α allowDead := by
    intro m
    induction m with
    | zero => intro Γ Α allowDead v hsz; omega
    | succ m ih =>
      intro Γ Α allowDead v hsz hw hv hg
      have hlist : ∀ {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {vs : List Value},
          (∀ w ∈ vs, sizeOf w < m) → (∀ w ∈ vs, w.GuardsAgree s c) →
          Values.AllValidLifetimes Γv vs → Values.WellFormed D Δ Γ Α vs allowDead →
          Values.WellFormed D Δ Γ Α (vs.map (Value.expandFn s c)) allowDead := by
        intro Γ Α allowDead vs hsz' hg' hvs hws
        induction vs with
        | nil => trivial
        | cons w ws ihs =>
            simp only [Values.WellFormed, Values.AllValidLifetimes, List.map_cons] at hws hvs ⊢
            exact ⟨ih (hsz' w (List.mem_cons_self ..)) hws.1 hvs.1
                (hg' w (List.mem_cons_self ..)),
              ihs (fun u hu => hsz' u (List.mem_cons_of_mem _ hu))
                (fun u hu => hg' u (List.mem_cons_of_mem _ hu)) hvs.2 hws.2⟩
      cases v with
      | fnPtr f τs τ_fn τ_fn_0 =>
          obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, ⟨βs, κs, hfr, hκ, hsub, hsigv⟩, hwτ,
            hwfs, hsym', hvalid, hmove, hforget, hfresh, hpin, hw₀, hshape⟩ := hw
          have hsigsym : (f_d.sig βs κs τs).symbols = ∅ :=
            BC.FunDecl.sig_symbols_empty (hD.2 _ _ hf) hsym'
          have hsigwf : (f_d.sig βs κs τs).WellFormedLayout D Δ.toBC :=
            BC.FunDecl.sig_wellFormedLayout hD hf βs κs hlτ (fun τ hτ => (hwfs τ hτ).toLayout)
          have hsigc : (f_d.sig βs κs τs).Closed := hsigwf.closed _
          have hsub' := hsub.expandRec hD s c hsigwf.toL (by lcv_close)
          rw [BC.Value.expand_eq_self s c _ (by rw [hsigsym]; exact Finset.notMem_empty s)]
            at hsub'
          have hpin' := hpin.expandRec hD s c hw₀.toL (by lcv_close) (ext_exists_inter_consumed _)
          have hX : Γ.lifetimes ∪ (τ_fn_0.expandFn s c).allLifetimes ∪ BC.Values.allLifetimes τs ⊆
              Γ.lifetimes ∪ τ_fn_0.allLifetimes ∪ BC.Values.allLifetimes τs :=
            Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
              (fun x hx => BC.Value.allLifetimes_expand s c τ_fn_0 x hx)) (Finset.Subset.refl _)
          simp only [Value.expandFn]
          refine ⟨f_d, hf, hlτ, n, C₀, τs_fn.map (BC.Value.expandFn s c), τ'.expandFn s c,
            by subst heq; simp only [BC.Value.expandFn], ⟨βs, κs, hfr, hκ, hsub', hsigv⟩, hτ hwτ,
                hwfs, hsym', hvalid,
            hmove, fun j τ_j hj hc => ?_, fun γ hγ j τ_j hj => ?_, hpin', hτ hw₀, ?_⟩
          · obtain ⟨βs', hfr', hF⟩ := hforget j τ_j hj hc
            exact ⟨βs', hfr'.mono hX, hF⟩
          · obtain ⟨βs', τ'_j, hfr', hinst, hw', hm, hfg⟩ := hfresh γ hγ j τ_j hj
            exact ⟨βs', τ'_j, hfr'.mono (Finset.union_subset_union (Finset.union_subset_union
              (Finset.Subset.refl _) (fun x hx => BC.Value.allLifetimes_expand s c τ_fn_0 x hx))
              (Finset.Subset.refl _)), hinst, hw', hm, hfg⟩
          · obtain ⟨n', C', τs'', τ''', rfl⟩ := hshape
            exact ⟨n', C', τs''.map (BC.Value.expandFn s c), τ'''.expandFn s c,
              by simp only [BC.Value.expandFn]⟩
      | lit q lv =>
          simp only [Value.expandFn]
          exact hw
      | var name w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨τ, hty, hww, hht, hfz, hτw, hforget⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .var) rfl
          have hweak := hww.weak hD
          have hfix : τ.expandFn s c = τ :=
            BC.Value.expand_eq_self s c τ (by rw [hsym hty]; exact Finset.notMem_empty s)
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          refine ⟨τ, hty, ih (by simp at hsz; omega) hww hv hgw, ?_,
            Value.Frozen.expandFn s c w hfz, hτw, ?_⟩
          · simpa only [hfix] using HasType.expandFn hD s c hweak hv hgw hht
          · intro hforg
            exact ((hforget hforg).expandFn hD s c hweak hv hgw rfl).of_hiddenOf_eq
              (Value.hiddenOf_expandFn s c w)
      | tuple vs =>
          simp only [Value.WellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          refine hlist ?_ ?_ hv hw
          · intro w hm
            have := List.sizeOf_lt_of_mem hm
            simp at hsz
            omega
          · intro w hm
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
            exact hg.child (e := .field i) (by simp only [Value.childAt, hi])
      | mutLoan vis ℓ α₀ α f ts =>
          simp only [Value.WellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hw.1, hw.2.1, subtypeSequence.expandFn hD s c hw.2.2.2.1.toL (fun _x _hx =>
              (hw.2.2.2.2 _x _hx).toL)
              hw.2.2.2.1.closed (fun _x _hx => (hw.2.2.2.2 _x _hx).closed) hw.2.2.1,
            hτ hw.2.2.2.1, forall_wf_map s c hD hw.2.2.2.2⟩
      | mutBorrow ℓ α₀ α p₀ p w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hle, hcompat, hpin, hww, hwp⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .deref) rfl
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hle, hcompat.expandFn s c (hww.weak hD) hwp.toL (wf_lcv hwp) hgw,
            hpin.expandRec hD s c hwp.toL (by lcv_close) (ext_exists_inter_consumed _),
            ih (by simp at hsz; omega) hww hv.2.2.2.2 hgw, hτ hwp⟩
      | deadMutBorrow α τ_p_0 p τ_c_0 q =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          obtain ⟨hcp, hdead, hpw, hqw, hsub, hshr, hc₀w⟩ := hw
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨BC.Compat.expandFn s c hpw hqw hcp, hdead, hτ hpw, hτ hqw,
            hsub.expandRec hD s c hpw.toL (by lcv_close) (ext_exists_inter_consumed _),
            hshr.expandRec hD s c hc₀w.toL (by lcv_close) rfl, hτ hc₀w⟩
      | cyclicMutLoan vis ℓ Α_c α f ts =>
          simp only [Value.WellFormed] at hw
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hw.1, hw.2.1, subtypeSequence.expandFn hD s c hw.2.2.2.1.toL (fun _x _hx =>
              (hw.2.2.2.2 _x _hx).toL)
              hw.2.2.2.1.closed (fun _x _hx => (hw.2.2.2.2 _x _hx).closed) hw.2.2.1,
            hτ hw.2.2.2.1, forall_wf_map s c hD hw.2.2.2.2⟩
      | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 q w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hcp, hdead, hht, hww, hpw, hqw, hsub, hshr, hc₀w⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .cycle) rfl
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨BC.Compat.expandFn s c hpw hqw hcp, hdead,
            HasType.expandFn hD s c (hww.weak hD) hv.2.2.2.2.2.2 hgw hht,
            ih (by simp at hsz; omega) hww hv.2.2.2.2.2.2 hgw, hτ hpw, hτ hqw,
            hsub.expandRec hD s c hpw.toL (by lcv_close) (ext_exists_inter_consumed _),
            hshr.expandRec hD s c hc₀w.toL (by lcv_close) rfl, hτ hc₀w⟩
      | virtualMutLoan α₀ α w f ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hww, hle, hht, hseq, hforg, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          have hweak := hww.weak hD
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨ih (by simp at hsz; omega) hww hv.2.2.1 hgw, hle,
            HasType.expandFn hD s c hweak hv.2.2.1 hgw hht,
            subtypeSequence.expandFn hD s c hfw.toL (fun _x _hx => (htw _x _hx).toL) hfw.closed
              (fun _x _hx => (htw _x _hx).closed) hseq,
            (hforg.expandFn hD s c hweak hv.2.2.1 hgw rfl).of_hiddenOf_eq
              (Value.hiddenOf_expandFn s c w), hτ hfw, forall_wf_map s c hD htw⟩
      | fakeMutLoan α w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ih (by simp at hsz; omega) hw hv.2 (hg.child (e := .loan) rfl)
      | shrLoan vis ℓ α w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨hw.1, ih (by simp at hsz; omega) hw.2 hv.2 (hg.child (e := .loan) rfl)⟩
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          have hw₀ := BC.Value.WellFormed.shrBorrow (α := some α₀) rfl hw.2.2.1
          have hpin := hw.1.expandRec hD s c hw₀.toL hw₀.closed (ext_exists_inter_consumed _)
          simp only [BC.Value.expandFn] at hpin
          exact ⟨hpin, hw.2.1, hτ hw.2.2.1, hτ hw.2.2.2⟩
      | deadShrBorrow α τ₀ τ =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          have hw₀ := BC.Value.WellFormed.shrBorrow (α := α) rfl hw.2.2.2
          have hpin := hw.1.expandRec hD s c hw₀.toL hw₀.closed (ext_exists_inter_consumed _)
          simp only [BC.Value.expandFn] at hpin
          exact ⟨hpin, hw.2.1, hτ hw.2.2.1, hτ hw.2.2.2⟩
      | resBorrow res ℓ α₀ α p ts β₀ β f₀ f =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, h₂, h₃, h₄, hseq, hcl, hpin, hpw, hfw, htw⟩ := hw
          have hlw := latestFuture_wellFormed' hpw htw
          have hcl' := BC.Compat.expandFn s c hlw hfw hcl
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hcl'
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨h₁, h₂, h₃, h₄, subtypeSequence.expandFn hD s c hpw.toL (fun _x _hx => (htw _x
              _hx).toL) hpw.closed
              (fun _x _hx => (htw _x _hx).closed) hseq, hcl',
            hpin.expandRec hD s c hfw.toL (by lcv_close) (ext_exists_inter_consumed _),
            hτ hpw, hτ hfw, forall_wf_map s c hD htw⟩
      | activatedResBorrow α p β f w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hrb, hww, hht⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hht' := HasType.expandFn (τ := BC.Value.mutBorrow β f p) hD s c (hww.weak hD)
            hv.2.2.1 hgw hht
          have hrb' := hτ hrb
          simp only [BC.Value.expandFn] at hht' hrb'
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hrb', ih (by simp at hsz; omega) hww hv.2.2.1 hgw, hht'⟩
      | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, hcov, hcl, hpin, hseq, hfw, hpw, htw⟩ := hw
          have hlw := latestFuture_wellFormed' hpw htw
          have hcl' := BC.Compat.expandFn s c hfw hlw hcl
          rw [← latestFuture_map (BC.Value.expandFn s c)] at hcl'
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨h₁, hcov, hcl', hpin.expandRec hD s c hfw.toL (by lcv_close) (ext_exists_inter_consumed _),
            subtypeSequence.expandFn hD s c hpw.toL (fun _x _hx => (htw _x _hx).toL) hpw.closed
              (fun _x _hx => (htw _x _hx).closed) hseq,
            hτ hfw, hτ hpw, forall_wf_map s c hD htw⟩
      | resLoan res ℓ α₀ α p w vis β₀ β f ts =>
          simp only [Value.WellFormed] at hw
          obtain ⟨h₁, h₂, h₃, hww, hct, hpf, hseq, hres, hvis, hpw, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          have hweak := hww.weak hD
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          refine ⟨h₁, h₂, h₃, ih (by simp at hsz; omega) hww hv.2.2.2.2.1 hgw,
            hct.expandFn s c hweak hpw.toL (wf_lcv hpw) hgw, BC.Compat.expandFn s c hpw hfw hpf,
            subtypeSequence.expandFn hD s c hfw.toL (fun _x _hx => (htw _x _hx).toL) hfw.closed
              (fun _x _hx => (htw _x _hx).closed) hseq, ?_, hvis, hτ hpw, hτ hfw,
            forall_wf_map s c hD htw⟩
          intro hr
          obtain ⟨hd, hht, hforg⟩ := hres hr
          exact ⟨hd, HasType.expandFn hD s c hweak hv.2.2.2.2.1 hgw hht,
            (hforg.expandFn hD s c hweak hv.2.2.2.2.1 hgw rfl).of_hiddenOf_eq (Value.hiddenOf_expandFn s c _)⟩
      | activatedResLoan α p q β f w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hdead, hrl, hww, hht⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.AllValidLifetimes] at hv
          have hht' := HasType.expandFn (τ := BC.Value.mutLoan β f) hD s c (hww.weak hD)
            hv.2.2.1 hgw hht
          have hrl' := hτ hrl
          simp only [BC.Value.expandFn] at hht' hrl'
          simp only [Value.expandFn, Value.WellFormed]
          exact ⟨hdead, hrl', ih (by simp at hsz; omega) hww hv.2.2.1 hgw, hht'⟩
      | ghost w ηs =>
          simp only [Value.WellFormed] at hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.AllValidLifetimes] at hv
          simp only [Value.expandFn, Value.WellFormed]
          exact ih (by simp at hsz; omega) hw hv hgw
      | cyclicResLoan vis ℓ Α_c β₀ β f ts w =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hle, hvis, hseq, hww, hforg, hfw, htw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .loan) rfl
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ⟨hle, hvis, subtypeSequence.expandFn hD s c hfw.toL (fun _x _hx => (htw _x _hx).toL)
              hfw.closed
              (fun _x _hx => (htw _x _hx).closed) hseq,
            ih (by simp at hsz; omega) hww hv.2.2.2.1 hgw,
            (hforg.expandFn hD s c (hww.weak hD) hv.2.2.2.1 hgw rfl).of_hiddenOf_eq (Value.hiddenOf_expandFn s c _),
            hτ hfw, forall_wf_map s c hD htw⟩
      | box w =>
          simp only [Value.WellFormed] at hw
          simp only [Value.expandFn, Value.WellFormed]
          simp only [Value.AllValidLifetimes] at hv
          exact ih (by simp at hsz; omega) hw hv (hg.child (e := .deref) rfl)
      | adt T n cons αs ts vs ηs =>
          simp only [Value.WellFormed] at hw
          obtain ⟨⟨T_d, hd, hshape, hαs, hlen, hn, hconsη, hfields⟩, hvs, htw⟩ := hw
          have hgv : ∀ k (hk : k < vs.length), vs[k].GuardsAgree s c := fun k hk =>
            hg.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk])
          have hvv : Values.AllValidLifetimes Γv vs := by
            cases αs with
            | none => exact hv.1
            | some as =>
                simp only [Value.AllValidLifetimes] at hv
                exact hv.2.2.1
          have hvs' : Values.WellFormed D Δ Γ Α (vs.map (Value.expandFn s c)) allowDead := by
            refine hlist ?_ ?_ hvv hvs
            · intro w hm
              have := List.sizeOf_lt_of_mem hm
              simp at hsz
              omega
            · intro w hm
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
              exact hgv k hk
          have hweak : ∀ k (hk : k < vs.length), vs[k].WeakWellFormed D Δ :=
            fun k hk => (hvs.get k hk).weak hD
          simp only [Value.expandFn, Value.WellFormed]
          cases cons with
          | true =>
              simp only [↓reduceIte]
              refine ⟨⟨T_d, hd, by simpa using hshape, hαs, hlen, hn, fun _ => hconsη rfl, ?_⟩, hvs', htw⟩
              intro τf hτf
              obtain ⟨hl, hc, -⟩ := hfields τf hτf
              refine ⟨by simpa only [List.length_map] using hl, ?_, ?_⟩
              · intro k hk hk'
                simp only [List.length_map] at hk
                simpa only [List.getElem_map] using
                  (hc k hk hk').expand_left s c (hweak k hk) (hgv k hk)
              · intro hf
                cases hf
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨as, rfl⟩ : ∃ as, αs = some as := by
                cases αs with
                | none => exact absurd (hshape.mpr rfl) (by simp)
                | some as => exact ⟨as, rfl⟩
              have hadt : (BC.Value.adt T (as.map BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
                BC.Value.WellFormedL.adt_iff.mpr
                  ⟨⟨T_d, hd, by simpa using (hαs as rfl).symm, hlen.symm⟩, (fun _x _hx => (htw _x _hx).toL)⟩
              have htsC : ∀ τ ∈ ts, τ.Closed := fun τ hτ => BC.Value.WellFormed.closed _ (htw τ hτ)
              have hts : BC.Values.LCv [] ts := by
                simp only [Value.AllValidLifetimes] at hv
                exact BC.Values.LCv_iff.mpr (fun τ hτ => (hv.2.1 τ hτ).toLCv)
              refine ⟨⟨T_d, hd, by simp, hαs,
                by simpa only [List.length_map] using hlen,
                hn, False.elim, ?_⟩,
                hvs', forall_wf_map s c hD htw⟩
              intro τf hτf
              simp only [Option.getD_some] at hτf ⊢
              subst hτf
              obtain ⟨hl, hc, hh⟩ := hfields _ rfl
              simp only [Option.getD_some] at hl hc hh
              have hlf : (T_d.fieldTypes n as (ts.map (BC.Value.expandFn s c))
                    (ηs.map some)).length =
                  (T_d.fieldTypes n as ts (ηs.map some)).length := by
                simp only [BC.TypeDecl.fieldTypes, List.length_map]
              refine ⟨by simpa only [List.length_map, hlf] using hl, ?_, ?_⟩
              · intro k hk hk'
                simp only [List.length_map] at hk
                have hk₀ : k < (T_d.fieldTypes n as ts (ηs.map some)).length := by omega
                have hfw := BC.TypeDecl.fieldTypes_wellFormedL hD hd hadt k hk₀
                have hsub := BC.TypeDecl.fieldTypes_expand_subtypesRec hD s c hd hadt htsC hn k
                  hk₀ Γ Α
                have hcomp := hsub.toCompatRec hD (hτL hfw (by lcv_close))
                have hct := (hc k hk hk₀).expandFn s c (hweak k hk) hfw
                  (BC.TypeDecl.fieldTypes_LCv hD hd hts k hk₀) (hgv k hk)
                unfold CompatType at hct ⊢
                simpa only [List.getElem_map] using hct.trans hcomp
              · intro hf
                obtain ⟨hαs', hη, hh'⟩ := hh hf
                refine ⟨hαs', hη, fun k hk hk' => ?_⟩
                simp only [List.length_map] at hk
                have hk₀ : k < (T_d.fieldTypes n as ts (ηs.map some)).length := by omega
                have hsub := BC.TypeDecl.fieldTypes_expand_subtypesRec hD s c hd hadt htsC hn k
                  hk₀ Γ Α
                have hht := HasType.expandFn hD s c (hweak k hk) (hvv.get k hk) (hgv k hk)
                  (hh' k hk hk₀)
                simpa only [List.getElem_map] using hht.trans_subtype hsub
      | bot ow τ =>
          cases ow with
          | none =>
              simp only [Value.expandFn]
              exact hw
          | some w =>
              simp only [Value.WellFormed] at hw
              obtain ⟨hforg, hct, hww, htw⟩ := hw
              have hgw : w.GuardsAgree s c := hg.child (e := .bot) rfl
              have hweak := hww.weak hD
              simp only [Value.expandFn, Value.WellFormed]
              simp only [Value.AllValidLifetimes] at hv
              exact ⟨(hforg.expandFn hD s c hweak hv hgw rfl).of_hiddenOf_eq (Value.hiddenOf_expandFn s c _), hct.expand_left s c hweak hgw,
                ih (by simp at hsz; omega) hww hv hgw, htw⟩
      | ifThenElse s' b w τ'_i_0 τ =>
          simp only [Value.WellFormed] at hw
          obtain ⟨hww, htw, hct, hshr, hiw⟩ := hw
          have hgw : w.GuardsAgree s c := hg.child (e := .ifThenElse) rfl
          simp only [Value.AllValidLifetimes] at hv
          by_cases hs : s = s'
          · subst s'
            simpa only [Value.expandFn, ↓reduceIte] using
              ih (by simp at hsz; omega) hww hv.1 hgw
          · simp only [Value.expandFn, hs, ↓reduceIte, Value.WellFormed]
            exact ⟨ih (by simp at hsz; omega) hww hv.1 hgw, hτ htw,
              hct.expandFn s c (hww.weak hD) htw.toL (wf_lcv htw) hgw,
              hshr.expandRec hD s c hiw.toL (by lcv_close) rfl, hτ hiw⟩
  exact key _ (Nat.lt_succ_self _) hw hv hg

private theorem mem_cons_expand {τ_f τ : BC.Value} {τs : List BC.Value}
    (s : SymbolId) (c : Bool) (hm : τ ∈ τ_f :: τs) :
    τ.expandFn s c ∈ τ_f.expandFn s c :: τs.map (BC.Value.expandFn s c) := by
  simpa only [List.map_cons] using List.mem_map_of_mem (f := BC.Value.expandFn s c) hm

/-! ### Endpoints up to layout

The simplified target of a view is not the target at the simplified type arguments of an
ADT (`Value.expandFn` does not enter layout annotations), so the induction accepts any
endpoint of the simplified target in the sense of `BC.ExpandRel`. -/

section LayoutTargets

variable {D : BC.DeclCtx} {Δb : BC.TyVarCtx}

/-- `BC.ExpandRel` in `ext(Γ)` holds in `ext(Γ')`. -/
private theorem rel_ext {Γ Γ' : LftCtx} {a a' : BC.Value}
    (h : BC.ExpandRel D Δb (.ext Γ) a a') : BC.ExpandRel D Δb (.ext Γ') a a' :=
  h.mono (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])

/-- An extended subtyping in `ext(Γ)` towards a well-formed closed target, carried to
    endpoints of the simplified endpoints. -/
private theorem xr (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γ : LftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b a' b' : BC.Value} (h : BC.ExtSubtype D Δb (.ext Γ) Α m a b)
    (hwb : b.WellFormedL D Δb) (hcb : b.Closed)
    (h₁ : BC.ExpandRel D Δb (.ext Γ) (a.expandFn s c) a')
    (h₂ : BC.ExpandRel D Δb (.ext Γ) (b.expandFn s c) b') :
    BC.ExtSubtype D Δb (.ext Γ) Α m a' b' := by
  have hca := (h.closed_iff hD).mpr hcb
  exact BC.ExtSubtype.expandRel hD s c h ((h.wellFormedL_iff hD hca).mpr hwb) hca
    (ext_exists_inter_consumed _) h₁ h₂

/-- `xr` from a well-formed closed source. -/
private theorem xrS (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γ : LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b a' b' : BC.Value}
    (h : BC.ExtSubtype D Δb (.ext Γ) Α m a b) (hwa : a.WellFormedL D Δb) (hca : a.Closed)
    (h₁ : BC.ExpandRel D Δb (.ext Γ) (a.expandFn s c) a')
    (h₂ : BC.ExpandRel D Δb (.ext Γ) (b.expandFn s c) b') :
    BC.ExtSubtype D Δb (.ext Γ) Α m a' b' :=
  BC.ExtSubtype.expandRel hD s c h hwa hca (ext_exists_inter_consumed _) h₁ h₂

/-- A compatibility towards a well-formed closed type, carried to endpoints of the
    simplified types. -/
private theorem compat_rel (hD : D.WellFormed) (s : SymbolId) (c : Bool) {Γx : BC.ExtLftCtx}
    {a b a' b' : BC.Value} (h : BC.Compat D a b) (hwb : b.WellFormedL D Δb) (hcb : b.Closed)
    (h₁ : BC.ExpandRel D Δb Γx (a.expandFn s c) a')
    (h₂ : BC.ExpandRel D Δb Γx (b.expandFn s c) b') : BC.Compat D a' b' := by
  have hca := (h.closed_iff hD).mpr hcb
  have hwa := (BC.Compat.wellFormedL_iff hD h hca).mpr hwb
  exact (BC.ExpandRel.compat_self s c h₁ hwa hca hD).symm.trans
    (h.trans (BC.ExpandRel.compat_self s c h₂ hwb hcb hD))

/-- A compatibility towards a well-formed closed type, simplified. -/
private theorem compat_E (hD : D.WellFormed) (s : SymbolId) (c : Bool) {a b : BC.Value}
    (h : BC.Compat D a b) (hwb : b.WellFormedL D Δb) (hcb : b.Closed) :
    BC.Compat D (a.expandFn s c) (b.expandFn s c) := by
  have hca := (h.closed_iff hD).mpr hcb
  have hwa := (BC.Compat.wellFormedL_iff hD h hca).mpr hwb
  exact (BC.Value.compat_expandRec s c a hwa hca.toLCv).trans
    (h.trans (BC.Value.compat_expandRec s c b hwb hcb.toLCv).symm)

/-- Endpoints of the parts of a mutable borrow type give an endpoint of it. -/
private theorem rel_mutBorrow {Γ : LftCtx} {β : Option BC.LftVar} {p q p' q' : BC.Value}
    (hpq : BC.Compat D p q) (hwp : p.WellFormedL D Δb) (hwq : q.WellFormedL D Δb)
    (hcp : p.Closed) (hcq : q.Closed)
    (hp : BC.ExpandRel D Δb (.ext Γ) p p') (hq : BC.ExpandRel D Δb (.ext Γ) q q')
    (hβ : BC.LftVar.ClosedIn [] β := by lc_opt) :
    BC.ExpandRel D Δb (.ext Γ) (.mutBorrow β p q) (.mutBorrow β p' q') := by
  refine Or.inr ⟨.mutBorrow rfl rfl hp.layout hq.layout, BC.ExtLftCtx.noForbidden_ext _ _,
    BC.ExtLftCtx.noForbidden_ext _ _, ⟨hβ, hp.closed hcp, hq.closed hcq⟩, ?_⟩
  rw [BC.Value.WellFormedL.mutBorrow_iff]
  exact ⟨(hp.compat hwp hcp).symm.trans (hpq.trans (hq.compat hwq hcq)), hp.wf hwp, hq.wf hwq⟩

/-- Endpoints of the content of a mutable loan type give an endpoint of it. -/
private theorem rel_mutLoan {Γ : LftCtx} {β : Option BC.LftVar} {p p' : BC.Value}
    (hw : p.WellFormedL D Δb) (hcp : p.Closed) (hp : BC.ExpandRel D Δb (.ext Γ) p p')
    (hβ : BC.LftVar.ClosedIn [] β := by lc_opt) :
    BC.ExpandRel D Δb (.ext Γ) (.mutLoan β p) (.mutLoan β p') := by
  refine Or.inr ⟨.mutLoan rfl rfl hp.layout, BC.ExtLftCtx.noForbidden_ext _ _,
    BC.ExtLftCtx.noForbidden_ext _ _, ⟨hβ, hp.closed hcp⟩, ?_⟩
  rw [BC.Value.WellFormedL.mutLoan_iff]
  exact hp.wf hw

end LayoutTargets

/-- Backward closedness and well-formedness along an alias chain. -/
private theorem aliasRel_wf_back {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {M : BC.ExtSubtypeMode → Prop} {a b : BC.Value}
    (h : Pin.AliasRel D Δ Γ Α M a b) (hw : b.WellFormedL D Δ.toBC) (hc : b.Closed) :
    a.WellFormedL D Δ.toBC ∧ a.Closed := by
  obtain ⟨fs, κs, -, hch⟩ := h
  induction hch using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hw, hc⟩
  | head hstep _ ih =>
      obtain ⟨X, m', -, hab⟩ := hstep
      have hca := (hab.closed_iff hD).mpr ih.2
      exact ⟨(hab.wellFormedL_iff hD hca).mpr ih.1, hca⟩

/-- An alias chain over `ext(Γ₀)` is preserved by conditional simplification of its types. -/
private theorem aliasRel_expandRec {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ₀ : LftCtx} {M : BC.ExtSubtypeMode → Prop} {a b : BC.Value} (s : SymbolId) (c : Bool)
    (h : Pin.AliasRel D Δ (.ext Γ₀) ∅ M a b) (hw : a.WellFormedL D Δ.toBC) (hc : a.Closed) :
    Pin.AliasRel D Δ (.ext Γ₀) ∅ M (a.expandFn s c) (b.expandFn s c) := by
  obtain ⟨fs, κs, hA, hch⟩ := h
  refine ⟨fs, κs, ⟨hA.1, hA.2.1, fun f hf hm => hA.2.2.1 f hf ?_, hA.2.2.2⟩, ?_⟩
  · simp only [Finset.mem_union] at hm ⊢
    rcases hm with (hm | hm) | hm
    · exact Or.inl (Or.inl hm)
    · exact Or.inl (Or.inr (BC.Value.allLifetimes_expand s c _ f hm))
    · exact Or.inr (BC.Value.allLifetimes_expand s c _ f hm)
  · have key : (b.WellFormedL D Δ.toBC ∧ b.Closed) ∧
        Relation.ReflTransGen
          (Pin.StepM D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) fs κs) ∅ M)
          (a.expandFn s c) (b.expandFn s c) := by
      clear hA
      induction hch with
      | refl => exact ⟨⟨hw, hc⟩, .refl⟩
      | tail _ hs ih =>
          obtain ⟨X, m₁, hm, hab⟩ := hs
          obtain ⟨⟨hwx, hcx⟩, hr⟩ := ih
          refine ⟨⟨(hab.wellFormedL_iff hD hcx).mp hwx, (hab.closed_iff hD).mp hcx⟩,
            hr.tail ⟨X, m₁, hm, hab.expandRec hD s c hwx hcx ?_⟩⟩
          refine inter_eq_empty_of_forall (fun γ _ hγ => ?_)
          change γ ∈ (BC.ExtLftCtx.ext Γ₀).consumed at hγ
          simp [BC.ExtLftCtx.ext] at hγ
    exact key.2

/-- A pinned relation over `ext(Γ)` to a well-formed closed target, simplified, reaches every
    endpoint of the simplified target. -/
private theorem pin_rel {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} (s : SymbolId)
    (c : Bool) {Γ : LftCtx} {m : BC.ExtSubtypeMode} {a b b' : BC.Value}
    (h : Pin D Δ (.ext Γ) ∅ m a b) (hwb : b.WellFormedL D Δ.toBC) (hcb : b.Closed)
    (hb' : BC.ExpandRel D Δ.toBC (.ext Γ) (b.expandFn s c) b') :
    Pin D Δ (.ext Γ) ∅ m (a.expandFn s c) b' := by
  have hA : Pin.AliasRel D Δ (.ext Γ) ∅ (Pin.StepMode (.ext Γ) m) a b := Pin.iff.1 h
  have hwa := aliasRel_wf_back hD hA hwb hcb
  have hwe := BC.Value.WellFormedL.expandFn' s c hD hwb hcb
  have hce := BC.Value.ClosedIn.expandFn s c hcb
  have hstep : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (b.expandFn s c) b' :=
    (BC.ExtSubtype.of_layout hD hb'.layout hce (hb'.closed hce) hwe (hb'.wf hwe) ∅ m rfl
      (BC.ExtLftCtx.noForbidden_ext _ _) (BC.ExtLftCtx.noForbidden_ext _ _)).1
  exact Pin.iff.2 (Pin.AliasRel.snoc hD (Pin.StepMode.stable Γ m) Pin.StepMode.self
    (BC.Value.WellFormed.iff_closed_L.mpr ⟨hce, hwe⟩)
    (aliasRel_expandRec hD s c hA hwa.1 hwa.2) hstep)

/-- `pin_rel` for the bounded pinned relation. -/
private theorem pinB_rel {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} (s : SymbolId)
    (c : Bool) {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {a b b' : BC.Value}
    (h : PinB U D Δ (.ext Γ) ∅ m a b) (hwb : b.WellFormedL D Δ.toBC) (hcb : b.Closed)
    (hb' : BC.ExpandRel D Δ.toBC (.ext Γ) (b.expandFn s c) b') :
    PinB U D Δ (.ext Γ) ∅ m (a.expandFn s c) b' := by
  have hwa := aliasRel_wf_back hD h hwb hcb
  have hwe := BC.Value.WellFormedL.expandFn' s c hD hwb hcb
  have hce := BC.Value.ClosedIn.expandFn s c hcb
  have hstep : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (b.expandFn s c) b' :=
    (BC.ExtSubtype.of_layout hD hb'.layout hce (hb'.closed hce) hwe (hb'.wf hwe) ∅ m rfl
      (BC.ExtLftCtx.noForbidden_ext _ _) (BC.ExtLftCtx.noForbidden_ext _ _)).1
  exact Pin.AliasRel.snoc hD (PinB.StepMode.stable U Γ m) (Or.inl rfl)
    (BC.Value.WellFormed.iff_closed_L.mpr ⟨hce, hwe⟩)
    (aliasRel_expandRec hD s c h hwa.1 hwa.2) hstep

/-- Simplification of LLBCα-to-BC bounded shared subtyping, towards every endpoint of the
    simplified target (`BC.ExpandRel`): the BC premises are carried by
    `BC.ExtSubtype.expandRel`, the pinned ones by `pin_rel` / `pinB_rel`. -/
private theorem SharedSubtypeVTB.expand_rel {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (s : SymbolId) (c : Bool) {U : List (Option Lifetime)} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U Γ m v τ) :
    ∀ {Γv : LftCtx}, v.WeakWellFormed D Δ → τ.WellFormedL D Δ.toBC → τ.Closed →
      v.AllValidLifetimes Γv → v.GuardsAgree s c →
      ∀ τ'', BC.ExpandRel D Δ.toBC (.ext Γ) (τ.expandFn s c) τ'' →
        SharedSubtypeVTB D Δ U Γ m (v.expandFn s c) τ'' := by
  induction h with
  | lit hv ht hs =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      simp only [BC.Value.expandFn] at hrel
      rw [hrel.inv_lit]
      simp only [Value.expandFn]
      exact .lit rfl rfl hs
  | var hv ht hc =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      simp only [BC.Value.expandFn] at hrel
      rw [hrel.inv_var]
      simp only [Value.expandFn]
      exact .var rfl rfl hc
  | mutBorrow hv ht hge hp hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .deref) rfl hw hav hg
      rw [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨p'', c'', rfl, hp'', hc''⟩ := hrel.inv_mutBorrow
      simp only [Value.expandFn]
      exact .mutBorrow rfl rfl hge (xrS hD s c hp hτ.2.1 (by lcv_close) hp'' (BC.ExpandRel.self _))
        (ih hwc hτ.2.2 (by lcv_close) hvc hgc c'' hc'')
  | mutBorrowExists hv ht hm hge hge' hcomp hin hss ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .deref) rfl hw hav hg
      have hcs := (hss.closed_iff hD).mpr hτc
      have hws := (hss.wellFormedL_iff hD hcs).mpr hτ
      rw [BC.Value.WellFormedL.mutBorrow_iff] at hws
      have hst := xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel
      simp only [BC.Value.expandFn] at hrel hst
      obtain ⟨p'', c'', rfl, -, -⟩ := hrel.inv_mutBorrow
      simp only [Value.expandFn]
      exact .mutBorrowExists rfl rfl hm hge hge'
        (compat_E hD s c hcomp hws.2.1 (by lcv_close))
        (ih hwc hws.2.2 (by lcv_close) hvc hgc _ (BC.ExpandRel.self _)) hst
  | cyclicMutBorrow hv ht hge hp hpin =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      rw [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨p'', c'', rfl, hp'', hc''⟩ := hrel.inv_mutBorrow
      simp only [Value.expandFn]
      exact .cyclicMutBorrow rfl rfl hge
        (xrS hD s c hp hτ.2.1 (by lcv_close) hp'' (BC.ExpandRel.self _))
        (pin_rel hD s c hpin hτ.2.2 (by lcv_close) hc'')
  | cyclicMutBorrowExists hv ht hm hge hcomp hpin =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      have hτ' := hτ
      rw [BC.Value.WellFormedL.mutBorrow_iff] at hτ'
      have hrel' := hrel
      simp only [BC.Value.expandFn] at hrel'
      obtain ⟨p'', c'', rfl, hp'', -⟩ := hrel'.inv_mutBorrow
      simp only [Value.expandFn]
      exact .cyclicMutBorrowExists rfl rfl hm hge
        (compat_rel hD s c hcomp hτ'.2.1 (by lcv_close) (BC.ExpandRel.self _) hp'')
        (by simpa only [BC.Value.expandFn] using pinB_rel hD s c hpin hτ hτc hrel)
  | deadMutBorrow hv ht hge hp hpin =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      rw [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨p'', c'', rfl, hp'', hc''⟩ := hrel.inv_mutBorrow
      simp only [Value.expandFn]
      exact .deadMutBorrow rfl rfl hge
        (xrS hD s c hp hτ.2.1 (by lcv_close) hp'' (BC.ExpandRel.self _))
        (pin_rel hD s c hpin hτ.2.2 (by lcv_close) hc'')
  | deadMutBorrowExists hv ht hm hge hcomp hpin =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      have hτ' := hτ
      rw [BC.Value.WellFormedL.mutBorrow_iff] at hτ'
      have hrel' := hrel
      simp only [BC.Value.expandFn] at hrel'
      obtain ⟨p'', c'', rfl, hp'', -⟩ := hrel'.inv_mutBorrow
      simp only [Value.expandFn]
      exact .deadMutBorrowExists rfl rfl hm hge
        (compat_rel hD s c hcomp hτ'.2.1 (by lcv_close) (BC.ExpandRel.self _) hp'')
        (by simpa only [BC.Value.expandFn] using pinB_rel hD s c hpin hτ hτc hrel)
  | shrBorrow hv ht hge hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      have hst := xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨x, rfl, -⟩ := hrel.inv_shrBorrow
      simp only [Value.expandFn]
      exact .shrBorrow rfl rfl hge (by simpa only [BC.Value.expandFn] using hst)
  | deadShrBorrow hv ht hge hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      have hst := xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨x, rfl, -⟩ := hrel.inv_shrBorrow
      simp only [Value.expandFn]
      exact .deadShrBorrow rfl rfl hge (by simpa only [BC.Value.expandFn] using hst)
  | mutLoan hv hle hmem hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      simp only [Value.expandFn]
      exact .mutLoan rfl hle (mem_cons_expand s c hmem)
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | mutLoanExists hv hm hle hmem hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      simp only [Value.expandFn]
      exact .mutLoanExists rfl hm hle (mem_cons_expand s c hmem)
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | virtualMutLoan hv hle hmem hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      simp only [Value.expandFn]
      exact .virtualMutLoan rfl hle (mem_cons_expand s c hmem)
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | virtualMutLoanExists hv hm hle hmem hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      simp only [Value.expandFn]
      exact .virtualMutLoanExists rfl hm hle (mem_cons_expand s c hmem)
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | cyclicMutLoan hv hmem hpin =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      simp only [Value.expandFn]
      exact .cyclicMutLoan rfl (mem_cons_expand s c hmem) (by simpa only [BC.Value.expandFn] using pin_rel hD s c hpin hτ hτc hrel)
  | fakeMutLoan hv ht hle hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      rw [BC.Value.WellFormedL.mutLoan_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨x, rfl, hx⟩ := hrel.inv_mutLoan
      simp only [Value.expandFn]
      exact .fakeMutLoan rfl rfl hle (ih hwc hτ (by lcv_close) hvc hgc x hx)
  | fakeMutLoanExists hv ht hm hle hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      rw [BC.Value.WellFormedL.mutLoan_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨x, rfl, hx⟩ := hrel.inv_mutLoan
      simp only [Value.expandFn]
      exact .fakeMutLoanExists rfl rfl hm hle (ih hwc hτ (by lcv_close) hvc hgc x hx)
  | virtualMutLoanSkip hv hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      simp only [Value.expandFn]
      exact .virtualMutLoanSkip rfl (ih hwc hτ hτc hvc hgc τ'' hrel)
  | fakeMutLoanSkip hv hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      simp only [Value.expandFn]
      exact .fakeMutLoanSkip rfl (ih hwc hτ hτc hvc hgc τ'' hrel)
  | shrLoan hv ht hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      rw [BC.Value.WellFormedL.shrLoan_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨x, rfl, hx⟩ := hrel.inv_shrLoan
      simp only [Value.expandFn]
      exact .shrLoan rfl rfl (ih hwc hτ (by lcv_close) hvc hgc x hx)
  | resBorrow hv hle hge hmem hf hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      have hcs := (hss.closed_iff hD).mpr hτc
      have hws := (hss.wellFormedL_iff hD hcs).mpr hτ
      rw [BC.Value.WellFormedL.resBorrow_iff] at hws
      simp only [Value.expandFn]
      exact .resBorrow rfl hle hge (mem_cons_expand s c hmem)
        (xrS hD s c hf hws.2.2 (by lcv_close) (BC.ExpandRel.self _) (BC.ExpandRel.self _))
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | resBorrowExists hv hm hle hge hmem hcomp hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      have hcs := (hss.closed_iff hD).mpr hτc
      have hws := (hss.wellFormedL_iff hD hcs).mpr hτ
      rw [BC.Value.WellFormedL.resBorrow_iff] at hws
      simp only [Value.expandFn]
      exact .resBorrowExists rfl hm hle hge (mem_cons_expand s c hmem)
        (compat_E hD s c hcomp hws.2.2 (by lcv_close))
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | cyclicResBorrow hv ht hge hmem hf hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      rw [BC.Value.WellFormedL.mutBorrow_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨p'', c'', rfl, hp'', hc''⟩ := hrel.inv_mutBorrow
      simp only [Value.expandFn]
      exact .cyclicResBorrow rfl rfl hge (mem_cons_expand s c hmem)
        (xrS hD s c hf hτ.2.1 (by lcv_close) hp'' (BC.ExpandRel.self _))
        (xr hD s c hss hτ.2.2 (by lcv_close) (BC.ExpandRel.self _) hc'')
  | cyclicResBorrowExists hv ht hm hge hmem hcomp hpin =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      have hτ' := hτ
      rw [BC.Value.WellFormedL.mutBorrow_iff] at hτ'
      have hrel' := hrel
      simp only [BC.Value.expandFn] at hrel'
      obtain ⟨p'', c'', rfl, hp'', -⟩ := hrel'.inv_mutBorrow
      simp only [Value.expandFn]
      exact .cyclicResBorrowExists rfl rfl hm hge (mem_cons_expand s c hmem)
        (compat_rel hD s c hcomp hτ'.2.1 (by lcv_close) (BC.ExpandRel.self _) hp'')
        (by simpa only [BC.Value.expandFn] using pinB_rel hD s c hpin hτ hτc hrel)
  | @activatedResBorrow U Γ m v v_b τ τ_p τ'_p τ_f τ'_f α α' β β' hv ht hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      rw [BC.Value.WellFormedL.resBorrow_iff] at hτ
      have hcp : τ'_p.Closed := by lcv_close
      have hcf : τ'_f.Closed := by lcv_close
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨p'', f'', rfl, hp'', hf''⟩ := hrel.inv_resBorrow
      simp only [Value.expandFn]
      refine .activatedResBorrow rfl rfl (ih hwc
        (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) (by lcv_close) hvc
        hgc _ ?_)
      simp only [BC.Value.expandFn]
      exact rel_mutBorrow (compat_E hD s c hτ.1.symm hτ.2.1 hcp)
        (BC.Value.WellFormedL.expandFn' s c hD hτ.2.2 hcf)
        (BC.Value.WellFormedL.expandFn' s c hD hτ.2.1 hcp)
        (BC.Value.ClosedIn.expandFn s c hcf) (BC.Value.ClosedIn.expandFn s c hcp) hf'' hp''
  | activatedResBorrowSkip hv hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      simp only [Value.expandFn]
      exact .activatedResBorrowSkip rfl (ih hwc hτ hτc hvc hgc τ'' hrel)
  | @resBorrowRight U Γ m v τ τ_p τ_f α β ht hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst ht
      rw [BC.Value.WellFormedL.resBorrow_iff] at hτ
      have hcp : τ_p.Closed := by lcv_close
      have hcf : τ_f.Closed := by lcv_close
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨p'', f'', rfl, hp'', hf''⟩ := hrel.inv_resBorrow
      refine .resBorrowRight rfl (ih hw
        (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hτ.1.symm, hτ.2.2, hτ.2.1⟩) (by lcv_close) hav
        hg _ ?_)
      simp only [BC.Value.expandFn]
      exact rel_mutBorrow (compat_E hD s c hτ.1.symm hτ.2.1 hcp)
        (BC.Value.WellFormedL.expandFn' s c hD hτ.2.2 hcf)
        (BC.Value.WellFormedL.expandFn' s c hD hτ.2.1 hcp)
        (BC.Value.ClosedIn.expandFn s c hcf) (BC.Value.ClosedIn.expandFn s c hcp) hf'' hp''
  | resLoan hv hge hle hcomp hin hmem hss ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      have hcs := (hss.closed_iff hD).mpr hτc
      have hws := (hss.wellFormedL_iff hD hcs).mpr hτ
      rw [BC.Value.WellFormedL.resLoan_iff] at hws
      simp only [Value.expandFn]
      exact .resLoan rfl hge hle
        (compat_E hD s c hcomp hws.2.2.1 (by lcv_close))
        (ih hwc hws.2.2.2.1 (by lcv_close) hvc hgc _ (BC.ExpandRel.self _))
        (mem_cons_expand s c hmem)
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | resLoanExists hv hm hρμ hμU hge hle hcomp hin hmem hss ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      have hcs := (hss.closed_iff hD).mpr hτc
      have hws := (hss.wellFormedL_iff hD hcs).mpr hτ
      rw [BC.Value.WellFormedL.resLoan_iff] at hws
      simp only [Value.expandFn]
      exact .resLoanExists rfl hm hρμ hμU hge hle
        (compat_E hD s c hcomp hws.2.2.1 (by lcv_close))
        (ih hwc hws.2.2.2.1 (by lcv_close) hvc hgc _ (BC.ExpandRel.self _))
        (mem_cons_expand s c hmem)
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | cyclicResLoan hv hle hmem hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      simp only [Value.expandFn]
      exact .cyclicResLoan rfl hle (mem_cons_expand s c hmem)
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | cyclicResLoanExists hv hm hle hmem hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      simp only [Value.expandFn]
      exact .cyclicResLoanExists rfl hm hle (mem_cons_expand s c hmem)
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | @activatedResLoan U Γ m v v_l τ τ_p τ'_p τ_c τ'_c τ_f τ'_f α α' β β' ηs hv ht hdead hcomp
      hsc hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      rw [BC.Value.WellFormedL.resLoan_iff] at hτ
      have hcp : τ'_p.Closed := by lcv_close
      have hcc : τ'_c.Closed := by lcv_close
      have hcf : τ'_f.Closed := by lcv_close
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨p'', c'', f'', rfl, hp'', hc'', hf''⟩ := hrel.inv_resLoan
      simp only [Value.expandFn]
      refine .activatedResLoan rfl rfl hdead
        (compat_rel hD s c hcomp hτ.2.2.1 hcp (BC.ExpandRel.self _) hp'')
        (xr hD s c hsc hτ.2.2.2.1 hcc (BC.ExpandRel.self _) hc'')
        (ih hwc (BC.Value.WellFormedL.mutLoan_iff.mpr hτ.2.2.2.2) (by lcv_close) hvc hgc _ ?_)
      simp only [BC.Value.expandFn]
      exact rel_mutLoan (BC.Value.WellFormedL.expandFn' s c hD hτ.2.2.2.2 hcf)
        (BC.Value.ClosedIn.expandFn s c hcf) hf''
  | activatedResLoanSkip hv hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      simp only [Value.expandFn]
      exact .activatedResLoanSkip rfl (ih hwc hτ hτc hvc hgc τ'' hrel)
  | ghost hv hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      simp only [Value.expandFn]
      exact .ghost rfl (ih hwc hτ hτc hvc hgc τ'' hrel)
  | @resLoanDeadRight U Γ m v τ τ_p τ_c τ_f α β ht hdead hpc hcf hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst ht
      rw [BC.Value.WellFormedL.resLoan_iff] at hτ
      have hcp : τ_p.Closed := by lcv_close
      have hcc : τ_c.Closed := by lcv_close
      have hcf' : τ_f.Closed := by lcv_close
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨p'', c'', f'', rfl, hp'', hc'', hf''⟩ := hrel.inv_resLoan
      refine .resLoanDeadRight rfl hdead
        (compat_rel hD s c hpc hτ.2.2.2.1 hcc hp'' hc'')
        (compat_rel hD s c hcf hτ.2.2.2.2 hcf' hc'' hf'')
        (ih hw (BC.Value.WellFormedL.mutLoan_iff.mpr hτ.2.2.2.2) (by lcv_close) hav hg _ ?_)
      simp only [BC.Value.expandFn]
      exact rel_mutLoan (BC.Value.WellFormedL.expandFn' s c hD hτ.2.2.2.2 hcf')
        (BC.Value.ClosedIn.expandFn s c hcf') hf''
  | box hv ht hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .deref) rfl hw hav hg
      rw [BC.Value.WellFormedL.box_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨x, rfl, hx⟩ := hrel.inv_box
      simp only [Value.expandFn]
      exact .box rfl rfl (ih hwc hτ (by lcv_close) hvc hgc x hx)
  | @tuple U Γ m v τ vs τs hv ht hlen hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      rw [BC.Value.WellFormedL.tuple_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨τs'', rfl, hlen'', hτs''⟩ := hrel.inv_tuple
      simp only [List.length_map] at hlen''
      simp only [Value.expandFn]
      refine .tuple rfl rfl (by simp [hlen, hlen'']) (fun i hi => ?_)
      simp only [List.length_map] at hi
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .field i) (w := vs[i])
        (by simp [Value.childAt, hi]) hw hav hg
      have hr := hτs'' i (by omega)
      simp only [List.getElem_map] at hr ⊢
      exact ih i hi hwc (hτ _ (List.getElem_mem _)) (by lcv_close) hvc hgc _ hr
  | fnPtr hv ht hss =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      have hst := xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨xs, y, rfl⟩ := hrel.inv_fnPtr
      simp only [Value.expandFn]
      exact .fnPtr rfl rfl (by simpa only [BC.Value.expandFn] using hst)
  | botBot hv ht hc =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨x, rfl, hx⟩ := hrel.inv_bot
      rename_i v_inner τ₀ τ_b
      cases v_inner with
      | none =>
          simp only [Value.expandFn]
          exact .botBot rfl rfl (hc.trans hx)
      | some w =>
          simp only [Value.expandFn]
          exact .botBot rfl rfl (hc.trans hx)
  | botEnter hv hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .bot) rfl hw hav hg
      simp only [Value.expandFn]
      exact .botEnter rfl (ih hwc hτ hτc hvc hgc τ'' hrel)
  | bot ht hct =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst ht
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨x, rfl, hx⟩ := hrel.inv_bot
      have hct' := hct.expand_left s c hw hg
      unfold CompatType at hct'
      exact .bot rfl (by unfold CompatType; exact hct'.trans hx)
  | shrLoanLeft hv hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .loan) rfl hw hav hg
      simp only [Value.expandFn]
      exact .shrLoanLeft rfl (ih hwc hτ hτc hvc hgc τ'' hrel)
  | mutLoanRight ht hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst ht
      rw [BC.Value.WellFormedL.mutLoan_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨x, rfl, hx⟩ := hrel.inv_mutLoan
      exact .mutLoanRight rfl (ih hw hτ (by lcv_close) hav hg x (rel_ext hx))
  | shrLoanRight ht hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst ht
      rw [BC.Value.WellFormedL.shrLoan_iff] at hτ
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨x, rfl, hx⟩ := hrel.inv_shrLoan
      exact .shrLoanRight rfl (ih hw hτ (by lcv_close) hav hg x hx)
  | existsSubsume hm hin hss ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      have hcs := (hss.closed_iff hD).mpr hτc
      have hws := (hss.wellFormedL_iff hD hcs).mpr hτ
      exact .existsSubsume hm (ih hw hws hcs hav hg _ (BC.ExpandRel.self _))
        (by simpa only [BC.Value.expandFn] using xr hD s c hss hτ hτc (BC.ExpandRel.self _) hrel)
  | lower hm hle hU hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      exact .lower hm hle hU (ih hw hτ hτc hav hg τ'' hrel)
  | @adt U Γ m v τ T T_d n cons αs? τs αs' τs' τf vs ηs hv ht hd hlenα hlenτ hc hn hlenη hηρ hf
      hlen hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht; subst hf
      obtain ⟨⟨T_d', hd', -, -⟩, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hτ
      obtain rfl := hd.unique hd'
      have hcargs : ∀ x ∈ τs', x.Closed := fun x hx => (BC.Values.LC_iff.mp hτc.2) x hx
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨τs'', rfl, hlen'', hτs''⟩ := hrel.inv_adt
      simp only [List.length_map] at hlen''
      have hτs₁ : ∀ j (hj : j < τs''.length) (hj' : j < τs'.length),
          BC.ExpandRel D Δ.toBC (.ext Γ) (τs'[j].expandFn s c) τs''[j] := fun j hj _ => by
        simpa only [List.getElem_map] using hτs'' j hj
      simp only [Value.expandFn]
      refine .adt rfl rfl hd hlenα (τs' := τs'') ?_ (fun j hj => ?_) hn hlenη hηρ rfl ?_
        (fun k hk hk' => ?_)
      · cases cons with
        | true => simp only [↓reduceIte]; omega
        | false => simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]; omega
      · have hj₀ : j < τs.length := by
          cases cons with
          | true => simpa only [↓reduceIte] using hj
          | false => simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using hj
        have hj₁ : j < τs'.length := by omega
        have hwj := hargs _ (List.getElem_mem hj₁)
        have hclj := hcargs _ (List.getElem_mem hj₁)
        cases cons with
        | true =>
            simp only [↓reduceIte]
            exact (hc j hj₀).trans
              (BC.ExpandRel.compat_self s c (hτs₁ j (by omega) hj₁) hwj hclj hD)
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_map]
            exact compat_rel hD s c (hc j hj₀) hwj hclj (BC.ExpandRel.self _)
              (hτs₁ j (by omega) hj₁)
      · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlen
      · simp only [List.length_map] at hk
        have hkf : k < (T_d.fieldTypes n αs' τs' (ηs.map some)).length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'
        obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .field k) (w := vs[k])
          (by simp [Value.childAt, hk]) hw hav hg
        have hrk := BC.ExpandRel.fieldTypes (Γ := .ext Γ) (gs := s) (gb := c) hD hd hn hτ hcargs
          (τs₁ := τs'') (by simpa using hlen'') hτs₁
          (fun _ _ => BC.ExtLftCtx.noForbidden_ext _ _) (Γk := .ext Γ) subset_rfl
          (fun _ _ => by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
          (fun _ _ => by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) k hkf hk'
        simp only [List.getElem_map]
        exact ih k hk hkf hwc (BC.TypeDecl.fieldTypes_wellFormedL hD hd hτ k hkf)
          (BC.TypeDecl.fieldTypes_getElem_closed hD hd (BC.Values.LC_iff.mpr hcargs) k hkf)
          hvc hgc _ hrk
  | @adtView U Γ m v τ ρ T T_d n cons αs? τs αs' τs' τf vs ηs hv ht hm hd hlenα hlenτ hc hn hf
      hlen hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht; subst hf
      obtain ⟨⟨T_d', hd', -, -⟩, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hτ
      obtain rfl := hd.unique hd'
      have hcargs : ∀ x ∈ τs', x.Closed := fun x hx => (BC.Values.LC_iff.mp hτc.2) x hx
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨τs'', rfl, hlen'', hτs''⟩ := hrel.inv_adt
      simp only [List.length_map] at hlen''
      have hτs₁ : ∀ j (hj : j < τs''.length) (hj' : j < τs'.length),
          BC.ExpandRel D Δ.toBC (.ext Γ) (τs'[j].expandFn s c) τs''[j] := fun j hj _ => by
        simpa only [List.getElem_map] using hτs'' j hj
      simp only [Value.expandFn]
      refine .adtView rfl rfl hm hd hlenα (τs' := τs'') ?_ (fun j hj => ?_) hn rfl ?_
        (fun k hk hk' => ?_)
      · cases cons with
        | true => simp only [↓reduceIte]; omega
        | false => simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]; omega
      · have hj₀ : j < τs.length := by
          cases cons with
          | true => simpa only [↓reduceIte] using hj
          | false => simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using hj
        have hj₁ : j < τs'.length := by omega
        have hwj := hargs _ (List.getElem_mem hj₁)
        have hclj := hcargs _ (List.getElem_mem hj₁)
        cases cons with
        | true =>
            simp only [↓reduceIte]
            exact (hc j hj₀).trans
              (BC.ExpandRel.compat_self s c (hτs₁ j (by omega) hj₁) hwj hclj hD)
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_map]
            exact compat_rel hD s c (hc j hj₀) hwj hclj (BC.ExpandRel.self _)
              (hτs₁ j (by omega) hj₁)
      · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlen
      · simp only [List.length_map] at hk
        have hkf : k < (T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ)).length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'
        obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .field k) (w := vs[k])
          (by simp [Value.childAt, hk]) hw hav hg
        have hrk := BC.ExpandRel.fieldTypes (Γ := .ext Γ) (gs := s) (gb := c) hD hd hn hτ hcargs
          (τs₁ := τs'') (by simpa using hlen'') hτs₁
          (fun _ _ => BC.ExtLftCtx.noForbidden_ext _ _) (Γk := .ext Γ) subset_rfl
          (fun _ _ => by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
          (fun _ _ => by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) k hkf hk'
        simp only [List.getElem_map]
        exact ih k hk hkf hwc (BC.TypeDecl.fieldTypes_wellFormedL hD hd hτ k hkf)
          (BC.TypeDecl.fieldTypes_getElem_closed hD hd (BC.Values.LC_iff.mpr hcargs) k hkf)
          hvc hgc _ hrk
  | @cons U Γ m v τ T n cons αs? τs τs' vs ηs μs hv ht hlenτ hc hlen hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      have hτw := BC.Value.WellFormedL.cons_iff.mp hτ
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hτc
      simp only [BC.Value.expandFn] at hrel
      obtain ⟨ts'', μs'', rfl, ⟨hlent, hts⟩, hlenμ, hμs⟩ := hrel.inv_cons
      simp only [List.length_map] at hlenμ
      simp only [Value.expandFn]
      refine .cons rfl rfl ?_ (fun j hj => ?_) ?_ (fun k hk => ?_)
      · cases cons with
        | true => simp only [↓reduceIte]; omega
        | false => simp only [Bool.false_eq_true, ↓reduceIte, List.length_map]; omega
      · have hj₀ : j < τs.length := by
          cases cons with
          | true => simpa only [↓reduceIte] using hj
          | false => simpa only [Bool.false_eq_true, ↓reduceIte, List.length_map] using hj
        have hj₁ : j < τs'.length := by omega
        have hcj := (hc j hj₀).trans (hts j (by omega))
        cases cons with
        | true =>
            simp only [↓reduceIte]
            exact hcj
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_map]
            have hwj := hτw.1 _ (List.getElem_mem hj₁)
            have hclj := hτc.1 _ (List.getElem_mem hj₁)
            have hca := ((hc j hj₀).closed_iff hD).mpr hclj
            have hwa := (BC.Compat.wellFormedL_iff hD (hc j hj₀) hca).mpr hwj
            exact (BC.Value.compat_expandRec s c _ hwa hca.toLCv).trans hcj
      · simp only [List.length_map]; omega
      · simp only [List.length_map] at hk
        have hk₁ : k < μs.length := by omega
        obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .field k) (w := vs[k])
          (by simp [Value.childAt, hk]) hw hav hg
        have hr := hμs k (by omega)
        simp only [List.getElem_map] at hr ⊢
        exact ih k hk hwc (hτw.2.2 _ (List.getElem_mem hk₁)) (hτc.2 _ (List.getElem_mem hk₁))
          hvc hgc _ hr
  | symbolicElim hv ht hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      simp only [BC.Value.expandFn] at hrel
      rw [hrel.inv_lit]
      simp only [Value.expandFn]
      exact .symbolicElim rfl rfl hin
  | symbolicSubtype hv ht hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      simp only [BC.Value.expandFn] at hrel
      rw [hrel.inv_symbolic]
      simp only [Value.expandFn]
      exact .symbolicSubtype rfl rfl hin
  | ifThenElseTrue hv ht hin hpin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      rename_i w τ_i_0 τ₀ τ'₀ τ'₁ s'
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .ifThenElse) rfl hw hav hg
      rw [BC.Value.WellFormedL.ifThenElse_iff] at hτ
      by_cases hs : s = s'
      · subst s'
        have hb : true = c := hg (.base rfl rfl)
        subst hb
        simp only [BC.Value.expandFn, ↓reduceIte] at hrel
        simp only [Value.expandFn, ↓reduceIte]
        exact ih hwc hτ.2.1 (by lcv_close) hvc hgc τ'' hrel
      · simp only [BC.Value.expandFn, hs, ↓reduceIte] at hrel
        obtain ⟨x₀, x₁, rfl, hx₀, hx₁⟩ := hrel.inv_ifThenElse
        simp only [Value.expandFn, hs, ↓reduceIte]
        exact .ifThenElseTrue rfl rfl (ih hwc hτ.2.1 (by lcv_close) hvc hgc x₀ hx₀)
          (pinB_rel hD s c hpin hτ.2.2 (by lcv_close) hx₁)
  | ifThenElseFalse hv ht hpin hin ih =>
      intro Γv hw hτ hτc hav hg τ'' hrel
      subst hv; subst ht
      rename_i w τ_i_0 τ₀ τ'₀ τ'₁ s'
      obtain ⟨hwc, hvc, hgc⟩ := Value.expand_child (e := .ifThenElse) rfl hw hav hg
      rw [BC.Value.WellFormedL.ifThenElse_iff] at hτ
      by_cases hs : s = s'
      · subst s'
        have hb : false = c := hg (.base rfl rfl)
        subst hb
        simp only [BC.Value.expandFn, ↓reduceIte, Bool.false_eq_true] at hrel
        simp only [Value.expandFn, ↓reduceIte]
        exact ih hwc hτ.2.2 (by lcv_close) hvc hgc τ'' hrel
      · simp only [BC.Value.expandFn, hs, ↓reduceIte] at hrel
        obtain ⟨x₀, x₁, rfl, hx₀, hx₁⟩ := hrel.inv_ifThenElse
        simp only [Value.expandFn, hs, ↓reduceIte]
        exact .ifThenElseFalse rfl rfl (pinB_rel hD s c hpin hτ.2.1 (by lcv_close) hx₀)
          (ih hwc hτ.2.2 (by lcv_close) hvc hgc x₁ hx₁)

/-- **Simplification preserves bounded LLBCα-to-BC shared subtyping** from well-formed
    values with valid lifetimes whose conditionals on the guard select the
    simplified branch. -/
theorem SharedSubtypeVTB.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (s : SymbolId) (c : Bool) {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U Γ m v τ) {Γwf : LftCtx} {Αwf : BC.LftSet} {allowDead : Bool}
    {Γv : LftCtx} (hw : v.WellFormed D Δ Γwf Αwf allowDead) (hτ : τ.WellFormedL D Δ.toBC)
    (hav : v.AllValidLifetimes Γv) (hg : v.GuardsAgree s c) :
    SharedSubtypeVTB D Δ U Γ m (v.expandFn s c) (τ.expandFn s c) :=
  SharedSubtypeVTB.expand_rel hD s c h (hw.weak hD) hτ (h.toVT.closed hD hw) hav hg _
    (BC.ExpandRel.self _)

end BorrowCheck.LLBCA

end
