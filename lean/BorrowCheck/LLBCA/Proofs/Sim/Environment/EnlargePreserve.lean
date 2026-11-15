module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.ExpandTyping

@[expose] public section

/-! # `Γ ⊢ Ω ≈_cyclic Ω'` preserves the simulation invariant

A direct enlargement step only rewrites the set `Α_c` stored in both halves of
one cyclic pair. This module transports the predicates the simulation invariant
is made of along environments that are equal up to stored cyclic sets
(`Value.eraseCyclicSets`), and proves that a step whose new members are covered
at the pair's anchor preserves `Env.WellFormedAndLive` and `Env.SimInvariant`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLe LftDead)

/-! ### Inverting erasure on the remaining constructors -/

theorem Value.eq_lit_of_eraseCyclicSets {v : Value} {q : Option (SymbolId × Bool)}
    {l : Literal} (h : v.eraseCyclicSets = .lit q l) : v = .lit q l := by
  match v, h with
  | .lit .., h => simpa only [Value.eraseCyclicSets] using h
  | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_fnPtr_of_eraseCyclicSets {v : Value} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : v.eraseCyclicSets = .fnPtr f τs τ_fn τ_fn_0) : v = .fnPtr f τs τ_fn τ_fn_0 := by
  cases v with
  | fnPtr => simpa only [Value.eraseCyclicSets] using h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.eraseCyclicSets] at h
      | some w => simp [Value.eraseCyclicSets] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | ifThenElse | adt | deadMutBorrow
  | deadShrBorrow => simp [Value.eraseCyclicSets] at h

theorem Value.eq_mutLoan_of_eraseCyclicSets {v : Value} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.eraseCyclicSets = .mutLoan vis ℓ α₀ α τ_f τs) :
    v = .mutLoan vis ℓ α₀ α τ_f τs := by
  match v, h with
  | .mutLoan .., h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_resBorrow_of_eraseCyclicSets {v : Value} {res : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.eraseCyclicSets = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) :
    v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f := by
  match v, h with
  | .resBorrow .., h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_deadMutBorrow_of_eraseCyclicSets {v : Value} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} (h : v.eraseCyclicSets = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c) :
    v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c := by
  match v, h with
  | .deadMutBorrow _ _ _ _ _, h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h
  | .deadShrBorrow _ _ _, h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_deadShrBorrow_of_eraseCyclicSets {v : Value} {α : Option Lifetime}
    {τ₀ τ : BC.Value} (h : v.eraseCyclicSets = .deadShrBorrow α τ₀ τ) :
    v = .deadShrBorrow α τ₀ τ := by
  match v, h with
  | .deadShrBorrow _ _ _, h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _, h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_botNone_of_eraseCyclicSets {v : Value} {τ : BC.Value}
    (h : v.eraseCyclicSets = .bot none τ) : v = .bot none τ := by
  match v, h with
  | .bot none _, h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h
  | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_botOpt_of_eraseCyclicSets {v : Value} {τ : BC.Value} {c : Option Value}
    (h : v.eraseCyclicSets = (Value.bot c τ).eraseCyclicSets) : ∃ c', v = .bot c' τ := by
  cases c with
  | none => exact ⟨none, Value.eq_botNone_of_eraseCyclicSets h⟩
  | some c =>
      obtain ⟨u, rfl, -⟩ := Value.eq_bot_of_eraseCyclicSets h
      exact ⟨some u, rfl⟩

/-- Lists equal up to erasure have the same length and pointwise equal erasures. -/
theorem Values.eraseCyclicSets_eq_getElem {us vs : List Value}
    (h : Values.eraseCyclicSets us = Values.eraseCyclicSets vs) :
    us.length = vs.length ∧
      ∀ i (hi : i < us.length) (hi' : i < vs.length),
        us[i].eraseCyclicSets = vs[i].eraseCyclicSets := by
  rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at h
  have hlen : us.length = vs.length := by
    simpa using congrArg List.length h
  refine ⟨hlen, fun i hi hi' => ?_⟩
  have := congrArg (fun l => l[i]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi'] using this

theorem Value.toBC_eq_of_eraseCyclicSets {u v : Value}
    (h : u.eraseCyclicSets = v.eraseCyclicSets) : u.toBC = v.toBC := by
  rw [← Value.toBC_eraseCyclicSets u, h, Value.toBC_eraseCyclicSets]

/-- Erasing the stored cyclic sets keeps the hidden lists. -/
theorem Value.hiddenLists_eraseCyclicSets (v : Value) :
    v.eraseCyclicSets.hiddenLists = v.hiddenLists := by
  apply Value.hiddenLists_congr
  intro η
  constructor
  · rintro ⟨Pi, T, n, c, a, t, u, ηs, p, hr, hη⟩
    obtain ⟨r', hr', he⟩ := Read.of_eraseCyclicSets hr
    cases r' with
    | adt T' n' c' a' t' u' ηs' p' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at he
        obtain ⟨-, -, -, -, -, -, rfl, -⟩ := he
        exact ⟨Pi, _, _, _, _, _, _, _, _, hr', hη⟩
    | bot ov τ =>
        cases ov with
        | none => simp [Value.eraseCyclicSets] at he
        | some w => simp [Value.eraseCyclicSets] at he
    | _ => simp [Value.eraseCyclicSets] at he
  · rintro ⟨Pi, T, n, c, a, t, u, ηs, p, hr, hη⟩
    exact ⟨Pi, _, _, _, _, _, _, _, _,
      by simpa only [Value.eraseCyclicSets] using hr.eraseCyclicSets, hη⟩

/-! ### Lifetimes of the stored cyclic sets -/

/-- Every lifetime stored in a cyclic set of `v` lies in `L`. Proof-only. -/
def Value.CyclicSetsIn (L : Finset Lifetime) (v : Value) : Prop :=
  ∀ (P : PathElems) (r : Value) (A : BC.LftSet), Read v P r → r.cyclicSet? = some A →
    ∀ γ, some γ ∈ A → γ ∈ L

theorem Value.CyclicSetsIn.child {L : Finset Lifetime} {v c : Value} {e : PathElem}
    (h : Value.CyclicSetsIn L v) (hc : v.childAt e = some c) : Value.CyclicSetsIn L c :=
  fun P r A hr hA => h (e :: P) r A (Read.cons_iff.mpr ⟨c, hc, hr⟩) hA

theorem Value.CyclicSetsIn.root {L : Finset Lifetime} {v : Value} {A : BC.LftSet}
    (h : Value.CyclicSetsIn L v) (hA : v.cyclicSet? = some A) :
    lftSetLifetimes A ⊆ L := by
  intro γ hγ
  obtain ⟨o, ho, hγo⟩ := Finset.mem_biUnion.mp hγ
  cases o with
  | none => simp [optionalLifetimeSet] at hγo
  | some a =>
      simp only [optionalLifetimeSet, Finset.mem_singleton] at hγo
      subst hγo
      exact h [] v A (Read.base rfl rfl) hA γ ho

/-- Valid stored lifetimes are live, so the stored cyclic sets lie in the live set. -/
theorem Value.CyclicSetsIn.of_allValid {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : Value.CyclicSetsIn Γ.live v := by
  intro P r A hr hA γ hγ
  have hv := h.read hr
  cases r with
  | cyclicMutLoan _ _ Α_c _ _ _ =>
      simp only [Value.cyclicSet?, Option.some.injEq] at hA
      subst hA
      exact hv.2.1 _ hγ
  | cyclicMutBorrow _ Α_c _ _ _ _ _ _ =>
      simp only [Value.cyclicSet?, Option.some.injEq] at hA
      subst hA
      exact hv.2.1 _ hγ
  | cyclicResLoan _ _ Α_c _ _ _ _ _ =>
      simp only [Value.cyclicSet?, Option.some.injEq] at hA
      subst hA
      exact hv.2.2.1 _ hγ
  | cyclicResBorrow _ Α_c _ _ _ _ _ _ =>
      simp only [Value.cyclicSet?, Option.some.injEq] at hA
      subst hA
      exact hv.2.2.1 _ hγ
  | _ => simp [Value.cyclicSet?] at hA

mutual
/-- Erasing the stored cyclic sets removes lifetimes only. -/
theorem Value.allLifetimes_eraseCyclicSets_subset :
    ∀ v : Value, v.eraseCyclicSets.allLifetimes ⊆ v.allLifetimes
  | .lit .. => le_rfl
  | .fnPtr .. => le_rfl
  | .var _ c => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      exact Value.allLifetimes_eraseCyclicSets_subset c
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Values.eraseCyclicSets_eq_map]
      exact Values.allLifetimes_eraseCyclicSets_subset vs
  | .mutLoan .. => le_rfl
  | .mutBorrow _ _ _ _ _ c => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      exact Value.allLifetimes_eraseCyclicSets_subset c
  | .deadMutBorrow .. => le_rfl
  | .cyclicMutLoan .. => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      simp [lftSetLifetimes]
  | .cyclicMutBorrow _ _ _ _ _ _ _ c => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      · simp [lftSetLifetimes]
      · exact Value.allLifetimes_eraseCyclicSets_subset c
  | .virtualMutLoan _ _ c _ _ => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      exact Value.allLifetimes_eraseCyclicSets_subset c
  | .fakeMutLoan _ c => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      exact Value.allLifetimes_eraseCyclicSets_subset c
  | .shrLoan _ _ _ c => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      exact Value.allLifetimes_eraseCyclicSets_subset c
  | .shrBorrow .. => le_rfl
  | .deadShrBorrow .. => le_rfl
  | .resBorrow .. => le_rfl
  | .activatedResBorrow _ _ _ _ c => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      exact Value.allLifetimes_eraseCyclicSets_subset c
  | .cyclicResBorrow .. => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      simp [lftSetLifetimes]
  | .resLoan _ _ _ _ _ c _ _ _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      exact Value.allLifetimes_eraseCyclicSets_subset c
  | .activatedResLoan _ _ _ _ _ c => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      exact Value.allLifetimes_eraseCyclicSets_subset c
  | .cyclicResLoan _ _ _ _ _ _ _ c => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      · simp [lftSetLifetimes]
      · exact Value.allLifetimes_eraseCyclicSets_subset c
  | .box c => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      exact Value.allLifetimes_eraseCyclicSets_subset c
  | .adt _ _ _ _ _ vs _ _ => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Values.eraseCyclicSets_eq_map]
      gcongr
      exact Values.allLifetimes_eraseCyclicSets_subset vs
  | .bot none _ => le_rfl
  | .bot (some c) _ => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      exact Value.allLifetimes_eraseCyclicSets_subset c
  | .ifThenElse _ _ c _ _ => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      gcongr
      exact Value.allLifetimes_eraseCyclicSets_subset c

/-- The list companion of `Value.allLifetimes_eraseCyclicSets_subset`. -/
theorem Values.allLifetimes_eraseCyclicSets_subset :
    ∀ vs : List Value,
      (vs.map Value.eraseCyclicSets).foldl (fun acc (v : Value) => acc ∪ v.allLifetimes) ∅ ⊆
        vs.foldl (fun acc (v : Value) => acc ∪ v.allLifetimes) ∅
  | [] => le_rfl
  | v :: vs => by
      rw [List.map_cons, foldl_union_cons, foldl_union_cons]
      exact Finset.union_subset_union (Value.allLifetimes_eraseCyclicSets_subset v)
        (Values.allLifetimes_eraseCyclicSets_subset vs)
end

mutual
/-- The lifetimes that erasing the stored cyclic sets removes lie in those sets. -/
theorem Value.allLifetimes_subset_eraseCyclicSets {L : Finset Lifetime} :
    ∀ v : Value, Value.CyclicSetsIn L v →
      v.allLifetimes ⊆ v.eraseCyclicSets.allLifetimes ∪ L
  | .lit .., _ => Finset.subset_union_left
  | .fnPtr .., _ => Finset.subset_union_left
  | .var _ c, h => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      exact Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .var) rfl)
  | .tuple vs, h => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Values.eraseCyclicSets_eq_map]
      refine Values.allLifetimes_subset_eraseCyclicSets vs fun v hv => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      exact h.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
  | .mutLoan .., _ => Finset.subset_union_left
  | .mutBorrow _ _ _ _ _ c, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .deref) rfl)
      intro x hx
      have hc := @ih x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Finset.mem_union] at hx hc ⊢
      tauto
  | .deadMutBorrow .., _ => Finset.subset_union_left
  | .cyclicMutLoan _ _ A _ _ _, h => by
      have hA := @(h.root (A := A) rfl)
      intro x hx
      have hc := @hA x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, lftSetLifetimes,
        Finset.biUnion_empty, Finset.mem_union] at hx hc ⊢
      tauto
  | .cyclicMutBorrow _ A _ _ _ _ _ c, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .cycle) rfl)
      have hA := @(h.root (A := A) rfl)
      intro x hx
      have hc := @ih x
      have hc' := @hA x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, lftSetLifetimes,
        Finset.biUnion_empty, Finset.mem_union] at hx hc hc' ⊢
      tauto
  | .virtualMutLoan _ _ c _ _, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .loan) rfl)
      intro x hx
      have hc := @ih x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Finset.mem_union] at hx hc ⊢
      tauto
  | .fakeMutLoan _ c, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .loan) rfl)
      intro x hx
      have hc := @ih x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Finset.mem_union] at hx hc ⊢
      tauto
  | .shrLoan _ _ _ c, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .loan) rfl)
      intro x hx
      have hc := @ih x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Finset.mem_union] at hx hc ⊢
      tauto
  | .shrBorrow .., _ => Finset.subset_union_left
  | .deadShrBorrow .., _ => Finset.subset_union_left
  | .resBorrow .., _ => Finset.subset_union_left
  | .activatedResBorrow _ _ _ _ c, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .loan) rfl)
      intro x hx
      have hc := @ih x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Finset.mem_union] at hx hc ⊢
      tauto
  | .cyclicResBorrow _ A _ _ _ _ _ _, h => by
      have hA := @(h.root (A := A) rfl)
      intro x hx
      have hc := @hA x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, lftSetLifetimes,
        Finset.biUnion_empty, Finset.mem_union] at hx hc ⊢
      tauto
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .loan) rfl)
      intro x hx
      have hc := @ih x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Finset.mem_union] at hx hc ⊢
      tauto
  | .activatedResLoan _ _ _ _ _ c, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .loan) rfl)
      intro x hx
      have hc := @ih x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Finset.mem_union] at hx hc ⊢
      tauto
  | .cyclicResLoan _ _ A _ _ _ _ c, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .loan) rfl)
      have hA := @(h.root (A := A) rfl)
      intro x hx
      have hc := @ih x
      have hc' := @hA x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, lftSetLifetimes,
        Finset.biUnion_empty, Finset.mem_union] at hx hc hc' ⊢
      tauto
  | .box c, h => by
      simp only [Value.eraseCyclicSets, Value.allLifetimes]
      exact Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .deref) rfl)
  | .adt _ _ _ _ _ vs _ _, h => by
      have ih := Values.allLifetimes_subset_eraseCyclicSets vs fun v hv => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
        exact h.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
      intro x hx
      have hc := @ih x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Values.eraseCyclicSets_eq_map,
        Finset.mem_union] at hx hc ⊢
      tauto
  | .bot none _, _ => Finset.subset_union_left
  | .bot (some c) _, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .bot) rfl)
      intro x hx
      have hc := @ih x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Finset.mem_union] at hx hc ⊢
      tauto
  | .ifThenElse _ _ c _ _, h => by
      have ih := Value.allLifetimes_subset_eraseCyclicSets c (h.child (e := .ifThenElse) rfl)
      intro x hx
      have hc := @ih x
      simp only [Value.eraseCyclicSets, Value.allLifetimes, Finset.mem_union] at hx hc ⊢
      tauto

/-- The list companion of `Value.allLifetimes_subset_eraseCyclicSets`. -/
theorem Values.allLifetimes_subset_eraseCyclicSets {L : Finset Lifetime} :
    ∀ vs : List Value, (∀ v ∈ vs, Value.CyclicSetsIn L v) →
      vs.foldl (fun acc (v : Value) => acc ∪ v.allLifetimes) ∅ ⊆
        (vs.map Value.eraseCyclicSets).foldl (fun acc (v : Value) => acc ∪ v.allLifetimes) ∅ ∪ L
  | [], _ => Finset.subset_union_left
  | v :: vs, h => by
      have h₁ := Value.allLifetimes_subset_eraseCyclicSets v (h v List.mem_cons_self)
      have h₂ := Values.allLifetimes_subset_eraseCyclicSets vs
        fun w hw => h w (List.mem_cons_of_mem _ hw)
      rw [List.map_cons, foldl_union_cons, foldl_union_cons]
      intro x hx
      have hc := @h₁ x
      have hc' := @h₂ x
      simp only [Finset.mem_union] at hx hc hc' ⊢
      tauto
end

mutual
/-- `vis_lfts` ignores the stored cyclic sets. -/
theorem Value.visLifetimes_eraseCyclicSets :
    ∀ v : Value, v.eraseCyclicSets.visLifetimes = v.visLifetimes
  | .lit .. => by simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .fnPtr .. => by simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .var .. => by simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.visLifetimes, Values.eraseCyclicSets_eq_map]
      exact Values.visLifetimes_eraseCyclicSets vs
  | .mutLoan .. => by simp only [Value.eraseCyclicSets]
  | .mutBorrow _ _ _ _ _ c => by
      simp only [Value.eraseCyclicSets, Value.visLifetimes, Value.visLifetimes_eraseCyclicSets c]
  | .deadMutBorrow .. => by simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .cyclicMutLoan vis _ _ _ _ _ => by
      cases vis with
      | false => simp only [Value.eraseCyclicSets, Value.visLifetimes]
      | true => simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .cyclicMutBorrow .. => by simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .virtualMutLoan .. => by simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .fakeMutLoan _ c => by
      simp only [Value.eraseCyclicSets, Value.visLifetimes, Value.visLifetimes_eraseCyclicSets c]
  | .shrLoan vis _ _ c => by
      cases vis with
      | false =>
          simp only [Value.eraseCyclicSets, Value.visLifetimes,
            Value.visLifetimes_eraseCyclicSets c]
      | true =>
          simp only [Value.eraseCyclicSets, Value.visLifetimes,
            Value.visLifetimes_eraseCyclicSets c]
  | .shrBorrow .. => by simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .deadShrBorrow .. => by simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .resBorrow .. => by simp only [Value.eraseCyclicSets]
  | .activatedResBorrow _ _ _ _ c => by
      simp only [Value.eraseCyclicSets, Value.visLifetimes, Value.visLifetimes_eraseCyclicSets c]
  | .cyclicResBorrow .. => by simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .resLoan res _ _ _ _ c vis _ _ _ _ => by
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.eraseCyclicSets, Value.visLifetimes]
          | true => simp only [Value.eraseCyclicSets, Value.visLifetimes]
      | true =>
          simp only [Value.eraseCyclicSets, Value.visLifetimes,
            Value.visLifetimes_eraseCyclicSets c]
  | .activatedResLoan _ _ _ _ _ c => by
      simp only [Value.eraseCyclicSets, Value.visLifetimes, Value.visLifetimes_eraseCyclicSets c]
  | .cyclicResLoan vis _ _ _ _ _ _ _ => by
      cases vis with
      | false => simp only [Value.eraseCyclicSets, Value.visLifetimes]
      | true => simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .box c => by
      simp only [Value.eraseCyclicSets, Value.visLifetimes, Value.visLifetimes_eraseCyclicSets c]
  | .adt _ _ cons αs? _ vs _ _ => by
      cases cons with
      | true =>
          simp only [Value.eraseCyclicSets, Value.visLifetimes, Values.eraseCyclicSets_eq_map]
          exact Values.visLifetimes_eraseCyclicSets vs
      | false =>
          cases αs? with
          | none => simp only [Value.eraseCyclicSets, Value.visLifetimes]
          | some _ => simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .bot none _ => rfl
  | .bot (some _) _ => by simp only [Value.eraseCyclicSets, Value.visLifetimes]
  | .ifThenElse _ _ c _ _ => by
      simp only [Value.eraseCyclicSets, Value.visLifetimes, Value.visLifetimes_eraseCyclicSets c]

/-- The list companion of `Value.visLifetimes_eraseCyclicSets`. -/
theorem Values.visLifetimes_eraseCyclicSets :
    ∀ vs : List Value,
      (vs.map Value.eraseCyclicSets).foldl (fun acc (v : Value) => acc ∪ v.visLifetimes) ∅ =
        vs.foldl (fun acc (v : Value) => acc ∪ v.visLifetimes) ∅
  | [] => rfl
  | v :: vs => by
      rw [List.map_cons, foldl_union_cons, foldl_union_cons, Value.visLifetimes_eraseCyclicSets v,
        Values.visLifetimes_eraseCyclicSets vs]
end

/-- Ghost views ignore the stored cyclic sets. -/
theorem GhostView.of_eraseCyclicSets {D : BC.DeclCtx} {c : Value} {κ : BC.Value}
    (h : GhostView D c κ) :
    ∀ {u : Value}, u.eraseCyclicSets = c.eraseCyclicSets → GhostView D u κ := by
  induction h with
  | refl ht =>
      intro u hu
      subst ht
      exact .refl (Value.toBC_eq_of_eraseCyclicSets hu).symm
  | box hs ht _ ih =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨w, rfl, hw⟩ := Value.eq_box_of_eraseCyclicSets hu
      exact .box rfl ht (ih hw)
  | deadMutBorrow hs ht hc =>
      intro u hu
      subst hs
      obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using hu)
      exact .deadMutBorrow rfl ht hc
  | cyclicMutBorrow hs ht hc =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨A', w', rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hu
      exact .cyclicMutBorrow rfl ht hc
  | activatedResLoan hs ht hc =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨w, rfl, -⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets hu
      exact .activatedResLoan rfl ht hc
  | ifThenElseTrue hs ht _ hc ih =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨w, rfl, hw⟩ := Value.eq_ifThenElse_of_eraseCyclicSets hu
      exact .ifThenElseTrue rfl ht (ih hw) hc
  | ifThenElseFalse hs ht _ hc ih =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨w, rfl, hw⟩ := Value.eq_ifThenElse_of_eraseCyclicSets hu
      exact .ifThenElseFalse rfl ht (ih hw) hc
  | mutBorrow hs ht _ ih =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨w, rfl, hw⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hu
      exact .mutBorrow rfl ht (ih hw)
  | resLoan hs ht _ ih =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨w, rfl, hw⟩ := Value.eq_resLoan_of_eraseCyclicSets hu
      exact .resLoan rfl ht (ih hw)
  | fakeMutLoan hs ht _ ih =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨w, rfl, hw⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets hu
      exact .fakeMutLoan rfl ht (ih hw)
  | shrLoan hs ht _ ih =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨w, rfl, hw⟩ := Value.eq_shrLoan_of_eraseCyclicSets hu
      exact .shrLoan rfl ht (ih hw)
  | shrLoanHidden hs ht _ ih =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨w, rfl, hw⟩ := Value.eq_shrLoan_of_eraseCyclicSets hu
      exact .shrLoanHidden rfl ht (ih hw)
  | @tuple source target vs τs hs ht hlen _ ih =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets hu
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .tuple rfl ht (hlen'.trans hlen) fun i hi =>
        ih i (by omega) (hget i hi (by omega))
  | @adt source target T n αs? τs υs ηs τ_h_0? κs hs ht hlen _ ih =>
      intro u hu
      subst hs
      simp only [Value.eraseCyclicSets] at hu
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets hu
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adt rfl ht (hlen'.trans hlen) fun k hk =>
        ih k (by omega) (hget k hk (by omega))

/-- `local_vis` ignores the stored cyclic sets. -/
theorem Value.LocalVis.of_eraseCyclicSets {H : Finset Lifetime} {c u : Value}
    (h : Value.LocalVis H c) (hu : u.eraseCyclicSets = c.eraseCyclicSets) :
    Value.LocalVis H u := by
  intro η hη Pi w T n cons αs? τs υs ηs τ_h_0? hr hm hw
  have hr₁ := hr.eraseCyclicSets
  rw [hu] at hr₁
  obtain ⟨r', hr', hre⟩ := Read.of_eraseCyclicSets hr₁
  cases r' with
  | adt T' n' cons' αs'? τs' υs' ηs' τ'_h_0? =>
      simp only [Value.eraseCyclicSets, Value.adt.injEq] at hre
      obtain ⟨-, -, -, -, -, -, rfl, -⟩ := hre
      obtain ⟨w', hw'⟩ := read_write_exists hr' (.tuple [])
      have hww : w.eraseCyclicSets = w'.eraseCyclicSets := by
        have e₁ := hw.eraseCyclicSets
        rw [hu] at e₁
        exact Write.det e₁ hw'.eraseCyclicSets
      intro hvis
      refine h η hη Pi w' T' n' cons' αs'? τs' υs' ηs τ'_h_0? hr' hm hw' ?_
      rw [← Value.visLifetimes_eraseCyclicSets w', ← hww, Value.visLifetimes_eraseCyclicSets]
      exact hvis
  | bot ov τ =>
      cases ov with
      | none => simp [Value.eraseCyclicSets] at hre
      | some _ => simp [Value.eraseCyclicSets] at hre
  | _ => simp [Value.eraseCyclicSets] at hre

/-! ### Forgettability ignores stored cyclic sets -/

/-- The kill-step of Forgettable-MutableBorrow / -ReservedLoan only depends on the content
    up to its stored cyclic sets, with the same hide set and fresh set, when the sets of the
    new content lie in `L ⊆ lfts(Γ)` (so they avoid the fresh set). -/
theorem KillStep.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {β : Option Lifetime} {c u : Value} {τ_p : BC.Value} {H V L : Finset Lifetime}
    (hk : KillStep D Δ Γ β c τ_p H V) (hu : u.eraseCyclicSets = c.eraseCyclicSets)
    (hL : Value.CyclicSetsIn L u) (hLΓ : L ⊆ Γ.toLftCtx.lifetimes) :
    KillStep D Δ Γ β u τ_p H V := by
  have hl : u.hiddenLists = c.hiddenLists := by
    rw [← Value.hiddenLists_eraseCyclicSets u, hu, Value.hiddenLists_eraseCyclicSets]
  have ha : u.allLifetimes ⊆ c.allLifetimes ∪ L := by
    refine (Value.allLifetimes_subset_eraseCyclicSets u hL).trans ?_
    rw [hu]
    exact Finset.union_subset_union (Value.allLifetimes_eraseCyclicSets_subset c) le_rfl
  refine KillStep.of_sameLists hl ha (fun x hx hxV => ?_) (fun _ hg => hg.of_eraseCyclicSets hu)
    (fun hloc => hloc.of_eraseCyclicSets hu) hk
  have hmem : x ∈ V ∩ (Γ.toLftCtx.lifetimes ∪ c.allLifetimes ∪ τ_p.allLifetimes ∪
      optionalLifetimeSet β) := by
    refine Finset.mem_inter.mpr ⟨hxV, ?_⟩
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (hLΓ hx)))
  rw [hk.1] at hmem
  exact Finset.notMem_empty x hmem

/-- Constraints `{β^? ≤ η | η ∈ S}` with `S` live kill nothing. -/
theorem LftCtx.live_subset_extendC_leSet {Γ : LftCtx} {β : Option Lifetime}
    {S : Finset Lifetime} (hS : S ⊆ Γ.toLftCtx.live) :
    Γ.toLftCtx.live ⊆ (Γ.extendC (LftOptConstraint.leSet β S)).toLftCtx.live := by
  intro x hx
  rw [LftCtx.toLftCtx_extendC]
  refine BC.LftCtx.mem_extend_live_of_longer (fun c hc => ?_) (Or.inl hx)
  obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hc
  exact ⟨η, rfl, Or.inl (hS (Finset.mem_toList.mp hη))⟩

/-- The hidden lists of a value with valid lifetimes are live. -/
theorem Value.AllValidLifetimes.hiddenLists_live {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : ∀ η ∈ v.hiddenLists, η ∈ Γ.live := by
  intro η hη
  obtain ⟨Q, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hm⟩ := Value.mem_hiddenLists.mp hη
  have hv := h.read hr
  cases αs? with
  | none => exact hv.2 η hm
  | some αs => exact hv.2.2.2.1 η hm

private theorem Forgettable.of_eraseCyclicSets_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value}
    {L : Finset Lifetime} (h : Forgettable D Δ Γ Α inside v) :
    ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets → Value.CyclicSetsIn L v' →
      (∀ η ∈ v'.hiddenLists, η ∈ L) → L ⊆ Γ.toLftCtx.live →
      Forgettable D Δ Γ Α inside v' := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ Α inside v _ =>
      ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets → Value.CyclicSetsIn L v' →
        (∀ η ∈ v'.hiddenLists, η ∈ L) → L ⊆ Γ.toLftCtx.live →
        Forgettable D Δ Γ Α inside v')
  case literalValue => intros; trivial
  case ghost => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr =>
      intro Γ Α inside v f τs τ_fn τ_fn_0 hv v' he hL hlists hLΓ
      subst hv
      exact .fnPtr (Value.eq_fnPtr_of_eraseCyclicSets he)
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case ifThenElse =>
      intro Γ Α inside source c s b τ_i_0 τ hv hf ih v' he hL hlists hLΓ
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElse rfl (ih _ hu (hL.child (e := .ifThenElse) rfl)
        (fun η hη => hlists η (Value.hiddenLists_childAt (e := .ifThenElse) rfl hη)) hLΓ)
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case activatedResLoanLeft => intros; trivial
  case activatedResBorrowLeft => intros; trivial
  case activatedResLoanRight => intros; trivial
  case activatedResBorrowRight => intros; trivial
  case var =>
      intro Γ Α inside v c name hv hf v' he hL hlists hLΓ
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_var_of_eraseCyclicSets he
      exact .var rfl hf
  case lit =>
      intro Γ Α inside v q l hv v' he hL hlists hLΓ
      subst hv
      exact .lit (Value.eq_lit_of_eraseCyclicSets he)
  case deadMutBorrow =>
      intro Γ Α inside v β τ_p_0 τ_p τ_c_0 τ_c hv v' he hL hlists hLΓ
      subst hv
      obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadMutBorrow rfl
  case mutLoan =>
      intro Γ Α inside v vis ℓ β₀ β τ_f τs hv hf v' he hL hlists hLΓ
      subst hv
      exact .mutLoan (Value.eq_mutLoan_of_eraseCyclicSets he) hf
  case cyclicMutLoan =>
      intro Γ Α inside v vis ℓ Α_c β τ_f τs hv hf v' he hL hlists hLΓ
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
      exact .cyclicMutLoan rfl hf
  case cyclicMutBorrow =>
      intro Γ Α inside v c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c hv v' he hL hlists hLΓ
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      exact .cyclicMutBorrow rfl
  case virtualMutLoan =>
      intro Γ Α inside v c β₀ β τ_f τs hv hf hc ih v' he hL hlists hLΓ
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoan rfl hf (ih _ hu (hL.child (e := .loan) rfl)
        (fun η hη => hlists η (Value.hiddenLists_childAt (e := .loan) rfl hη)) hLΓ)
  case fakeMutLoan =>
      intro Γ Α inside v c β hv hd hc ih v' he hL hlists hLΓ
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoan rfl hd (ih _ hu (hL.child (e := .loan) rfl)
        (fun η hη => hlists η (Value.hiddenLists_childAt (e := .loan) rfl hη)) hLΓ)
  case shrLoan =>
      intro Γ Α inside v c vis ℓ β hv hcond hc ih v' he hL hlists hLΓ
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoan rfl hcond (ih _ hu (hL.child (e := .loan) rfl)
        (fun η hη => hlists η (Value.hiddenLists_childAt (e := .loan) rfl hη)) hLΓ)
  case shrBorrow =>
      intro Γ Α inside v ℓ β₀ τ₀ β τ hv v' he hL hlists hLΓ
      subst hv
      exact .shrBorrow (Value.eq_shrBorrow_of_eraseCyclicSets he)
  case deadShrBorrow =>
      intro Γ Α inside v β τ₀ τ hv v' he hL hlists hLΓ
      subst hv
      obtain rfl := Value.eq_deadShrBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadShrBorrow rfl
  case resBorrow =>
      intro Γ Α inside res v ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hv hf v' he hL hlists hLΓ
      subst hv
      exact .resBorrow (Value.eq_resBorrow_of_eraseCyclicSets he) hf
  case activatedResBorrow =>
      intro Γ Α inside v c α β τ_p τ_f hv hf hc ih v' he hL hlists hLΓ
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrow rfl hf (ih _ hu (hL.child (e := .loan) rfl)
        (fun η hη => hlists η (Value.hiddenLists_childAt (e := .loan) rfl hη)) hLΓ)
  case cyclicResBorrow =>
      intro Γ Α inside v ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs hv hf v' he hL hlists hLΓ
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrow rfl hf
  case resLoan =>
      intro Γ Α inside v c res vis ℓ α₀ β₀ α β τ_p κ_c τ_c τ_f τs H V hv hnl hV hHl hloc hgv
        hpre hs hc hf ih v' he hL hlists hLΓ
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      have hl : u.hiddenLists = c.hiddenLists := by
        rw [← Value.hiddenLists_eraseCyclicSets u, hu, Value.hiddenLists_eraseCyclicSets]
      have hLu : Value.CyclicSetsIn L u := Value.CyclicSetsIn.child hL (e := .loan) rfl
      have hlu : ∀ η ∈ u.hiddenLists, η ∈ L :=
        fun η hη => hlists η (Value.hiddenLists_childAt (e := .loan) rfl hη)
      have hk' := KillStep.of_eraseCyclicSets (KillStep.intro hV hHl hloc hgv hpre hs) hu hLu
        (hLΓ.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      have hLΓ' := hLΓ.trans (LftCtx.live_subset_extendC_leSet (β := α) fun η hη => by
        obtain ⟨hηH, hηV⟩ := Finset.mem_sdiff.mp hη
        rcases Finset.mem_union.mp (hHl hηH) with hηl | hηV'
        · exact hLΓ (hlu η (hl ▸ hηl))
        · exact absurd hηV' hηV)
      refine Forgettable.resLoan_of_killStep (Value.NotInHiddenLists.transport hnl rfl hl) hk'
        ?_ hf
      exact ih _ hu hLu hlu hLΓ'
  case activatedResLoan =>
      intro Γ Α inside v c α β τ_p τ_c τ_f hv hf hc ih v' he hL hlists hLΓ
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoan rfl hf (ih _ hu (hL.child (e := .loan) rfl)
        (fun η hη => hlists η (Value.hiddenLists_childAt (e := .loan) rfl hη)) hLΓ)
  case cyclicResLoan =>
      intro Γ Α inside v c vis ℓ Α_c β₀ β τ_f τs hv hf v' he hL hlists hLΓ
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoan rfl hf
  case box =>
      intro Γ Α inside v c hv hc ih v' he hL hlists hLΓ
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
      exact .box rfl (ih _ hu (hL.child (e := .deref) rfl)
        (fun η hη => hlists η (Value.hiddenLists_childAt (e := .deref) rfl hη)) hLΓ)
  case bot =>
      intro Γ Α inside v c τ hv v' he hL hlists hLΓ
      subst hv
      obtain ⟨c', rfl⟩ := Value.eq_botOpt_of_eraseCyclicSets he
      exact .bot rfl
  case tuple =>
      intro Γ Α inside v vs hv hc ih v' he hL hlists hLΓ
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      refine .tuple rfl (fun i hi => ih i (by omega) _ (hget i hi (by omega)) ?_ ?_ hLΓ)
      · exact hL.child (e := .field i) (by simp only [Value.childAt, List.getElem?_eq_getElem hi])
      · exact fun η hη => hlists η (Value.hiddenLists_childAt (e := .field i)
          (by simp only [Value.childAt, List.getElem?_eq_getElem hi]) hη)
  case mutBorrow =>
      intro Γ Α inside v c ℓ β₀ β τ_p_0 τ_p κ_c τ_c H V hv hnl hV hHl hloc hgv hpre hs hc ih
        v' he hL hlists hLΓ
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      have hl : u.hiddenLists = c.hiddenLists := by
        rw [← Value.hiddenLists_eraseCyclicSets u, hu, Value.hiddenLists_eraseCyclicSets]
      have hLu : Value.CyclicSetsIn L u := Value.CyclicSetsIn.child hL (e := .deref) rfl
      have hlu : ∀ η ∈ u.hiddenLists, η ∈ L :=
        fun η hη => hlists η (Value.hiddenLists_childAt (e := .deref) rfl hη)
      have hk' := KillStep.of_eraseCyclicSets (KillStep.intro hV hHl hloc hgv hpre hs) hu hLu
        (hLΓ.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      have hLΓ' := hLΓ.trans (LftCtx.live_subset_extendC_leSet (β := β) fun η hη => by
        obtain ⟨hηH, hηV⟩ := Finset.mem_sdiff.mp hη
        rcases Finset.mem_union.mp (hHl hηH) with hηl | hηV'
        · exact hLΓ (hlu η (hl ▸ hηl))
        · exact absurd hηV' hηV)
      refine Forgettable.mutBorrow_of_killStep (Value.NotInHiddenLists.transport hnl rfl hl) hk' ?_
      exact ih _ hu hLu hlu hLΓ'
  case adt =>
      intro Γ Α inside v T T_d n cons αs τs vs ηs τ_h_0? hv hd hcons hlenτ hn hlenvs hfold hc ih v' he hL hlists hLΓ
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adt rfl hd hcons hlenτ hn (by omega) hfold
        (fun k hk => ih k (by omega) _ (hget k hk (by omega))
          (hL.child (e := .field k) (by simp only [Value.childAt, List.getElem?_eq_getElem hk]))
          (fun η hη => hlists η (Value.hiddenLists_childAt (e := .field k)
            (by simp only [Value.childAt, List.getElem?_eq_getElem hk]) hη)) hLΓ)

/-- `Γ, Α ⊢_inside v ≤ ⊥` only depends on `v` up to the stored cyclic sets. -/
theorem Forgettable.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v v' : Value}
    {L : Finset Lifetime} (h : Forgettable D Δ Γ Α inside v)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) (hL : Value.CyclicSetsIn L v')
    (hlists : ∀ η ∈ v'.hiddenLists, η ∈ L) (hLΓ : L ⊆ Γ.toLftCtx.live) :
    Forgettable D Δ Γ Α inside v' :=
  Forgettable.of_eraseCyclicSets_aux h v' he hL hlists hLΓ

theorem CompatType.of_eraseCyclicSets {D : BC.DeclCtx} {v v' : Value} {τ : BC.Value}
    (h : CompatType D v τ) (he : v'.eraseCyclicSets = v.eraseCyclicSets) :
    CompatType D v' τ := by
  unfold CompatType at h ⊢
  rwa [Value.toBC_eq_of_eraseCyclicSets he]

theorem HasType.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v v' : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ) (he : v'.eraseCyclicSets = v.eraseCyclicSets) :
    HasType D Δ Γ Α v' τ := by
  unfold HasType at h ⊢
  rwa [Value.toBC_eq_of_eraseCyclicSets he]

/-! ### Shared subtyping ignores stored cyclic sets -/

private theorem SharedSubtypeVT.of_eraseCyclicSets_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets → SharedSubtypeVT D Δ Γ v' τ := by
  induction h with
  | lit hv hτ hs =>
      intro v' he
      subst hv
      exact .lit (Value.eq_lit_of_eraseCyclicSets he) hτ hs
  | fnPtr hv hτ hs =>
      intro v' he
      subst hv
      exact .fnPtr (Value.eq_fnPtr_of_eraseCyclicSets he) hτ hs
  | symbolicElim hv hτ hs _ =>
      intro v' he
      subst hv
      exact .symbolicElim (Value.eq_lit_of_eraseCyclicSets he) hτ hs
  | symbolicSubtype hv hτ hs _ =>
      intro v' he
      subst hv
      exact .symbolicSubtype (Value.eq_lit_of_eraseCyclicSets he) hτ hs
  | ifThenElseTrue hv hτ hs hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElseTrue rfl hτ (ih _ hu) hi
  | ifThenElseFalse hv hτ hi hs ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElseFalse rfl hτ hi (ih _ hu)
  | var hv hτ hcontains =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_var_of_eraseCyclicSets he
      exact .var rfl hτ hcontains
  | tuple hv hτ hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .tuple rfl hτ (by omega)
        (fun i hi => by
          have := ih i (by omega) _ (hget i hi (by omega))
          simpa using this)
  | mutBorrow hv hτ hα hcompat _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      exact .mutBorrow rfl hτ hα hcompat (ih _ hu)
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      exact .cyclicMutBorrow rfl hτ hα hpromise hcurrent
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' he
      subst hv
      obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadMutBorrow rfl hτ hα hpromise hcurrent
  | shrBorrow hv hτ hα hshared =>
      intro v' he
      subst hv
      exact .shrBorrow (Value.eq_shrBorrow_of_eraseCyclicSets he) hτ hα hshared
  | deadShrBorrow hv hτ hα hshared =>
      intro v' he
      subst hv
      obtain rfl := Value.eq_deadShrBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadShrBorrow rfl hτ hα hshared
  | mutLoan hv hα hmem hshared =>
      intro v' he
      subst hv
      exact .mutLoan (Value.eq_mutLoan_of_eraseCyclicSets he) hα hmem hshared
  | cyclicMutLoan hv hmem hshared =>
      intro v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
      exact .cyclicMutLoan rfl hmem hshared
  | resLoan hv ha hb hp hi hmem hs ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      exact .resLoan rfl ha hb hp (ih _ hu) hmem hs
  | resBorrow hv ha hb hmem hf hs =>
      intro v' he
      subst hv
      exact .resBorrow (Value.eq_resBorrow_of_eraseCyclicSets he) ha hb hmem hf hs
  | cyclicResLoan hv hb hmem hs =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoan rfl hb hmem hs
  | cyclicResBorrow hv ht hb hmem hf hc =>
      intro v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrow rfl ht hb hmem hf hc
  | activatedResLoan hv ht hd hp hc hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoan rfl ht hd hp hc (ih _ hu)
  | activatedResBorrow hv ht hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrow rfl ht (ih _ hu)
  | activatedResLoanSkip hv hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoanSkip rfl (ih _ hu)
  | activatedResBorrowSkip hv hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrowSkip rfl (ih _ hu)
  | virtualMutLoan hv hα hmem hshared =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoan rfl hα hmem hshared
  | fakeMutLoan hv hτ hα _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoan rfl hτ hα (ih _ hu)
  | virtualMutLoanSkip hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoanSkip rfl (ih _ hu)
  | fakeMutLoanSkip hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoanSkip rfl (ih _ hu)
  | shrLoan hv hτ _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoan rfl hτ (ih _ hu)
  | box hv hτ _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
      exact .box rfl hτ (ih _ hu)
  | botBot hv hτ hcompat =>
      intro v' he
      subst hv
      obtain ⟨c', rfl⟩ := Value.eq_botOpt_of_eraseCyclicSets he
      exact .botBot rfl hτ hcompat
  | botEnter hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_bot_of_eraseCyclicSets he
      exact .botEnter rfl (ih _ hu)
  | bot hτ hcompat =>
      intro v' he
      exact .bot hτ (hcompat.of_eraseCyclicSets he)
  | shrLoanLeft hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoanLeft rfl (ih _ hu)
  | mutLoanRight hτ _ ih =>
      intro v' he
      exact .mutLoanRight hτ (ih _ he)
  | shrLoanRight hτ _ ih =>
      intro v' he
      exact .shrLoanRight hτ (ih _ he)
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      intro v' he
      exact .resLoanDeadRight hτ hdead hpc hcf (ih _ he)
  | resBorrowRight hτ hinner ih =>
      intro v' he
      exact .resBorrowRight hτ (ih _ he)
  | adt hv hτ hd hlenα hlenτ hcompat hm hex hfield hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adt rfl hτ hd hlenα hlenτ hcompat hm hex hfield (by omega)
        (fun k hk hk' => ih k (by omega) hk' _ (hget k hk (by omega)))
  | adtExists hv hτ hd hm hex hs =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      exact .adtExists rfl hτ hd hm hex hs
  | cons hv hτ hlenτ hcompat hcons hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .cons rfl hτ hlenτ hcompat hcons (by omega)
        (fun k hk => by
          have := ih k (by omega) _ (hget k hk (by omega))
          simpa using this)

/-- Shared subtyping of an LLBCα value only depends on it up to the stored cyclic
    sets. -/
theorem SharedSubtypeVT.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) : SharedSubtypeVT D Δ Γ v' τ :=
  SharedSubtypeVT.of_eraseCyclicSets_aux h v' he

/-! ### Well-formedness after growing stored cyclic sets -/

/-- The stored cyclic sets of `v'` grow those of `v` at the same paths, and every
    new member of the set of a cyclic mutable loan or cyclic reserved borrow (the
    pair's *anchor*, where `Value.WellFormed` checks coverage) is covered at the
    index `Value.alphaAt` reaches at that anchor in `v`. Moreover, the stored cyclic
    sets and the hidden lists of `v'` are live in `Γ` (for the kill-steps of its
    forgettability, `KillStep.of_eraseCyclicSets`). -/
def Value.EnlargeHyps (Γ : LftCtx) (Α : BC.LftSet) (v v' : Value) : Prop :=
  (∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
    Read v P (.cyclicMutLoan vis ℓ A α τ_f τs) →
    Read v' P (.cyclicMutLoan vis ℓ A' α τ_f τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      ∃ x ∈ Value.alphaAt Γ Α v P, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) ∧
  (∀ {P : PathElems} {ℓ : LoanId} {A A' : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c c' : Value},
    Read v P (.cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c c) →
    Read v' P (.cyclicMutBorrow ℓ A' β τ_p_0 τ_p τ_c_0 τ_c c') → A ⊆ A') ∧
  (∀ {P : PathElems} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
    Read v P (.cyclicResBorrow ℓ A β₀ β τ_f_0 τ_f τ_p τs) →
    Read v' P (.cyclicResBorrow ℓ A' β₀ β τ_f_0 τ_f τ_p τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      ∃ x ∈ BC.LftSet.filterLe Γ (some β₀) (Value.alphaAt Γ Α v P),
        LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) ∧
  (∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {c c' : Value},
    Read v P (.cyclicResLoan vis ℓ A β₀ β τ_f τs c) →
    Read v' P (.cyclicResLoan vis ℓ A' β₀ β τ_f τs c') → A ⊆ A') ∧
  (Value.CyclicSetsIn Γ.toLftCtx.live v' ∧ ∀ η ∈ v'.hiddenLists, η ∈ Γ.toLftCtx.live)

theorem Value.EnlargeHyps.child {Γ : LftCtx} {Α Α₁ : BC.LftSet} {v v' c c' : Value}
    {e : PathElem} (h : Value.EnlargeHyps Γ Α v v')
    (hc : v.childAt e = some c) (hc' : v'.childAt e = some c')
    (hα : ∀ P, Value.alphaAt Γ Α v (e :: P) = Value.alphaAt Γ Α₁ c P) :
    Value.EnlargeHyps Γ Α₁ c c' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro P vis ℓ A A' α τ_f τs hr hr'
    have := h.1 (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c', hc', hr'⟩)
    rwa [hα] at this
  case refine_2 =>
    intro P ℓ A A' β τ_p_0 τ_p τ_c_0 τ_c d d' hr hr'
    exact h.2.1 (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c', hc', hr'⟩)
  case refine_3 =>
    intro P ℓ A A' β₀ β τ_f_0 τ_f τ_p τs hr hr'
    have := h.2.2.1 (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c', hc', hr'⟩)
    rwa [hα] at this
  case refine_4 =>
    intro P vis ℓ A A' β₀ β τ_f τs d d' hr hr'
    exact h.2.2.2.1 (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c', hc', hr'⟩)
  case refine_5 =>
    exact ⟨Value.CyclicSetsIn.child h.2.2.2.2.1 hc', fun η hη => h.2.2.2.2.2 η (Value.hiddenLists_childAt hc' hη)⟩

/-- Forgettability of a child of the new value, from that of the matching old child. -/
theorem Value.EnlargeHyps.forget_child {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v v' u c : Value} {e : PathElem}
    (hh : Value.EnlargeHyps Γ Α v v') (hu' : v'.childAt e = some u)
    (hf : Forgettable D Δ Γ Α' inside c) (hu : u.eraseCyclicSets = c.eraseCyclicSets) :
    Forgettable D Δ Γ Α' inside u :=
  hf.of_eraseCyclicSets hu (Value.CyclicSetsIn.child hh.2.2.2.2.1 hu')
    (fun η hη => hh.2.2.2.2.2 η (Value.hiddenLists_childAt hu' hη)) le_rfl

/-- `inits_frozen` ignores the stored cyclic sets. -/
theorem Value.InitsFrozen.of_eraseCyclicSets {Γ : BC.LftCtx} {X : Finset Lifetime} {w : Value}
    (h : w.InitsFrozen Γ X) :
    ∀ {v : Value}, v.eraseCyclicSets = w.eraseCyclicSets → v.InitsFrozen Γ X := by
  induction h with
  | lit hw =>
      intro v he
      subst hw
      exact .lit (Value.eq_lit_of_eraseCyclicSets he)
  | var hw =>
      intro v he
      subst hw
      obtain ⟨w', hv, -⟩ := Value.eq_var_of_eraseCyclicSets he
      exact .var hv
  | bot hw =>
      intro v he
      subst hw
      obtain ⟨c', hv⟩ := Value.eq_botOpt_of_eraseCyclicSets he
      exact .bot hv
  | fnPtr hw =>
      intro v he
      subst hw
      exact .fnPtr (Value.eq_fnPtr_of_eraseCyclicSets he)
  | deadMutBorrow hw =>
      intro v he
      subst hw
      exact .deadMutBorrow (Value.eq_deadMutBorrow_of_eraseCyclicSets he)
  | deadShrBorrow hw =>
      intro v he
      subst hw
      exact .deadShrBorrow (Value.eq_deadShrBorrow_of_eraseCyclicSets he)
  | cyclicMutLoan hw =>
      intro v he
      subst hw
      obtain ⟨Α', hv⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
      exact .cyclicMutLoan hv
  | cyclicMutBorrow hw =>
      intro v he
      subst hw
      obtain ⟨Α', w', hv⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      exact .cyclicMutBorrow hv
  | cyclicResBorrow hw =>
      intro v he
      subst hw
      obtain ⟨Α', hv⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrow hv
  | activatedResBorrow hw =>
      intro v he
      subst hw
      obtain ⟨u, hv, -⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrow hv
  | adtFolded hw =>
      intro v he
      subst hw
      obtain ⟨u, hv, -⟩ := Value.eq_adt_of_eraseCyclicSets he
      exact .adtFolded hv
  | @tuple w vs hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_tuple_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hu
      exact .tuple hv (fun i hi => ih i (hlen ▸ hi) (hget i hi (hlen ▸ hi)))
  | @adt w T n αs? τs υs ηs τ_h_0? hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hu
      exact .adt hv (fun k hk => ih k (hlen ▸ hk) (hget k hk (hlen ▸ hk)))
  | box hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_box_of_eraseCyclicSets he
      exact .box hv (ih hu)
  | fakeMutLoan hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoan hv (ih hu)
  | shrLoan hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoan hv (ih hu)
  | ifThenElse hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElse hv (ih hu)
  | mutBorrow hw hα _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      exact .mutBorrow hv hα (ih hu)
  | shrBorrow hw hα =>
      intro v he
      subst hw
      exact .shrBorrow (Value.eq_shrBorrow_of_eraseCyclicSets he) hα
  | mutLoan hw hα =>
      intro v he
      subst hw
      exact .mutLoan (Value.eq_mutLoan_of_eraseCyclicSets he) hα
  | virtualMutLoan hw hα =>
      intro v he
      subst hw
      obtain ⟨u, hv, -⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoan hv hα
  | resBorrow hw hα hβ =>
      intro v he
      subst hw
      exact .resBorrow (Value.eq_resBorrow_of_eraseCyclicSets he) hα hβ
  | activatedResLoan hw =>
      intro v he
      subst hw
      obtain ⟨u, hv, -⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoan hv
  | resLoan hw hα hβ _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      exact .resLoan hv hα hβ (fun hres => ih hres hu)
  | cyclicResLoan hw hβ =>
      intro v he
      subst hw
      obtain ⟨Α', w', hv⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoan hv hβ

/-- `valuefrozen` ignores the stored cyclic sets. -/
theorem Value.FrozenValue.of_eraseCyclicSets {Γ : LftCtx} {v v' : Value} (h : v.FrozenValue Γ)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) : v'.FrozenValue Γ :=
  ⟨Value.toBC_eq_of_eraseCyclicSets he ▸ h.1, h.2.1.of_eraseCyclicSets he,
    by rw [← Value.hiddenLists_eraseCyclicSets v', he, Value.hiddenLists_eraseCyclicSets]
       exact h.2.2.1,
    h.2.2.2.of_eraseCyclicSets he⟩

/-- `Value.FrozenValue.of_eraseCyclicSets` in the form of `Value.Frozen.stableErase`. -/
theorem Value.FrozenValue.stableErase {Γ : LftCtx} {v v' : Value} (h : v.FrozenValue Γ)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) (_ : v'.ClosedCycles) : v'.FrozenValue Γ :=
  h.of_eraseCyclicSets he

theorem Values.WellFormed.of_getElem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {ad : Bool} :
    ∀ {vs : List Value}, (∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ Α ad) →
      Values.WellFormed D Δ Γ Α vs ad
  | [], _ => trivial
  | v :: vs, h =>
      ⟨h 0 (by simp), Values.WellFormed.of_getElem (fun i hi => by
        have := h (i + 1) (by simp; omega)
        rwa [List.getElem_cons_succ] at this)⟩

private theorem Value.WellFormed.enlarge_aux {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ n, ∀ {v v' : Value} {Α : BC.LftSet} {ad : Bool}, sizeOf v < n →
      v.WellFormed D Δ Γ Α ad → v'.eraseCyclicSets = v.eraseCyclicSets →
      Value.EnlargeHyps Γ Α v v' → v'.WellFormed D Δ Γ Α ad := by
  intro n
  induction n with
  | zero => intro v v' Α ad hsize; omega
  | succ n ih =>
    intro v v' Α ad hsize hwf he hh
    cases v with
    | lit q l =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_lit_of_eraseCyclicSets he]
        exact hwf
    | fnPtr f τs τ_fn τ_fn_0 =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_fnPtr_of_eraseCyclicSets he]
        exact hwf
    | var name c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_var_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by simp only [Value.var.sizeOf_spec] at hsize; omega
        obtain ⟨τ, hτ, hwfc, hty, hfr, hbc, hforget, hcopy⟩ := hwf
        exact ⟨τ, hτ, ih hcs hwfc hu.symm (hh.child (e := .var) rfl rfl (fun _ => rfl)),
          hty.of_eraseCyclicSets hu.symm, Value.FrozenValue.of_eraseCyclicSets hfr hu.symm, hbc,
          fun hf => hh.forget_child (e := .var) rfl (hforget hf) hu.symm, hcopy⟩
    | tuple vs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he
        obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
        refine Values.WellFormed.of_getElem (fun i hi => ?_)
        have hi' : i < vs.length := by omega
        have hcs : sizeOf vs[i] < n := by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi')
          simp only [Value.tuple.sizeOf_spec] at hsize
          omega
        refine ih hcs (Values.WellFormed.get hwf i hi') (hget i hi hi')
          (hh.child (e := .field i) (by simp [Value.childAt, List.getElem?_eq_getElem hi'])
            (by simp [Value.childAt, List.getElem?_eq_getElem hi]) (fun P => ?_))
        simp only [Value.alphaAt, List.getElem?_eq_getElem hi']
    | mutLoan vis ℓ α₀ α τ_f τs =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_mutLoan_of_eraseCyclicSets he]
        exact hwf
    | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega
        obtain ⟨hle, hcompat, hpin, hwfc, hbc⟩ := hwf
        exact ⟨hle, hcompat.of_eraseCyclicSets hu, hpin,
          ih hcs hwfc hu (hh.child (e := .deref) rfl rfl (fun _ => rfl)), hbc⟩
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_deadMutBorrow_of_eraseCyclicSets he]
        exact hwf
    | cyclicMutLoan vis ℓ A α τ_f τs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨A', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
        have hroot := hh.1 (P := []) (Read.base rfl rfl) (Read.base rfl rfl)
        obtain ⟨hvis, hcov, hseq, hbf, hbs⟩ := hwf
        refine ⟨hvis, fun γ hγ => ?_, hseq, hbf, hbs⟩
        rcases hroot γ hγ with hold | hnew
        case inl => exact hcov γ hold
        case inr => exact Or.inr hnew
    | cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c c =>
        have he' := he
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨A', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
        have hu : u.eraseCyclicSets = c.eraseCyclicSets := by
          simpa [Value.eraseCyclicSets] using he'
        have hcs : sizeOf c < n := by
          simp only [Value.cyclicMutBorrow.sizeOf_spec] at hsize; omega
        have hsub := hh.2.1 (P := []) (Read.base rfl rfl) (Read.base rfl rfl)
        obtain ⟨hcompat, hdead, hty, hwfc, hbp, hbc⟩ := hwf
        exact ⟨hcompat, hdead, hty.of_eraseCyclicSets hu,
          (ih hcs hwfc hu (hh.child (e := .cycle) rfl rfl (fun _ => rfl))).mono_alpha hsub,
          hbp, hbc⟩
    | virtualMutLoan α₀ α c τ_f τs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.virtualMutLoan.sizeOf_spec] at hsize; omega
        obtain ⟨hwfc, hle, hty, hseq, hforget, hbf, hbs⟩ := hwf
        exact ⟨ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl)), hle,
          hty.of_eraseCyclicSets hu, hseq, hh.forget_child (e := .loan) rfl hforget hu, hbf, hbs⟩
    | fakeMutLoan α c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega
        exact ih (v' := u) hcs hwf hu (hh.child (e := .loan) rfl rfl (fun _ => rfl))
    | shrLoan vis ℓ α c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.shrLoan.sizeOf_spec] at hsize; omega
        obtain ⟨hvis, hwfc⟩ := hwf
        exact ⟨hvis, ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl))⟩
    | shrBorrow ℓ α₀ τ₀ α τ =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_shrBorrow_of_eraseCyclicSets he]
        exact hwf
    | deadShrBorrow α τ₀ τ =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_deadShrBorrow_of_eraseCyclicSets he]
        exact hwf
    | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_resBorrow_of_eraseCyclicSets he]
        exact hwf
    | activatedResBorrow α τ_p β τ_f c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.activatedResBorrow.sizeOf_spec] at hsize; omega
        obtain ⟨hbc, hwfc, hty⟩ := hwf
        exact ⟨hbc, ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl)),
          hty.of_eraseCyclicSets hu⟩
    | cyclicResBorrow ℓ A β₀ β τ_f_0 τ_f τ_p τs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨A', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
        have hroot := hh.2.2.1 (P := []) (Read.base rfl rfl) (Read.base rfl rfl)
        obtain ⟨hle, hcov, hrest⟩ := hwf
        refine ⟨hle, fun γ hγ => ?_, hrest⟩
        rcases hroot γ hγ with hold | hnew
        case inl => exact hcov γ hold
        case inr => exact Or.inr hnew
    | resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.resLoan.sizeOf_spec] at hsize; omega
        obtain ⟨h₁, h₂, h₃, hwfc, hcompat, hc, hseq, hres, hvis, hbp, hbf, hbs⟩ := hwf
        refine ⟨h₁, h₂, h₃, ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl)),
          hcompat.of_eraseCyclicSets hu, hc, hseq, fun hr => ?_, hvis, hbp, hbf, hbs⟩
        obtain ⟨hdead, hty, hforget⟩ := hres hr
        exact ⟨hdead, hty.of_eraseCyclicSets hu, hh.forget_child (e := .loan) rfl hforget hu⟩
    | activatedResLoan α τ_p τ_c β τ_f c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.activatedResLoan.sizeOf_spec] at hsize; omega
        obtain ⟨hdead, hbc, hwfc, hty⟩ := hwf
        exact ⟨hdead, hbc, ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl)),
          hty.of_eraseCyclicSets hu⟩
    | cyclicResLoan vis ℓ A β₀ β τ_f τs c =>
        have he' := he
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨A', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
        have hu : u.eraseCyclicSets = c.eraseCyclicSets := by
          simpa [Value.eraseCyclicSets] using he'
        have hcs : sizeOf c < n := by
          simp only [Value.cyclicResLoan.sizeOf_spec] at hsize; omega
        have hsub := hh.2.2.2.1 (P := []) (Read.base rfl rfl) (Read.base rfl rfl)
        obtain ⟨hle, hvis, hseq, hwfc, hforget, hbf, hbs⟩ := hwf
        exact ⟨hle, hvis, hseq,
          (ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl))).mono_alpha hsub,
          hh.forget_child (e := .loan) rfl hforget hu, hbf, hbs⟩
    | box c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by simp only [Value.box.sizeOf_spec] at hsize; omega
        exact ih (v' := u) hcs hwf hu (hh.child (e := .deref) rfl rfl (fun _ => rfl))
    | adt T k cons αs τs vs ηs τ_h_0? =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
        obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
        obtain ⟨hwfs, hbs, T_d, hd, hcons, hk, hτ, hα, hηs, hfold, hlenvs, hcompat, hty, hpin,
          hpinNone⟩ := hwf
        refine ⟨?_, hbs, T_d, hd, hcons, hk, hτ, hα, hηs, hfold, by omega,
          fun i hi hi' => ?_, fun as hc i hi hi' => ?_, hpin, hpinNone⟩
        case refine_2 =>
          exact (hcompat i (by omega) hi').of_eraseCyclicSets (hget i hi (by omega))
        case refine_3 =>
          exact (hty as hc i (by omega) hi').of_eraseCyclicSets (hget i hi (by omega))
        case refine_1 =>
          refine Values.WellFormed.of_getElem (fun i hi => ?_)
          have hi' : i < vs.length := by omega
          have hcs : sizeOf vs[i] < n := by
            have := List.sizeOf_lt_of_mem (List.getElem_mem hi')
            simp only [Value.adt.sizeOf_spec] at hsize
            omega
          refine ih hcs (Values.WellFormed.get hwfs i hi') (hget i hi hi')
            (hh.child (e := .field i) (by simp [Value.childAt, List.getElem?_eq_getElem hi'])
              (by simp [Value.childAt, List.getElem?_eq_getElem hi]) (fun P => ?_))
          simp only [Value.alphaAt, List.getElem?_eq_getElem hi']
    | bot oc τ =>
        cases oc with
        | none =>
            simp only [Value.eraseCyclicSets] at he
            rw [Value.eq_botNone_of_eraseCyclicSets he]
            exact hwf
        | some c =>
            simp only [Value.eraseCyclicSets] at he
            obtain ⟨u, rfl, hu⟩ := Value.eq_bot_of_eraseCyclicSets he
            have hcs : sizeOf c < n := by
              simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hsize
              omega
            obtain ⟨hforget, hcompat, hwfc, hbc⟩ := hwf
            exact ⟨hh.forget_child (e := .bot) rfl hforget hu, hcompat.of_eraseCyclicSets hu,
              ih hcs hwfc hu (hh.child (e := .bot) rfl rfl (fun _ => rfl)), hbc⟩
    | ifThenElse sym b c τ_i_0 τ =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega
        obtain ⟨hwfc, hbc, hcompat, hpin⟩ := hwf
        exact ⟨ih hcs hwfc hu (hh.child (e := .ifThenElse) rfl rfl (fun _ => rfl)), hbc,
          hcompat.of_eraseCyclicSets hu, hpin⟩

/-- **Growing stored cyclic sets preserves well-formedness**, provided every new
    member of an anchor's set is covered at the anchor's index. -/
theorem Value.WellFormed.enlarge {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {ad : Bool} {v v' : Value} (hwf : v.WellFormed D Δ Γ Α ad)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) (hh : Value.EnlargeHyps Γ Α v v') :
    v'.WellFormed D Δ Γ Α ad :=
  Value.WellFormed.enlarge_aux (sizeOf v + 1) (Nat.lt_succ_self _) hwf he hh

/-! ### Environments whose stored cyclic sets grew -/

/-- The sets stored in the cyclic mutable borrows and cyclic reserved loans of `Ω'`
    contain those stored at the same paths in `Ω`. -/
def Env.CyclicSetsGrow (Ω Ω' : Env) : Prop :=
  (∀ {π : Path} {ℓ : LoanId} {A A' : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c c' : Value},
    EnvRead Ω π (.cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c c) →
    EnvRead Ω' π (.cyclicMutBorrow ℓ A' β τ_p_0 τ_p τ_c_0 τ_c c') → A ⊆ A') ∧
  (∀ {π : Path} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {c c' : Value},
    EnvRead Ω π (.cyclicResLoan vis ℓ A β₀ β τ_f τs c) →
    EnvRead Ω' π (.cyclicResLoan vis ℓ A' β₀ β τ_f τs c') → A ⊆ A')

/-- **Coverage of the new members at the anchors.** Every member of the set stored in
    a cyclic mutable loan (resp. cyclic reserved borrow) of `Ω'` that is not already
    stored at the same path in `Ω` lies below a live member of the index at which
    `Value.WellFormed` reaches that anchor in `Ω`, `Ω.alphaAt Γ π` (resp. its
    `filterLe β₀`): exactly the coverage conjunct of `Value.WellFormed`, for the
    new members only and in its live form. -/
def Env.EnlargeCovered (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  (∀ {π : Path} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.cyclicMutLoan vis ℓ A α τ_f τs) →
    EnvRead Ω' π (.cyclicMutLoan vis ℓ A' α τ_f τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      ∃ x ∈ Ω.alphaAt Γ π, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) ∧
  (∀ {π : Path} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.cyclicResBorrow ℓ A β₀ β τ_f_0 τ_f τ_p τs) →
    EnvRead Ω' π (.cyclicResBorrow ℓ A' β₀ β τ_f_0 τ_f τ_p τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      ∃ x ∈ BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π),
        LftLe Γ (some γ) x ∧ ¬ LftDead Γ x)

theorem Env.enlargeHyps_of_lookup {Γ : LftCtx} {Ω Ω' : Env}
    (hgrow : Env.CyclicSetsGrow Ω Ω') (hcov : Env.EnlargeCovered Γ Ω Ω')
    (hal : Env.AllValidLifetimes Γ Ω')
    {i : Nat} {v v' : Value} (hl : Ω.lookup i = some v) (hl' : Ω'.lookup i = some v') :
    Value.EnlargeHyps Γ ∅ v v' := by
  have hα : ∀ P, Ω.alphaAt Γ ⟨i, P⟩ = Value.alphaAt Γ ∅ v P := by
    intro P
    simp only [Env.alphaAt, hl]
  have hval : v'.AllValidLifetimes Γ := hal.read (π := ⟨i, []⟩) (.base hl' (.base rfl rfl))
  refine ⟨?_, ?_, ?_, ?_, Value.CyclicSetsIn.of_allValid hval,
    Value.AllValidLifetimes.hiddenLists_live hval⟩
  case refine_1 =>
    intro P vis ℓ A A' α τ_f τs hr hr'
    have := hcov.1 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr')
    rwa [hα] at this
  case refine_2 =>
    intro P ℓ A A' β τ_p_0 τ_p τ_c_0 τ_c c c' hr hr'
    exact hgrow.1 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr')
  case refine_3 =>
    intro P ℓ A A' β₀ β τ_f_0 τ_f τ_p τs hr hr'
    have := hcov.2 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr')
    rwa [hα] at this
  case refine_4 =>
    intro P vis ℓ A A' β₀ β τ_f τs c c' hr hr'
    exact hgrow.2 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr')

/-- Every binding of `Ω'` is well formed when `Ω'` grows the stored cyclic sets of
    the well-formed `Ω` with covered members. -/
theorem Env.bindingsWf_of_enlarge {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ ad)
    (heq : Env.CyclicSetsEq Ω Ω') (hgrow : Env.CyclicSetsGrow Ω Ω')
    (hcov : Env.EnlargeCovered Γ Ω Ω') (hal : Env.AllValidLifetimes Γ Ω') :
    ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅ ad := by
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have hl' : Ω'.lookup i = some p.2 := by simp [Env.lookup, hi]
  obtain ⟨v, hl, he⟩ := heq.symm.lookup hl'
  obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
  exact (hwf (b, v) hmem).enlarge he (Env.enlargeHyps_of_lookup hgrow hcov hal hl hl')

/-- **Transport of the cross-value obligations.** Every field of `Env.WellFormed`
    other than `bindingsWf` only inspects values up to stored cyclic sets, together
    with the agreement of the two halves of every cyclic pair. -/
theorem Env.WellFormed.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (heq : Env.CyclicSetsEq Ω Ω') (hagree : Ω'.CyclicSetsAgree)
    (hbind : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅ ad) :
    Env.WellFormed D Δ Γ Ω' ad := by
  have back : ∀ {π : Path} {w : Value}, EnvRead Ω' π w →
      ∃ v, EnvRead Ω π v ∧ w.eraseCyclicSets = v.eraseCyclicSets :=
    fun hr => EnvRead.cyclicSetsEq hr heq.symm
  have fwd : ∀ {π : Path} {v : Value}, EnvRead Ω π v →
      ∃ w, EnvRead Ω' π w ∧ w.eraseCyclicSets = v.eraseCyclicSets := by
    intro π v hr
    obtain ⟨w, hw, he⟩ := EnvRead.cyclicSetsEq hr heq
    exact ⟨w, hw, he.symm⟩
  have hrb : Env.ReadsBack Ω' Ω := fun hr => back hr
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := hbind
      mlToMb := ?mlToMb
      mbToMl := ?mbToMl
      cmlToCmb := ?cmlToCmb
      cmbToCml := ?cmbToCml
      rlToRb := ?rlToRb
      rbToRl := ?rbToRl
      crlToCrb := ?crlToCrb
      crbToCrl := ?crbToCrl
      loanUnique := Env.ReadsBack.loansUnique hrb hwf.loanUnique
      borrowUnique := Env.ReadsBack.borrowsUnique hrb hwf.borrowUnique
      sbToSl := ?sbToSl
      symbolicAgreement := ?symbolicAgreement
      symbolicConditionalAgreement := ?symbolicConditionalAgreement
      conditionalAgreement := ?conditionalAgreement }
  case mlToMb =>
    intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨v, hv, he⟩ := back hr
    have hv' := Value.eq_mutLoan_of_eraseCyclicSets he.symm
    subst hv'
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hb, hrel⟩ := hwf.mlToMb hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨u, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hew
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, u, hw, hrel⟩
  case mbToMl =>
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl, hrel⟩ := hwf.mbToMl hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    have hw' := Value.eq_mutLoan_of_eraseCyclicSets hew
    subst hw'
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hw, hrel⟩
  case cmlToCmb =>
    intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he.symm
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hty⟩ := hwf.cmlToCmb hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    have hew' := hew
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hew
    have hu : u.eraseCyclicSets = v_c.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using hew'
    have hA := hagree.1 hr hw
    subst hA
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, u, hw, hty.of_eraseCyclicSets hu⟩
  case cmbToCml =>
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    have he' := he
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he.symm
    have hu : v_c.eraseCyclicSets = u.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using he'
    obtain ⟨π_l, vis, α, τ_f, τs, hl, hty⟩ := hwf.cmbToCml hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets hew
    have hA := hagree.1 hw hr
    subst hA
    exact ⟨π_l, vis, α, τ_f, τs, hw, hty.of_eraseCyclicSets hu⟩
  case rlToRb =>
    intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, -⟩ := Value.eq_resLoan_of_eraseCyclicSets he.symm
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b₀, τ_f_b, τ_s_b, hb, h₁, h₂⟩ := hwf.rlToRb hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    have hw' := Value.eq_resBorrow_of_eraseCyclicSets hew
    subst hw'
    exact ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b₀, τ_f_b, τ_s_b, hw, h₁, h₂⟩
  case rbToRl =>
    intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b_0 τ_f_b τ_s_b hr
    obtain ⟨v, hv, he⟩ := back hr
    have hv' := Value.eq_resBorrow_of_eraseCyclicSets he.symm
    subst hv'
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hl, h₁, h₂⟩ := hwf.rbToRl hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨u, rfl, -⟩ := Value.eq_resLoan_of_eraseCyclicSets hew
    exact ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, u, hw, h₁, h₂⟩
  case crlToCrb =>
    intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    have he' := he
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he.symm
    have hu : v_c.eraseCyclicSets = u.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using he'
    obtain ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hb, hty, hsub⟩ := hwf.crlToCrb hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets hew
    have hA := hagree.2 hr hw
    subst hA
    exact ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hw, hty.of_eraseCyclicSets hu, hsub⟩
  case crbToCrl =>
    intro π_b ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he.symm
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hl, hty, hsub⟩ := hwf.crbToCrl hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    have hew' := hew
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hew
    have hu : u.eraseCyclicSets = v_c.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using hew'
    have hA := hagree.2 hw hr
    subst hA
    exact ⟨π_l, vis, β_l, τ_f_l, τ_s_l, u, hw, hty.of_eraseCyclicSets hu, hsub⟩
  case sbToSl =>
    intro π_b ℓ α₀ τ₀ α τ hr
    obtain ⟨v, hv, he⟩ := back hr
    have hv' := Value.eq_shrBorrow_of_eraseCyclicSets he.symm
    subst hv'
    obtain ⟨π_l, vis, β, v_l, hl, hle, hss⟩ := hwf.sbToSl hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    have hew' := hew
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets hew
    exact ⟨π_l, vis, β, u, hw, hle, hss.of_eraseCyclicSets hu⟩
  case symbolicAgreement =>
    intro π π' s vis vis' v_lit v'_lit hr hr'
    obtain ⟨v, hv, he⟩ := back hr
    obtain ⟨v', hv', he'⟩ := back hr'
    have h₁ := Value.eq_lit_of_eraseCyclicSets he.symm
    have h₂ := Value.eq_lit_of_eraseCyclicSets he'.symm
    subst h₁ h₂
    exact hwf.symbolicAgreement hv hv'
  case symbolicConditionalAgreement =>
    intro π π' s v_lit vis b c τ_i_0 τ hr hr'
    obtain ⟨v, hv, he⟩ := back hr
    obtain ⟨v', hv', he'⟩ := back hr'
    have h₁ := Value.eq_lit_of_eraseCyclicSets he.symm
    subst h₁
    simp only [Value.eraseCyclicSets] at he'
    obtain ⟨u, rfl, -⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he'.symm
    exact hwf.symbolicConditionalAgreement hv hv'
  case conditionalAgreement =>
    intro π π' s b b' c c' τ_i_0 τ τ'_i_0 τ' hr hr'
    obtain ⟨v, hv, he⟩ := back hr
    obtain ⟨v', hv', he'⟩ := back hr'
    simp only [Value.eraseCyclicSets] at he he'
    obtain ⟨u, rfl, -⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he.symm
    obtain ⟨u', rfl, -⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he'.symm
    exact hwf.conditionalAgreement hv hv'

/-- **Growing stored cyclic sets with covered members preserves `Env.WellFormed`.** -/
theorem Env.WellFormed.of_enlarge {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (heq : Env.CyclicSetsEq Ω Ω') (hagree : Ω'.CyclicSetsAgree)
    (hgrow : Env.CyclicSetsGrow Ω Ω') (hcov : Env.EnlargeCovered Γ Ω Ω')
    (hal : Env.AllValidLifetimes Γ Ω') :
    Env.WellFormed D Δ Γ Ω' ad :=
  hwf.of_cyclicSetsEq heq hagree (Env.bindingsWf_of_enlarge hwf.bindingsWf heq hgrow hcov hal)

/-! ### Frozen lifetimes, closed cycles and droppability ignore stored sets -/

mutual
/-- Erasing stored cyclic sets commutes with erasing hidden-loan lifetimes. -/
theorem Value.eraseCyclicSets_eraseHidden :
    ∀ v : Value, v.eraseHiddenLoanLifetimes.eraseCyclicSets =
      v.eraseCyclicSets.eraseHiddenLoanLifetimes
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. | .deadMutBorrow _ _ _ _ _ | .deadShrBorrow _ _ _
  | .bot none _ | .fnPtr .. => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets]
  | .var _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .tuple vs => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Values.eraseCyclicSets_eraseHidden vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .box v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .adt _ _ _ _ _ vs _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Values.eraseCyclicSets_eraseHidden vs]
  | .bot (some v) _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]

theorem Values.eraseCyclicSets_eraseHidden :
    ∀ vs : List Value, Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs) =
      Values.eraseHiddenLoanLifetimes (Values.eraseCyclicSets vs)
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseHiddenLoanLifetimes, Values.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v, Values.eraseCyclicSets_eraseHidden vs]
end

theorem Value.FrozenLifetimes.of_eraseCyclicSets {Γ : LftCtx} {v v' : Value}
    (h : v.FrozenLifetimes Γ) (he : v'.eraseCyclicSets = v.eraseCyclicSets) :
    v'.FrozenLifetimes Γ := by
  unfold Value.FrozenLifetimes at h ⊢
  rwa [Value.eraseCyclicSets_eraseHidden, he, ← Value.eraseCyclicSets_eraseHidden]

theorem Env.eraseCyclicSets_outFrames (Ω : Env) :
    Ω.eraseCyclicSets.outFrames = Ω.outFrames.eraseCyclicSets := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame =>
              simp only [Env.eraseCyclicSets, Env.outFrames, List.map_cons,
                List.dropWhile_cons]
              rfl
          | binding b v =>
              have h := congrArg Env.elems ih
              simp only [Env.eraseCyclicSets, Env.outFrames, List.map_cons,
                List.dropWhile_cons, ↓reduceIte] at h ⊢
              exact congrArg Env.mk h

/-- A binding of `Ω'` has a binding of `Ω` with the same binder and the same
    erasure, when `Ω` and `Ω'` are equal up to stored cyclic sets. -/
theorem Env.CyclicSetsEq.mem_bindings {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω')
    {p' : Binder × Value} (hp : p' ∈ Ω'.bindings) :
    ∃ v, (p'.1, v) ∈ Ω.bindings ∧ p'.2.eraseCyclicSets = v.eraseCyclicSets := by
  have hm : (p'.1, p'.2.eraseCyclicSets) ∈ Ω'.eraseCyclicSets.bindings := by
    rw [Env.eraseCyclicSets_bindings]
    exact List.mem_map.mpr ⟨p', hp, rfl⟩
  rw [← h, Env.eraseCyclicSets_bindings] at hm
  obtain ⟨⟨b, v⟩, hv, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  exact ⟨v, hv, he.symm⟩

/-- `inits_kept` ignores the stored cyclic sets. -/
theorem Value.InitsKept.of_eraseCyclicSets {Γ : BC.LftCtx} {X : Finset Lifetime} {w : Value}
    (h : w.InitsKept Γ X) :
    ∀ {v : Value}, v.eraseCyclicSets = w.eraseCyclicSets → v.InitsKept Γ X := by
  induction h with
  | lit hw =>
      intro v he
      subst hw
      exact .lit (Value.eq_lit_of_eraseCyclicSets he)
  | var hw =>
      intro v he
      subst hw
      obtain ⟨w', hv, -⟩ := Value.eq_var_of_eraseCyclicSets he
      exact .var hv
  | bot hw =>
      intro v he
      subst hw
      obtain ⟨c', hv⟩ := Value.eq_botOpt_of_eraseCyclicSets he
      exact .bot hv
  | fnPtr hw =>
      intro v he
      subst hw
      exact .fnPtr (Value.eq_fnPtr_of_eraseCyclicSets he)
  | deadMutBorrow hw =>
      intro v he
      subst hw
      exact .deadMutBorrow (Value.eq_deadMutBorrow_of_eraseCyclicSets he)
  | deadShrBorrow hw =>
      intro v he
      subst hw
      exact .deadShrBorrow (Value.eq_deadShrBorrow_of_eraseCyclicSets he)
  | cyclicMutLoan hw =>
      intro v he
      subst hw
      obtain ⟨Α', hv⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
      exact .cyclicMutLoan hv
  | cyclicMutBorrow hw =>
      intro v he
      subst hw
      obtain ⟨Α', w', hv⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      exact .cyclicMutBorrow hv
  | cyclicResBorrow hw =>
      intro v he
      subst hw
      obtain ⟨Α', hv⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrow hv
  | shrBorrow hw =>
      intro v he
      subst hw
      exact .shrBorrow (Value.eq_shrBorrow_of_eraseCyclicSets he)
  | tuple hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_tuple_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hu
      exact .tuple hv (fun i hi => ih i (hlen ▸ hi) (hget i hi (hlen ▸ hi)))
  | adt hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hu
      exact .adt hv (fun k hk => ih k (hlen ▸ hk) (hget k hk (hlen ▸ hk)))
  | adtFolded hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hu
      exact .adtFolded hv (fun k hk => ih k (hlen ▸ hk) (hget k hk (hlen ▸ hk)))
  | box hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_box_of_eraseCyclicSets he
      exact .box hv (ih hu)
  | fakeMutLoan hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoan hv (ih hu)
  | shrLoan hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoan hv (ih hu)
  | ifThenElse hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElse hv (ih hu)
  | activatedResBorrow hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrow hv (ih hu)
  | activatedResLoan hw _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoan hv (ih hu)
  | mutBorrow hw hα _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      exact .mutBorrow hv hα (ih hu)
  | mutLoan hw hα =>
      intro v he
      subst hw
      exact .mutLoan (Value.eq_mutLoan_of_eraseCyclicSets he) hα
  | virtualMutLoan hw hα₀ hα =>
      intro v he
      subst hw
      obtain ⟨u, hv, -⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoan hv hα₀ hα
  | resBorrow hw hα hβ =>
      intro v he
      subst hw
      exact .resBorrow (Value.eq_resBorrow_of_eraseCyclicSets he) hα hβ
  | resLoan hw hα hβ _ ih =>
      intro v he
      subst hw
      obtain ⟨u, hv, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      exact .resLoan hv hα hβ (ih hu)
  | cyclicResLoan hw hβ =>
      intro v he
      subst hw
      obtain ⟨Α', w', hv⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoan hv hβ

/-- `lists(Ω)` ignores the stored cyclic sets. -/
theorem Env.CyclicSetsEq.hiddenLists_eq {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Ω'.hiddenLists = Ω.hiddenLists := by
  ext η
  constructor
  · intro hη
    obtain ⟨p', hp', hηp⟩ := Env.mem_hiddenLists.mp hη
    obtain ⟨v, hv, he⟩ := h.mem_bindings hp'
    refine Env.mem_hiddenLists.mpr ⟨(p'.1, v), hv, ?_⟩
    rw [← Value.hiddenLists_eraseCyclicSets, ← he, Value.hiddenLists_eraseCyclicSets]
    exact hηp
  · intro hη
    obtain ⟨p, hp, hηp⟩ := Env.mem_hiddenLists.mp hη
    obtain ⟨v', hv', he⟩ := Env.CyclicSetsEq.mem_bindings (Eq.symm h) hp
    refine Env.mem_hiddenLists.mpr ⟨(p.1, v'), hv', ?_⟩
    rw [← Value.hiddenLists_eraseCyclicSets, ← he, Value.hiddenLists_eraseCyclicSets]
    exact hηp

theorem Env.OuterFramesViewFrozen.of_cyclicSetsEq {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesViewFrozen Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.OuterFramesViewFrozen Γ Ω' := by
  have hout : Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
    unfold Env.CyclicSetsEq
    rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, heq]
  intro x v' hp
  obtain ⟨v, hv, he⟩ := hout.mem_bindings hp
  obtain ⟨hview, hinits⟩ := h x v hv
  rw [heq.hiddenLists_eq]
  exact ⟨Value.toBC_eq_of_eraseCyclicSets he ▸ hview, hinits.of_eraseCyclicSets he⟩

/-- `Env.OuterFramesViewFrozen.of_cyclicSetsEq` for the third conjunct of the framing
    rule. -/
theorem Env.OuterFramesInitsKept.of_cyclicSetsEq {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesInitsKept Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.OuterFramesInitsKept Γ Ω' := by
  have hout : Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
    unfold Env.CyclicSetsEq
    rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, heq]
  intro x v' hp
  obtain ⟨v, hv, he⟩ := hout.mem_bindings hp
  rw [heq.hiddenLists_eq]
  exact (h x v hv).of_eraseCyclicSets he

theorem Env.AnonDroppable.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.AnonDroppable D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω')
    (hal : Env.AllValidLifetimes Γ Ω') :
    Env.AnonDroppable D Δ Γ Ω' := by
  intro b v' hp hb
  obtain ⟨v, hv, he⟩ := heq.mem_bindings hp
  have hval : v'.AllValidLifetimes Γ := hal _ hp
  exact (h hv hb).of_eraseCyclicSets he (Value.CyclicSetsIn.of_allValid hval)
    (Value.AllValidLifetimes.hiddenLists_live hval) le_rfl

theorem Env.ClosedCycles.of_cyclicSetsEq {Ω Ω' : Env} (h : Env.ClosedCycles Ω)
    (heq : Env.CyclicSetsEq Ω Ω') (hagree : Ω'.CyclicSetsAgree) : Env.ClosedCycles Ω' := by
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he.symm
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := h.1 hv
    obtain ⟨w, hw, hew⟩ := EnvRead.cyclicSetsEq hb heq
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hew.symm
    have hA := hagree.1 hr hw
    subst hA
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, u, hw, hpre⟩
  case refine_2 =>
    intro π_b ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs hr
    obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he.symm
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hl, hpre⟩ := h.2 hv
    obtain ⟨w, hw, hew⟩ := EnvRead.cyclicSetsEq hl heq
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hew.symm
    have hA := hagree.2 hw hr
    subst hA
    exact ⟨π_l, vis, β, τ_f, τs', u, hw, hpre⟩

/-! ### A direct enlargement step -/

/-- Reads after the two writes of a direct enlargement step, compared with the read
    at the same path before the step. -/
private theorem two_writes_cases {Ω Ω₁ Ω' : Env} {p₁ p₂ : Path} {o₁ n₁ o₂ n₂ : Value}
    (hr₁ : EnvRead Ω p₁ o₁) (hw₁ : EnvWrite Ω p₁ n₁ Ω₁)
    (hr₂ : EnvRead Ω₁ p₂ o₂) (hw₂ : EnvWrite Ω₁ p₂ n₂ Ω')
    (hc₁ : ∀ e, o₁.childAt e = n₁.childAt e) (he₁ : n₁.eraseCyclicSets = o₁.eraseCyclicSets)
    (hc₂ : ∀ e, o₂.childAt e = n₂.childAt e) (he₂ : n₂.eraseCyclicSets = o₂.eraseCyclicSets)
    {q : Path} {r r' : Value} (hr : EnvRead Ω q r) (hr' : EnvRead Ω' q r') :
    (q ≠ p₁ ∧ q ≠ p₂ ∧ r'.cycleHead = r.cycleHead) ∨
      (q = p₁ ∧ q ≠ p₂ ∧ r'.cycleHead = n₁.cycleHead ∧ r = o₁) ∨ (q = p₂ ∧ r' = n₂) := by
  obtain ⟨pos, P⟩ := q
  obtain ⟨v₁, hv₁, -, heq₂, hne₂⟩ := hw₂.read_back_sameChildren hr₂ hc₂ he₂ hr'
  obtain ⟨v, hv, -, heq₁, hne₁⟩ := hw₁.read_back_sameChildren hr₁ hc₁ he₁ hv₁
  have hvr : v = r := EnvRead.det hv hr
  subst hvr
  by_cases h₂ : (⟨pos, P⟩ : Path) = p₂
  case pos => exact Or.inr (Or.inr ⟨h₂, heq₂ h₂⟩)
  case neg =>
    by_cases h₁ : (⟨pos, P⟩ : Path) = p₁
    case pos =>
      refine Or.inr (Or.inl ⟨h₁, h₂, ?_, ?_⟩)
      case refine_1 => rw [hne₂ h₂, heq₁ h₁]
      case refine_2 =>
        subst h₁
        exact EnvRead.det hv hr₁
    case neg => exact Or.inl ⟨h₁, h₂, (hne₂ h₂).trans (hne₁ h₁)⟩

theorem Env.AllValidLifetimes.envWrite {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {n : Value}
    (hal : Env.AllValidLifetimes Γ Ω) (hw : EnvWrite Ω π n Ω')
    (hn : n.AllValidLifetimes Γ) : Env.AllValidLifetimes Γ Ω' := by
  cases hw with
  | base hlook hwr hΩ =>
      subst hΩ
      intro p hp
      rcases Env.mem_bindings_update _ _ _ _ hp with hp | ⟨hv, w, hmem, hlook'⟩
      case inl => exact hal p hp
      case inr =>
        rw [hlook] at hlook'
        cases hlook'
        rw [hv]
        exact Value.AllValidLifetimes.write (hal _ hmem) hwr hn

section Step

variable {Γ : LftCtx} {Ω Ω₁ Ω' : Env}

/-- The facts a direct EnlargeCyclicSets-Mutable step provides. -/
theorem DirectEnlargeCyclicSets.mutable_facts {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hsub : Α_c ⊆ Α'_c)
    (hwb : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hwl : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω') :
    Env.CyclicSetsGrow Ω Ω' ∧
      ((∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
          ∃ x ∈ Ω.alphaAt Γ π_l, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) →
        Env.EnlargeCovered Γ Ω Ω') := by
  have hl₁ := hwb.enlargeMut_loan_read hb hl
  have cases := fun {q : Path} {r r' : Value} (hr : EnvRead Ω q r) (hr' : EnvRead Ω' q r') =>
    two_writes_cases hb hwb hl₁ hwl
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (by simp [Value.eraseCyclicSets])
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (by simp [Value.eraseCyclicSets]) hr hr'
  refine ⟨⟨?_, ?_⟩, fun hcov => ⟨?_, ?_⟩⟩
  case refine_1 =>
    intro q ℓ' A A' β' τ_p_0' τ_p' τ_c_0' τ_c' c c' hr hr'
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, hro⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2]
    case inr.inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      simp only [Value.cyclicMutBorrow.injEq] at hro
      rw [hh.2.2.2, hro.2.1]
      exact hsub
    case inr.inr => cases hro
  case refine_2 =>
    intro q vis' ℓ' A A' β₀ β' τ_f' τs' c c' hr hr'
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2]
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr => cases hro
  case refine_3 =>
    intro q vis' ℓ' A A' α' τ_f' τs' hr hr' γ hγ
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2] at hγ
      exact Or.inl hγ
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr =>
      simp only [Value.cyclicMutLoan.injEq] at hro
      have hA := hro.2.2.1
      subst hA
      have hr₀ := EnvRead.det (π := q.projs) (pos := q.pos) hr hl
      simp only [Value.cyclicMutLoan.injEq] at hr₀
      have hA₀ := hr₀.2.2.1
      subst hA₀
      by_cases hmem : some γ ∈ A
      case pos => exact Or.inl hmem
      case neg => exact Or.inr (hcov γ hγ hmem)
  case refine_4 =>
    intro q ℓ' A A' β₀ β' τ_f₀' τ_f' τ_p' τs' hr hr' γ hγ
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2] at hγ
      exact Or.inl hγ
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr => cases hro

/-- The facts a direct EnlargeCyclicSets-Reserved step provides. -/
theorem DirectEnlargeCyclicSets.reserved_facts {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Value} {τ_s τ'_s : List BC.Value} {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hsub : Α_c ⊆ Α'_c)
    (hwl : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω') :
    Env.CyclicSetsGrow Ω Ω' ∧
      ((∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
          ∃ x ∈ BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b),
            LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) →
        Env.EnlargeCovered Γ Ω Ω') := by
  have hb₁ := hwl.enlargeRes_borrow_read hl hb
  have cases := fun {q : Path} {r r' : Value} (hr : EnvRead Ω q r) (hr' : EnvRead Ω' q r') =>
    two_writes_cases hl hwl hb₁ hwb
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (by simp [Value.eraseCyclicSets])
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (by simp [Value.eraseCyclicSets]) hr hr'
  refine ⟨⟨?_, ?_⟩, fun hcov => ⟨?_, ?_⟩⟩
  case refine_1 =>
    intro q ℓ' A A' β' τ_p_0' τ_p' τ_c_0' τ_c' c c' hr hr'
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2]
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr => cases hro
  case refine_2 =>
    intro q vis' ℓ' A A' β₀' β' τ_f' τs' c c' hr hr'
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, hro⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2]
    case inr.inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      simp only [Value.cyclicResLoan.injEq] at hro
      rw [hh.2.2.2, hro.2.2.1]
      exact hsub
    case inr.inr => cases hro
  case refine_3 =>
    intro q vis' ℓ' A A' α' τ_f' τs' hr hr' γ hγ
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2] at hγ
      exact Or.inl hγ
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr => cases hro
  case refine_4 =>
    intro q ℓ' A A' β₀' β' τ_f₀' τ_f' τ_p' τs' hr hr' γ hγ
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2] at hγ
      exact Or.inl hγ
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr =>
      simp only [Value.cyclicResBorrow.injEq] at hro
      obtain ⟨-, hA, hβ₀, -⟩ := hro
      subst hA hβ₀
      have hr₀ := EnvRead.det (π := q.projs) (pos := q.pos) hr hb
      simp only [Value.cyclicResBorrow.injEq] at hr₀
      have hA₀ := hr₀.2.1
      subst hA₀
      by_cases hmem : some γ ∈ A
      case pos => exact Or.inl hmem
      case neg => exact Or.inr (hcov γ hγ hmem)

theorem DirectEnlargeCyclicSets.cyclicSetsGrow (h : DirectEnlargeCyclicSets Γ Ω Ω') :
    Env.CyclicSetsGrow Ω Ω' := by
  cases h with
  | mutable hb hl hsub _ hwb hwl =>
      exact (DirectEnlargeCyclicSets.mutable_facts (Γ := Γ) hb hl hsub hwb hwl).1
  | reserved hl hb hsub _ hwl hwb =>
      exact (DirectEnlargeCyclicSets.reserved_facts (Γ := Γ) hl hb hsub hwl hwb).1

/-- A direct step keeps every stored lifetime valid: the new sets are valid by the
    rule's premise. -/
theorem DirectEnlargeCyclicSets.allValidLifetimes (h : DirectEnlargeCyclicSets Γ Ω Ω')
    (hal : Env.AllValidLifetimes Γ Ω) : Env.AllValidLifetimes Γ Ω' := by
  cases h with
  | mutable hb hl _ hvalid hwb hwl =>
      obtain ⟨hβ, -, hτp, hτc, hvc⟩ := hal.read hb
      have hal₁ := hal.envWrite hwb ⟨hβ, hvalid, hτp, hτc, hvc⟩
      obtain ⟨hα, -, hτf, hτs⟩ := hal₁.read (hwb.enlargeMut_loan_read hb hl)
      exact hal₁.envWrite hwl ⟨hα, hvalid, hτf, hτs⟩
  | reserved hl hb _ hvalid hwl hwb =>
      obtain ⟨hβ₀, hβ, -, hvc, hτf, hτs⟩ := hal.read hl
      have hal₁ := hal.envWrite hwl ⟨hβ₀, hβ, hvalid, hvc, hτf, hτs⟩
      obtain ⟨hβ₀', hβ_b, -, hτb, hτp, hτs'⟩ := hal₁.read (hwl.enlargeRes_borrow_read hl hb)
      exact hal₁.envWrite hwb ⟨hβ₀', hβ_b, hvalid, hτb, hτp, hτs'⟩

end Step

theorem Env.CyclicSetsGrow.refl (Ω : Env) : Env.CyclicSetsGrow Ω Ω := by
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro π ℓ A A' β τ_p_0 τ_p τ_c_0 τ_c c c' hr hr'
    obtain ⟨pos, P⟩ := π
    have he := EnvRead.det hr hr'
    simp only [Value.cyclicMutBorrow.injEq] at he
    rw [he.2.1]
  case refine_2 =>
    intro π vis ℓ A A' β₀ β τ_f τs c c' hr hr'
    obtain ⟨pos, P⟩ := π
    have he := EnvRead.det hr hr'
    simp only [Value.cyclicResLoan.injEq] at he
    rw [he.2.2.1]

theorem Env.CyclicSetsGrow.trans {Ω Ω₁ Ω₂ : Env} (h₁ : Env.CyclicSetsGrow Ω Ω₁)
    (h₂ : Env.CyclicSetsGrow Ω₁ Ω₂) (heq : Env.CyclicSetsEq Ω Ω₁) :
    Env.CyclicSetsGrow Ω Ω₂ := by
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro π ℓ A A' β τ_p_0 τ_p τ_c_0 τ_c c c' hr hr'
    obtain ⟨w, hw, he⟩ := EnvRead.cyclicSetsEq hr heq
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A₁, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he.symm
    exact (h₁.1 hr hw).trans (h₂.1 hw hr')
  case refine_2 =>
    intro π vis ℓ A A' β₀ β τ_f τs c c' hr hr'
    obtain ⟨w, hw, he⟩ := EnvRead.cyclicSetsEq hr heq
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A₁, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he.symm
    exact (h₁.2 hr hw).trans (h₂.2 hw hr')

theorem EnlargeCyclicSets.cyclicSetsGrow {Γ : LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') : Env.CyclicSetsGrow Ω Ω' := by
  induction h with
  | refl => exact Env.CyclicSetsGrow.refl _
  | tail hprev hstep ih =>
      exact ih.trans hstep.cyclicSetsGrow (EnlargeCyclicSets.cyclicSetsEq hprev)

theorem EnlargeCyclicSets.allValidLifetimes {Γ : LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') (hal : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ Ω' :=
  EnlargeCyclicSets.preserve (P := Env.AllValidLifetimes Γ)
    (fun hd hal => hd.allValidLifetimes hal) h hal

/-! ### Preservation of the invariants -/

/-- **`Γ ⊢ Ω ≈_cyclic Ω'` preserves `Env.WellFormedAndLive`**, provided the new
    members of every anchor's set are covered at that anchor in `Ω`
    (`Env.EnlargeCovered`). -/
theorem EnlargeCyclicSets.preserves_wellFormedAndLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {ad : Bool} (h : EnlargeCyclicSets Γ Ω Ω')
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) (hcov : Env.EnlargeCovered Γ Ω Ω') :
    Env.WellFormedAndLive D Δ Γ Ω' ad := by
  have heq := h.cyclicSetsEq
  have hagree := (h.readsBack_agree hwf.cyclicSetsAgree
    (fun h₁ h₂ h₃ h₄ => hwf.loanUnique h₁ h₂ h₃ h₄)
    (fun h₁ h₂ h₃ h₄ => hwf.borrowUnique h₁ h₂ h₃ h₄)).2
  exact
    { toWellFormed :=
        hwf.toWellFormed.of_enlarge heq hagree h.cyclicSetsGrow hcov
          (h.allValidLifetimes hwf.allLive)
      allLive := h.allValidLifetimes hwf.allLive }

/-- `hidden_wf` ignores the stored cyclic sets. -/
theorem Env.HiddenWf.of_cyclicSetsEq {Γ : LftCtx} {Ω Ω' : Env} (h : Env.HiddenWf Γ Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.HiddenWf Γ Ω' := by
  refine h.transferLists id ?_ (fun _ _ he => he) ?_
  · intro π T n c a t u η p hr
    cases hr with
    | base hl hr =>
        obtain ⟨v₀, hl₀, hv⟩ := heq.symm.lookup hl
        have h1 := hr.eraseCyclicSets
        rw [hv] at h1
        obtain ⟨r', hr', he⟩ := Read.of_eraseCyclicSets h1
        cases r' with
        | adt T' n' c' a' t' u' η' p' =>
            simp only [Value.eraseCyclicSets, Value.adt.injEq] at he
            obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl⟩ := he
            exact ⟨_, _, _, _, _, _, _, .base hl₀ hr'⟩
        | bot ov τ =>
            cases ov with
            | none => simp [Value.eraseCyclicSets] at he
            | some w => simp [Value.eraseCyclicSets] at he
        | _ => simp [Value.eraseCyclicSets] at he
  · intro x v hm
    obtain ⟨v₀, hm₀, he⟩ := heq.mem_bindings hm
    rw [Value.toBC_eq_of_eraseCyclicSets he]
    exact h.2.2 x v₀ hm₀

/-- **`Γ ⊢ Ω ≈_cyclic Ω'` preserves the simulation invariant** and the BC view,
    provided the new members of every anchor's set are covered at that anchor in
    `Ω` (`Env.EnlargeCovered`). -/
theorem EnlargeCyclicSets.preserves_simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : EnlargeCyclicSets Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hcov : Env.EnlargeCovered Γ Ω Ω') :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  obtain ⟨⟨hwf, hanon, hview, hkept, hhid⟩, hclosed, hacyc⟩ := hinv
  have heq := h.cyclicSetsEq
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω := hwf
  have hagree := (h.readsBack_agree hwf'.cyclicSetsAgree
    (fun h₁ h₂ h₃ h₄ => hwf'.loanUnique h₁ h₂ h₃ h₄)
    (fun h₁ h₂ h₃ h₄ => hwf'.borrowUnique h₁ h₂ h₃ h₄)).2
  have hclosed' : Env.ClosedCycles Ω := hclosed
  have hacyc' : Ω.BorrowDepAcyclic := hacyc
  refine ⟨⟨⟨?_, hanon.of_cyclicSetsEq heq (h.allValidLifetimes hwf'.allLive),
    Env.OuterFramesViewFrozen.of_cyclicSetsEq hview heq,
    Env.OuterFramesInitsKept.of_cyclicSetsEq hkept heq,
    Env.HiddenWf.of_cyclicSetsEq hhid heq⟩, ?_, ?_⟩, heq.toBC.symm⟩
  case refine_1 => exact h.preserves_wellFormedAndLive hwf' hcov
  case refine_2 => exact hclosed'.of_cyclicSetsEq heq hagree
  case refine_3 =>
    exact Env.BorrowBound.acyclic_of_origin
      (Env.BorrowBound.enlargeCyclicSets h (Env.borrowBound_self Ω)) hacyc'

/-- The direct-step form of `EnlargeCyclicSets.preserves_simInvariant`. -/
theorem DirectEnlargeCyclicSets.preserves_simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : DirectEnlargeCyclicSets Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hcov : Env.EnlargeCovered Γ Ω Ω') :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (EnlargeCyclicSets.single h).preserves_simInvariant hinv hcov

/-- The direct-step form of `EnlargeCyclicSets.preserves_wellFormedAndLive`. -/
theorem DirectEnlargeCyclicSets.preserves_wellFormedAndLive {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {ad : Bool}
    (h : DirectEnlargeCyclicSets Γ Ω Ω') (hwf : Env.WellFormedAndLive D Δ Γ Ω ad)
    (hcov : Env.EnlargeCovered Γ Ω Ω') : Env.WellFormedAndLive D Δ Γ Ω' ad :=
  (EnlargeCyclicSets.single h).preserves_wellFormedAndLive hwf hcov

/-- EnlargeCyclicSets-Mutable preserves the simulation invariant when every new
    member of the pair's set is covered at the cyclic mutable loan (the anchor),
    i.e. lies below a live member of `Ω.alphaAt Γ π_l`. -/
theorem DirectEnlargeCyclicSets.mutable_preserves_simInvariant {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hsub : Α_c ⊆ Α'_c) (hvalid : ∀ γ ∈ Α'_c, BC.LftLiveOpt Γ γ)
    (hwb : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hwl : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : ∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
      ∃ x ∈ Ω.alphaAt Γ π_l, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (DirectEnlargeCyclicSets.mutable hb hl hsub hvalid hwb hwl).preserves_simInvariant hinv
    ((DirectEnlargeCyclicSets.mutable_facts hb hl hsub hwb hwl).2 hcov)

/-- EnlargeCyclicSets-Reserved preserves the simulation invariant when every new
    member of the pair's set is covered at the cyclic reserved borrow (the anchor),
    i.e. lies below a live member of `filterLe β₀ (Ω.alphaAt Γ π_b)`. -/
theorem DirectEnlargeCyclicSets.reserved_preserves_simInvariant {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Value} {τ_s τ'_s : List BC.Value} {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hsub : Α_c ⊆ Α'_c) (hvalid : ∀ γ ∈ Α'_c, BC.LftLiveOpt Γ γ)
    (hwl : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : ∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
      ∃ x ∈ BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b),
        LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (DirectEnlargeCyclicSets.reserved hl hb hsub hvalid hwl hwb).preserves_simInvariant hinv
    ((DirectEnlargeCyclicSets.reserved_facts hl hb hsub hwl hwb).2 hcov)

end BorrowCheck.LLBCA

end
