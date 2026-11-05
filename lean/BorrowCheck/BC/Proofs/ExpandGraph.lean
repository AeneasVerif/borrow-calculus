/-
  The structural function `Value.expandFn` is an expansion (`Value.Expand`,
  doc/BC/14-statements.typ, symbolic value expansion). It is not the only one:
  `Expand-FnPtr` may capture lifetimes of layout annotations, so the other expansions
  only agree with it up to their layout annotations
  (`BorrowCheck.BC.Proofs.ExpandAnnotations`).
-/
module

public import BorrowCheck.BC.Proofs.Expand
public import BorrowCheck.BC.Proofs.HR.LCv

@[expose] public section

namespace BorrowCheck.BC

/-- Closing back the opened expansion of a function-pointer component gives its
    structural expansion, provided the opening lifetimes are fresh. -/
private theorem closeBody_expandFn_openBody {s : SymbolId} {b : Bool} {βs : List Lifetime}
    (hnd : βs.Nodup) {τ : Value} (h : ∀ β ∈ βs, β ∉ τ.fullLifetimes) :
    ((τ.openBody (βs.map some)).expandFn s b).closeBody βs = τ.expandFn s b := by
  rw [Value.openBody, Value.openLft_expand, ← Value.openBody]
  exact Value.closeBody_openBody hnd
    (fun β hβ hm => h β hβ (Value.fullLifetimes_expand s b τ β hm))

/-- A component of a function pointer has no lifetime fresh for the pointer. -/
private theorem fresh_component {n : Nat} {βs : List Lifetime} {C : List LftVarConstraint}
    {τs : List Value} {τ₀ : Value} (hf : Fresh n βs (Value.fnPtr n C τs τ₀).fullLifetimes) :
    (∀ k (hk : k < τs.length), ∀ β ∈ βs, β ∉ τs[k].fullLifetimes) ∧
      ∀ β ∈ βs, β ∉ τ₀.fullLifetimes := by
  have hnot : ∀ β ∈ βs, β ∉ (Value.fnPtr n C τs τ₀).fullLifetimes := by
    intro β hβ hm
    have : β ∈ βs.toFinset ∩ (Value.fnPtr n C τs τ₀).fullLifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, hm⟩
    rw [hf.2.2] at this
    exact Finset.notMem_empty β this
  refine ⟨fun k hk β hβ hm => hnot β hβ ?_, fun β hβ hm => hnot β hβ ?_⟩
  · simp only [Value.fullLifetimes, Finset.mem_union]
    exact Or.inl (Or.inr (Values.mem_foldl_fullLifetimes (List.getElem_mem hk) hm))
  · simp only [Value.fullLifetimes, Finset.mem_union]
    exact Or.inr hm

/-- The structural expansion of a value closed outside its layout annotations is
    an expansion (the rules only relate free lifetimes). -/
theorem Value.Expand.expandFn (s : SymbolId) (b : Bool) (τ : Value) (hlc : τ.LCv []) :
    Value.Expand s b τ (τ.expandFn s b) := by
  induction hsz : τ.size using Nat.strong_induction_on generalizing τ with
  | _ N ih =>
  subst hsz
  have ih' : ∀ τ₁ : Value, τ₁.size < τ.size → τ₁.LCv [] →
      Value.Expand s b τ₁ (τ₁.expandFn s b) := fun τ₁ hlt h₁ => ih _ hlt τ₁ h₁ rfl
  have hlist : ∀ (τs : List Value), Values.size τs < τ.size → Values.LCv [] τs →
      ∀ i (hi : i < τs.length),
        Value.Expand s b τs[i] ((τs.map (Value.expandFn s b))[i]'(by simpa only [List.length_map] using hi)) := by
    intro τs hlt hl i hi
    rw [List.getElem_map]
    exact ih' _ (lt_of_lt_of_le (Values.size_getElem_lt hi) hlt.le)
      (Values.LCv_iff.mp hl _ (List.getElem_mem hi))
  cases τ with
  | lit τ_lit => rw [Value.expandFn]; exact .lit rfl rfl
  | var a => rw [Value.expandFn]; exact .var rfl rfl
  | tuple τs =>
      simp only [Value.LCv] at hlc
      rw [Value.expandFn]
      exact .tuple rfl rfl (by simp only [List.length_map])
        (hlist τs (by simp only [Value.size]; omega) hlc)
  | mutBorrow α τ_p τ_c =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Value.expandFn]
      exact .mutBorrow rfl rfl (ih' _ (by simp only [Value.size]; omega) hlc.2.1)
        (ih' _ (by simp only [Value.size]; omega) hlc.2.2)
  | shrBorrow α τ₀ =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Value.expandFn]
      exact .shrBorrow rfl rfl (ih' _ (by simp only [Value.size]; omega) hlc.2)
  | mutLoan α τ₀ =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Value.expandFn]
      exact .mutLoan rfl rfl (ih' _ (by simp only [Value.size]; omega) hlc.2)
  | shrLoan α τ₀ =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Value.expandFn]
      exact .shrLoan rfl rfl (ih' _ (by simp only [Value.size]; omega) hlc.2)
  | resBorrow α τ_p β τ_f =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.2.2.1
      rw [Value.expandFn]
      exact .resBorrow rfl rfl (ih' _ (by simp only [Value.size]; omega) hlc.2.1)
        (ih' _ (by simp only [Value.size]; omega) hlc.2.2.2)
  | resLoan α τ_p τ_c β τ_f =>
      simp only [Value.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.2.2.2.1
      rw [Value.expandFn]
      exact .resLoan rfl rfl (ih' _ (by simp only [Value.size]; omega) hlc.2.1)
        (ih' _ (by simp only [Value.size]; omega) hlc.2.2.1)
        (ih' _ (by simp only [Value.size]; omega) hlc.2.2.2.2)
  | box τ₀ =>
      simp only [Value.LCv] at hlc
      rw [Value.expandFn]
      exact .box rfl rfl (ih' _ (by simp only [Value.size]; omega) hlc)
  | adt T αs τs =>
      simp only [Value.LCv] at hlc
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hlc.1
      rw [Value.expandFn]
      exact .adt rfl rfl (by simp only [List.length_map])
        (hlist τs (by simp only [Value.size]; omega) hlc.2)
  | cons T n τs υs =>
      simp only [Value.LCv] at hlc
      rw [Value.expandFn]
      exact .cons rfl rfl (by simp only [List.length_map])
        (hlist υs (by simp only [Value.size]; omega) hlc)
  | bot τ₀ =>
      rw [Value.expandFn]
      exact .bot rfl rfl
  | fnPtr n C τs τ₀ =>
      simp only [Value.LCv] at hlc
      obtain ⟨βs, hfresh⟩ := Fresh.exists (Value.fnPtr n C τs τ₀).fullLifetimes n
      obtain ⟨hfs, hf₀⟩ := fresh_component hfresh
      have hlen : (βs.map some).length = n := by
        simpa only [List.length_map] using hfresh.1
      rw [Value.expandFn]
      refine .fnPtr (τs'' := τs.map fun τ => (τ.openBody (βs.map some)).expandFn s b)
        (τ''₀ := (τ₀.openBody (βs.map some)).expandFn s b) rfl rfl
        (hfresh.mono (Value.lifetimes_subset_fullLifetimes _))
        (by simp only [List.length_map]) (by simp only [List.length_map]) ?_ ?_ ?_ ?_
      · intro k hk
        rw [List.getElem_map]
        refine ih' _ ?_ (Value.LCv_openBody hlen
          (Values.LCv_iff.mp hlc.2.1 _ (List.getElem_mem hk)))
        rw [Value.size_openBody]
        have := Values.size_getElem_lt hk
        simp only [Value.size]
        omega
      · intro k hk
        simp only [List.getElem_map]
        exact (closeBody_expandFn_openBody hfresh.2.1 (hfs k hk)).symm
      · refine ih' _ ?_ (Value.LCv_openBody hlen hlc.2.2)
        rw [Value.size_openBody]
        simp only [Value.size]
        omega
      · exact (closeBody_expandFn_openBody hfresh.2.1 hf₀).symm
  | symbolic s' τ_lit => rw [Value.expandFn]; exact .symbolic rfl rfl
  | ifThenElse s' τ₀ τ₁ =>
      simp only [Value.LCv] at hlc
      by_cases hs : s = s'
      · subst hs
        cases b with
        | true =>
            simp only [Value.expandFn, ↓reduceIte]
            exact .ifThenElseTrue rfl rfl (ih' _ (by simp only [Value.size]; omega) hlc.1)
        | false =>
            simp only [Value.expandFn, ↓reduceIte, Bool.false_eq_true]
            exact .ifThenElseFalse rfl rfl (ih' _ (by simp only [Value.size]; omega) hlc.2)
      · simp only [Value.expandFn, hs, ↓reduceIte]
        exact .ifThenElseOther rfl hs rfl (ih' _ (by simp only [Value.size]; omega) hlc.1)
          (ih' _ (by simp only [Value.size]; omega) hlc.2)

/-- The structural expansion of an environment closed outside its layout
    annotations is an expansion. -/
theorem Env.Expand.expandFn (s : SymbolId) (b : Bool) (Ω : Env)
    (hlc : ∀ p ∈ Ω.bindings, p.2.LCv []) : Env.Expand s b Ω (Ω.expandFn s b) := by
  obtain ⟨bs⟩ := Ω
  simp only [Env.Expand, Env.expandFn]
  induction bs with
  | nil => exact List.Forall₂.nil
  | cons p bs ih =>
      refine List.Forall₂.cons ⟨rfl, Value.Expand.expandFn s b p.2 (hlc p (by simp))⟩
        (ih (fun q hq => hlc q (List.mem_cons_of_mem _ hq)))

end BorrowCheck.BC

end
