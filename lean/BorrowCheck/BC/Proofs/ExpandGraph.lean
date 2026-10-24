/-
  The expansion relation `Value.Expand` is the graph of the structural function
  `Value.expandFn` (doc/BC/14-statements.typ, symbolic value expansion).
-/
module

public import BorrowCheck.BC.Proofs.Expand
public import BorrowCheck.BC.Proofs.HR.LCv

@[expose] public section

namespace BorrowCheck.BC

/-- Closing back the opened expansion of a function-pointer component gives its
    structural expansion, provided the opening lifetimes are fresh. -/
private theorem closeBody_expandFn_openBody {s : SymbolId} {b : Bool} {βs : List Lifetime}
    (hnd : βs.Nodup) {τ : Value} (h : ∀ β ∈ βs, β ∉ τ.allLifetimes) :
    ((τ.openBody (βs.map some)).expandFn s b).closeBody βs = τ.expandFn s b := by
  rw [Value.openBody, Value.openLft_expand, ← Value.openBody]
  exact Value.closeBody_openBody hnd
    (fun β hβ hm => h β hβ (Value.allLifetimes_expand s b τ β hm))

/-- A component of a function pointer has no lifetime fresh for the pointer. -/
private theorem fresh_component {n : Nat} {βs : List Lifetime} {C : List LftVarConstraint}
    {τs : List Value} {τ₀ : Value} (hf : Fresh n βs (Value.fnPtr n C τs τ₀).allLifetimes) :
    (∀ k (hk : k < τs.length), ∀ β ∈ βs, β ∉ τs[k].allLifetimes) ∧
      ∀ β ∈ βs, β ∉ τ₀.allLifetimes := by
  have hnot : ∀ β ∈ βs, β ∉ (Value.fnPtr n C τs τ₀).allLifetimes := by
    intro β hβ hm
    have : β ∈ βs.toFinset ∩ (Value.fnPtr n C τs τ₀).allLifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, hm⟩
    rw [hf.2.2] at this
    exact Finset.notMem_empty β this
  refine ⟨fun k hk β hβ hm => hnot β hβ ?_, fun β hβ hm => hnot β hβ ?_⟩
  · simp only [Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inr (Values.mem_foldl_allLifetimes (List.getElem_mem hk) hm))
  · simp only [Value.allLifetimes, Finset.mem_union]
    exact Or.inr hm

/-- Every expansion is the structural expansion. -/
theorem Value.Expand.eq_expandFn {s : SymbolId} {b : Bool} {τ τ' : Value}
    (h : Value.Expand s b τ τ') : τ' = τ.expandFn s b := by
  induction h with
  | lit h h' => subst h h'; rw [Value.expandFn]
  | var h h' => subst h h'; rw [Value.expandFn]
  | tuple h h' hlen _ ih =>
      subst h h'
      simp only [Value.expandFn, Value.tuple.injEq]
      apply List.ext_getElem (by simpa only [List.length_map] using hlen.symm)
      intro i h₁ h₂
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using h₂)
  | mutBorrow h h' _ _ ihp ihc => subst h h'; simp only [Value.expandFn, ihp, ihc]
  | shrBorrow h h' _ ih => subst h h'; simp only [Value.expandFn, ih]
  | resBorrow h h' _ _ ihp ihf => subst h h'; simp only [Value.expandFn, ihp, ihf]
  | box h h' _ ih => subst h h'; simp only [Value.expandFn, ih]
  | adt h h' hlen _ ih =>
      subst h h'
      simp only [Value.expandFn, Value.adt.injEq, true_and]
      apply List.ext_getElem (by simpa only [List.length_map] using hlen.symm)
      intro i h₁ h₂
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using h₂)
  | cons h h' hlen _ ih =>
      subst h h'
      simp only [Value.expandFn, Value.cons.injEq, true_and]
      apply List.ext_getElem (by simpa only [List.length_map] using hlen.symm)
      intro i h₁ h₂
      simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using h₂)
  | mutLoan h h' _ ih => subst h h'; simp only [Value.expandFn, ih]
  | shrLoan h h' _ ih => subst h h'; simp only [Value.expandFn, ih]
  | resLoan h h' _ _ _ ihp ihc ihf => subst h h'; simp only [Value.expandFn, ihp, ihc, ihf]
  | bot h h' => subst h h'; rw [Value.expandFn]
  | @fnPtr τ τ' n C τs τs' τs'' τ₀ τ'₀ τ''₀ βs h h' hfresh hlen hlen' _ hclose _ hclose₀ ihs ih =>
      subst h h'
      obtain ⟨hfs, hf₀⟩ := fresh_component hfresh
      simp only [Value.expandFn, Value.fnPtr.injEq, true_and]
      refine ⟨?_, ?_⟩
      · apply List.ext_getElem (by simpa only [List.length_map] using hlen'.symm)
        intro i h₁ h₂
        have hi : i < τs.length := by simpa only [List.length_map] using h₂
        rw [List.getElem_map, hclose i hi, ihs i hi]
        exact closeBody_expandFn_openBody hfresh.2.1 (hfs i hi)
      · rw [hclose₀, ih]
        exact closeBody_expandFn_openBody hfresh.2.1 hf₀
  | symbolic h h' => subst h h'; rw [Value.expandFn]
  | ifThenElseTrue h hb _ ih =>
      subst h hb
      simp only [Value.expandFn, ↓reduceIte, ih]
  | ifThenElseFalse h hb _ ih =>
      subst h hb
      simp only [Value.expandFn, ↓reduceIte, Bool.false_eq_true, ih]
  | ifThenElseOther h hs h' _ _ ih₀ ih₁ =>
      subst h h'
      simp only [Value.expandFn, hs, ↓reduceIte, ih₀, ih₁]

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
      obtain ⟨βs, hfresh⟩ := Fresh.exists (Value.fnPtr n C τs τ₀).allLifetimes n
      obtain ⟨hfs, hf₀⟩ := fresh_component hfresh
      have hlen : (βs.map some).length = n := by
        simpa only [List.length_map] using hfresh.1
      rw [Value.expandFn]
      refine .fnPtr (τs'' := τs.map fun τ => (τ.openBody (βs.map some)).expandFn s b)
        (τ''₀ := (τ₀.openBody (βs.map some)).expandFn s b) rfl rfl hfresh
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

/-- `Value.Expand` is, on values closed outside their layout annotations, the
    graph of `Value.expandFn`. -/
theorem Value.Expand.iff_eq_expandFn {s : SymbolId} {b : Bool} {τ τ' : Value}
    (hlc : τ.LCv []) : Value.Expand s b τ τ' ↔ τ' = τ.expandFn s b :=
  ⟨Value.Expand.eq_expandFn, fun h => h ▸ Value.Expand.expandFn s b τ hlc⟩

/-- Every expansion of an environment is its structural expansion. -/
theorem Env.Expand.eq_expandFn {s : SymbolId} {b : Bool} {Ω Ω' : Env}
    (h : Env.Expand s b Ω Ω') : Ω' = Ω.expandFn s b := by
  obtain ⟨bs⟩ := Ω
  obtain ⟨bs'⟩ := Ω'
  simp only [Env.Expand] at h
  simp only [Env.expandFn, Env.mk.injEq]
  induction h with
  | nil => rfl
  | cons hp _ ih =>
      obtain ⟨hx, hτ⟩ := hp
      rw [List.map_cons, ← ih]
      congr 1
      exact Prod.ext hx.symm (Value.Expand.eq_expandFn hτ)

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
