/-
  The structural function `Ty.expandFn` is an expansion (`Ty.Expand`,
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
private theorem closeBody_expandFn_openBody {s : SymbolicId} {b : Bool} {βs : List Lifetime}
    (hnd : βs.Nodup) {τ : Ty} (h : ∀ β ∈ βs, β ∉ τ.fullLifetimes) :
    ((τ.open (βs.map some)).expandFn s b).close βs = τ.expandFn s b := by
  rw [Ty.openLft_expand]
  exact Ty.closeBody_openBody hnd
    (fun β hβ hm => h β hβ (Ty.fullLifetimes_expand s b τ β hm))

/-- A component of a function pointer has no lifetime fresh for the pointer. -/
private theorem fresh_component {n : Nat} {βs : List Lifetime} {C : List LftVarConstraint}
    {τs : List Ty} {τ₀ : Ty} (hf : Fresh n βs (Ty.fnPtr n C τs τ₀).fullLifetimes) :
    (∀ k (hk : k < τs.length), ∀ β ∈ βs, β ∉ τs[k].fullLifetimes) ∧
      ∀ β ∈ βs, β ∉ τ₀.fullLifetimes := by
  have hnot : ∀ β ∈ βs, β ∉ (Ty.fnPtr n C τs τ₀).fullLifetimes := by
    intro β hβ hm
    have : β ∈ βs.toFinset ∩ (Ty.fnPtr n C τs τ₀).fullLifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, hm⟩
    rw [hf.2.2] at this
    exact Finset.notMem_empty β this
  refine ⟨fun k hk β hβ hm => hnot β hβ ?_, fun β hβ hm => hnot β hβ ?_⟩
  · simp only [Ty.fullLifetimes, Finset.mem_union]
    exact Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes (List.getElem_mem hk) hm))
  · simp only [Ty.fullLifetimes, Finset.mem_union]
    exact Or.inr hm

/-- The structural expansion of a value closed outside its layout annotations is
    an expansion (the rules only relate free lifetimes). -/
theorem Ty.Expand.expandFn (s : SymbolicId) (b : Bool) (τ : Ty) (hlc : τ.LCv []) :
    Ty.Expand s b τ (τ.expandFn s b) := by
  induction hsz : τ.size using Nat.strong_induction_on generalizing τ with
  | _ N ih =>
  subst hsz
  have ih' : ∀ τ₁ : Ty, τ₁.size < τ.size → τ₁.LCv [] →
      Ty.Expand s b τ₁ (τ₁.expandFn s b) := fun τ₁ hlt h₁ => ih _ hlt τ₁ h₁ rfl
  have hlist : ∀ (τs : List Ty), Tys.size τs < τ.size → Tys.LCv [] τs →
      ∀ i (hi : i < τs.length),
        Ty.Expand s b τs[i] ((τs.map (Ty.expandFn s b))[i]'(by simpa only [List.length_map] using hi)) := by
    intro τs hlt hl i hi
    rw [List.getElem_map]
    exact ih' _ (lt_of_lt_of_le (Tys.size_getElem_lt hi) hlt.le)
      (Tys.LCv_iff.mp hl _ (List.getElem_mem hi))
  cases τ with
  | lit τ_lit => rw [Ty.expandFn]; exact .lit rfl rfl
  | var a => rw [Ty.expandFn]; exact .var rfl rfl
  | tuple τs =>
      simp only [Ty.LCv] at hlc
      rw [Ty.expandFn]
      exact .tuple rfl rfl (by simp only [List.length_map])
        (hlist τs (by simp only [Ty.size]; omega) hlc)
  | mutBorrow α τ_p τ_c =>
      simp only [Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Ty.expandFn]
      exact .mutBorrow rfl rfl (ih' _ (by simp only [Ty.size]; omega) hlc.2.1)
        (ih' _ (by simp only [Ty.size]; omega) hlc.2.2)
  | shrBorrow α τ₀ =>
      simp only [Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Ty.expandFn]
      exact .shrBorrow rfl rfl (ih' _ (by simp only [Ty.size]; omega) hlc.2)
  | mutLoan α τ₀ =>
      simp only [Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Ty.expandFn]
      exact .mutLoan rfl rfl (ih' _ (by simp only [Ty.size]; omega) hlc.2)
  | shrLoan α τ₀ =>
      simp only [Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Ty.expandFn]
      exact .shrLoan rfl rfl (ih' _ (by simp only [Ty.size]; omega) hlc.2)
  | resBorrow α τ_p β τ_f =>
      simp only [Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.2.2.1
      rw [Ty.expandFn]
      exact .resBorrow rfl rfl (ih' _ (by simp only [Ty.size]; omega) hlc.2.1)
        (ih' _ (by simp only [Ty.size]; omega) hlc.2.2.2)
  | resLoan α τ_p τ_c β τ_f =>
      simp only [Ty.LCv] at hlc
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨c, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.2.2.2.1
      rw [Ty.expandFn]
      exact .resLoan rfl rfl (ih' _ (by simp only [Ty.size]; omega) hlc.2.1)
        (ih' _ (by simp only [Ty.size]; omega) hlc.2.2.1)
        (ih' _ (by simp only [Ty.size]; omega) hlc.2.2.2.2)
  | box τ₀ =>
      simp only [Ty.LCv] at hlc
      rw [Ty.expandFn]
      exact .box rfl rfl (ih' _ (by simp only [Ty.size]; omega) hlc)
  | adt T αs τs =>
      simp only [Ty.LCv] at hlc
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hlc.1
      rw [Ty.expandFn]
      exact .adt rfl rfl (by simp only [List.length_map])
        (hlist τs (by simp only [Ty.size]; omega) hlc.2)
  | cons T n τs υs =>
      simp only [Ty.LCv] at hlc
      rw [Ty.expandFn]
      exact .cons rfl rfl (by simp only [List.length_map])
        (hlist υs (by simp only [Ty.size]; omega) hlc)
  | bot τ₀ =>
      rw [Ty.expandFn]
      exact .bot rfl rfl
  | fnPtr n C τs τ₀ =>
      simp only [Ty.LCv] at hlc
      obtain ⟨βs, hfresh⟩ := Fresh.exists (Ty.fnPtr n C τs τ₀).fullLifetimes n
      obtain ⟨hfs, hf₀⟩ := fresh_component hfresh
      have hlen : (βs.map some).length = n := by
        simpa only [List.length_map] using hfresh.1
      rw [Ty.expandFn]
      refine .fnPtr (τs'' := τs.map fun τ => (τ.open (βs.map some)).expandFn s b)
        (τ''₀ := (τ₀.open (βs.map some)).expandFn s b) rfl rfl
        (hfresh.mono (Ty.lifetimes_subset_fullLifetimes _))
        (by simp only [List.length_map]) (by simp only [List.length_map]) ?_ ?_ ?_ ?_
      · intro k hk
        rw [List.getElem_map]
        refine ih' _ ?_ (Ty.LCv_openBody hlen
          (Tys.LCv_iff.mp hlc.2.1 _ (List.getElem_mem hk)))
        rw [Ty.size_openBody]
        have := Tys.size_getElem_lt hk
        simp only [Ty.size]
        omega
      · intro k hk
        simp only [List.getElem_map]
        exact (closeBody_expandFn_openBody hfresh.2.1 (hfs k hk)).symm
      · refine ih' _ ?_ (Ty.LCv_openBody hlen hlc.2.2)
        rw [Ty.size_openBody]
        simp only [Ty.size]
        omega
      · exact (closeBody_expandFn_openBody hfresh.2.1 hf₀).symm
  | symbolic s' τ_lit => rw [Ty.expandFn]; exact .symbolic rfl rfl
  | ifThenElse s' τ₀ τ₁ =>
      simp only [Ty.LCv] at hlc
      by_cases hs : s = s'
      · subst hs
        cases b with
        | true =>
            simp only [Ty.expandFn, ↓reduceIte]
            exact .ifThenElseTrue rfl rfl (ih' _ (by simp only [Ty.size]; omega) hlc.1)
        | false =>
            simp only [Ty.expandFn, ↓reduceIte, Bool.false_eq_true]
            exact .ifThenElseFalse rfl rfl (ih' _ (by simp only [Ty.size]; omega) hlc.2)
      · simp only [Ty.expandFn, hs, ↓reduceIte]
        exact .ifThenElseOther rfl hs rfl (ih' _ (by simp only [Ty.size]; omega) hlc.1)
          (ih' _ (by simp only [Ty.size]; omega) hlc.2)
  | variants T τs V =>
      simp only [Ty.LCv] at hlc
      rw [Ty.expandFn_variants]
      refine .variants rfl rfl (by simp) (fun n => Variants.lookup_map_optMap_eq_none.symm) ?_ ?_
      · rintro n υs υs' ⟨h₁, h₂⟩
        rw [Variants.lookup_map_optMap, h₁, Option.map_some, Option.some.injEq] at h₂
        subst h₂
        simp
      · rintro n υs υs' ⟨h₁, h₂⟩ k hk hk'
        rw [Variants.lookup_map_optMap, h₁, Option.map_some, Option.some.injEq] at h₂
        subst h₂
        rw [List.getElem_map]
        exact ih' _ (by
            have := Tys.size_getElem_lt hk
            have := Variants.size_lt_of_mem (Variants.lookup_mem h₁)
            simp only [Ty.size]
            omega)
          (Variants.LCv_iff.mp hlc υs (Variants.lookup_mem h₁) _ (List.getElem_mem hk))

/-- The structural expansion of an environment closed outside its layout
    annotations is an expansion. -/
theorem Env.Expand.expandFn (s : SymbolicId) (b : Bool) (Ω : Env)
    (hlc : ∀ p ∈ Ω.bindings, p.2.LCv []) : Env.Expand s b Ω (Ω.expandFn s b) := by
  obtain ⟨bs⟩ := Ω
  simp only [Env.Expand, Env.expandFn]
  induction bs with
  | nil => exact List.Forall₂.nil
  | cons p bs ih =>
      refine List.Forall₂.cons ⟨rfl, Ty.Expand.expandFn s b p.2 (hlc p (by simp))⟩
        (ih (fun q hq => hlc q (List.mem_cons_of_mem _ hq)))

end BorrowCheck.BC

end
