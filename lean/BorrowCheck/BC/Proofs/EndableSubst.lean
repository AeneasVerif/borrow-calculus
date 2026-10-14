/-
  BorrowCheck.BC.Proofs.EndableSubst — sources for instantiated field types.

  Forget constraints select the arguments required by non-pending ADT
  endability. A field may need to unfold a Forgettable-Struct to obtain an
  endable source; literal field endability is not preserved by folding.
-/
module

public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.BC

/-- Read a positional forget-clause premise at a named type variable. -/
theorem TyVarForget.tyArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T_d : TypeDecl} {τs : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlenτ : T_d.typeVars.length = τs.length)
    (h : ∀ j (hj : j < τs.length),
        T_d.forget[j]? = some true → Forgettable D Δ Γ Α false τs[j])
    {a : String} (hb : TyVarForget T_d.tyVarCtx a) :
    Forgettable D Δ Γ Α false ((T_d.tyArg τs a).getD (.var a)) := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
  rcases hb with ⟨i, hi, C, _, hmove⟩ | ⟨i, hi, hvar, heq⟩
  · exact absurd hmove.2 (by simp)
  · simp only [TyVarConstraint.mk.injEq, and_true] at heq
    have hname := heq
    subst hname
    rw [TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact h i (by omega) hvar

/-- The Forget-selected endability premise, read at a named type variable. -/
theorem Values.EndableSel.tyArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlenτ : T_d.typeVars.length = τs.length)
    (h : Values.EndableSel D Δ Γ τs T_d.forget) {a : String}
    (ha : TyVarForget T_d.tyVarCtx a) :
    Value.Endable D Δ Γ ((T_d.tyArg τs a).getD (.var a)) := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨i, hi, C, _, hmove⟩ | ⟨i, hi, hvar, heq⟩
  · exact absurd hmove.2 (by simp)
  · simp only [TyVarConstraint.mk.injEq, and_true] at heq
    subst a
    rw [TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact h.get i (by omega) hvar

/-! ### Liveness of instantiated field types -/

private theorem Values.AllValidLifetimes.of_mem {Γ : LftCtx} {τs : List Value} {A : List Nat}
    (h : ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ A) : Values.AllValidLifetimes Γ τs A := by
  induction τs with
  | nil => trivial
  | cons τ τs ih => exact ⟨h τ (by simp), ih (fun w hw => h w (by simp [hw]))⟩

private theorem Values.AllValidLifetimes.mem {Γ : LftCtx} {τs : List Value} {A : List Nat}
    (h : Values.AllValidLifetimes Γ τs A) {τ : Value} (hτ : τ ∈ τs) :
    Value.AllValidLifetimes Γ τ A := by
  induction τs with
  | nil => simp at hτ
  | cons w ws ih =>
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact h.1
      · exact ih h.2 hmem

/-- `Value.AllValidLifetimes` implies liveness of every lifetime the value mentions. -/
theorem Value.lifetimes_allLive {Γ : LftCtx} :
    ∀ {A : List Nat} {τ : Value}, Value.AllValidLifetimes Γ τ A →
      ∀ α ∈ τ.lifetimes, LftLive Γ α := by
  have hopt : ∀ {a : Option LftVar} {A : List Nat}, LftValidOrBound Γ a A →
      ∀ α ∈ LftVar.freeLifetimes a, LftLive Γ α := by
    intro a A h α hα
    rw [LftVar.mem_freeLifetimes] at hα
    subst hα
    exact h
  have hlist : ∀ {a : List (Option LftVar)} {A : List Nat}, (∀ β ∈ a, LftValidOrBound Γ β A) →
      ∀ α ∈ (a.flatMap (fun β => (LftVar.toFree? β).toList)).toFinset, LftLive Γ α := by
    intro a A h α hα
    simp only [List.mem_toFinset, List.mem_flatMap] at hα
    obtain ⟨β, hβ, hαβ⟩ := hα
    exact hopt (h β hβ) α (by simpa [LftVar.freeLifetimes] using hαβ)
  intro A τ
  induction τ using Value.induct generalizing A with
  | symbolic => intro h α hα; simp [Value.lifetimes] at hα
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h α hα
      simp only [Value.lifetimes, Finset.mem_union] at hα
      exact hα.elim (ih₀ h.1 α) (ih₁ h.2 α)
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with (((ha | ha) | ha) | ha) | ha
      · exact hopt h.1 a ha
      · exact ihp h.2.2.1 a ha
      · exact ihc h.2.2.2.1 a ha
      · exact hopt h.2.1 a ha
      · exact ihf h.2.2.2.2 a ha
  | resBorrow _ _ _ _ ihp ihf =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with ((ha | ha) | ha) | ha
      · exact hopt h.1 a ha
      · exact ihp h.2.2.1 a ha
      · exact hopt h.2.1 a ha
      · exact ihf h.2.2.2 a ha
  | lit | var | bot => intro _ α hα; simp [Value.lifetimes] at hα
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      exact ha.elim (hopt h.1 a) (ih h.2 a)
  | box τ ih => intro h a ha; exact ih h a (by simpa [Value.lifetimes] using ha)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact hopt h.1 a ha
      · exact ihp h.2.1 a ha
      · exact ihc h.2.2 a ha
  | tuple τs ih =>
      intro h a ha
      simp only [Value.lifetimes] at ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨w, hw, haw⟩
      · simp at ha
      · exact ih w hw (Values.AllValidLifetimes.mem h hw) a haw
  | fnPtr n C τs τ ihs ih =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact h.1 a ha
      · rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨w, hw, haw⟩
        · simp at ha
        · exact ihs w hw (Values.AllValidLifetimes.mem h.2.2.1 hw) a haw
      · exact ih h.2.2.2 a ha
  | adt U βs τs ih =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact hlist h.1 a ha
      · rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨w, hw, haw⟩
        · simp at ha
        · exact ih w hw (Values.AllValidLifetimes.mem h.2 hw) a haw
  | cons U n τs υs ihτ ihυ =>
      intro h a ha
      simp only [Value.lifetimes] at ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨w, hw, haw⟩
      · simp at ha
      · exact ihυ w hw (Values.AllValidLifetimes.mem h hw) a haw

/-- A locally closed value whose free lifetimes are all live has valid lifetimes. -/
theorem Value.allLive_of_lifetimes {Γ : LftCtx} :
    ∀ (τ : Value) {A : List Nat}, τ.LC A → (∀ α ∈ τ.lifetimes, LftLive Γ α) →
      Value.AllValidLifetimes Γ τ A := by
  have hopt : ∀ {a : Option LftVar} {A : List Nat}, LftVar.LC A a →
      (∀ α ∈ LftVar.freeLifetimes a, LftLive Γ α) → LftValidOrBound Γ a A := by
    rintro (_ | (a | b)) A hlc h
    · trivial
    · exact h a (by simp)
    · exact hlc
  have hlist : ∀ {a : List (Option LftVar)} {A : List Nat}, (∀ β ∈ a, LftVar.LC A β) →
      (∀ α ∈ (a.flatMap (fun β => (LftVar.toFree? β).toList)).toFinset, LftLive Γ α) →
        ∀ β ∈ a, LftValidOrBound Γ β A := by
    intro a A hlc h β hβ
    refine hopt (hlc β hβ) (fun α hα => h α ?_)
    simp only [List.mem_toFinset, List.mem_flatMap]
    exact ⟨β, hβ, by simpa [LftVar.freeLifetimes] using hα⟩
  intro τ A
  induction τ using Value.induct generalizing A with
  | symbolic => intro _ _; trivial
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hlc h
      simp only [Value.LC] at hlc
      exact ⟨ih₀ hlc.1 (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ih₁ hlc.2 (fun a ha => h a (by simp [Value.lifetimes, ha]))⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro hlc h
      simp only [Value.LC] at hlc
      exact ⟨hopt hlc.1 (fun a ha => h a (by simp [Value.lifetimes, ha])),
        hopt hlc.2.2.2.1 (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ihp hlc.2.1 (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ihc hlc.2.2.1 (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ihf hlc.2.2.2.2 (fun a ha => h a (by simp [Value.lifetimes, ha]))⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro hlc h
      simp only [Value.LC] at hlc
      exact ⟨hopt hlc.1 (fun a ha => h a (by simp [Value.lifetimes, ha])),
        hopt hlc.2.2.1 (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ihp hlc.2.1 (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ihf hlc.2.2.2 (fun a ha => h a (by simp [Value.lifetimes, ha]))⟩
  | lit => intro _ _; trivial
  | var => intro _ _; trivial
  | bot => intro _ _; trivial
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro hlc h
      simp only [Value.LC] at hlc
      exact ⟨hopt hlc.1 (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_left _ ha)),
        ih hlc.2 (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_right _ ha))⟩
  | box τ ih =>
      intro hlc h
      simp only [Value.LC] at hlc
      exact ih hlc (fun a ha => h a (by simpa [Value.lifetimes] using ha))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hlc h
      simp only [Value.LC] at hlc
      refine ⟨hopt hlc.1 (fun a ha => h a (by
          simp only [Value.lifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ ha))), ?_, ?_⟩
      · exact ihp hlc.2.1 (fun a ha => h a (by
          simp only [Value.lifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
      · exact ihc hlc.2.2 (fun a ha => h a (by
          simp only [Value.lifetimes]; exact Finset.mem_union_right _ ha))
  | tuple τs ih =>
      intro hlc h
      simp only [Value.LC] at hlc
      refine Values.AllValidLifetimes.of_mem (fun w hw =>
        ih w hw (Values.LC_iff.mp hlc w hw) (fun a ha => h a ?_))
      simpa only [Value.lifetimes] using Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩)
  | fnPtr n C τs τ ihs ih =>
      intro hlc h
      simp only [Value.LC] at hlc
      refine ⟨fun a ha => h a ?_, hlc.1, Values.AllValidLifetimes.of_mem (fun w hw =>
          ihs w hw (Values.LC_iff.mp hlc.2.1 w hw) (fun a ha => h a ?_)),
        ih hlc.2.2 (fun a ha => h a ?_)⟩
      · simp only [Value.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
      · simp only [Value.lifetimes]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩)))
      · simp only [Value.lifetimes]
        exact Finset.mem_union_right _ ha
  | adt U βs τs ih =>
      intro hlc h
      simp only [Value.LC] at hlc
      refine ⟨hlist hlc.1 (fun a ha => h a (by
          simp only [Value.lifetimes]; exact Finset.mem_union_left _ ha)), ?_⟩
      refine Values.AllValidLifetimes.of_mem (fun w hw =>
        ih w hw (Values.LC_iff.mp hlc.2 w hw) (fun a ha => h a ?_))
      simp only [Value.lifetimes]
      exact Finset.mem_union_right _ (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩))
  | cons U n τs υs ihτ ihυ =>
      intro hlc h
      simp only [Value.LC] at hlc
      refine Values.AllValidLifetimes.of_mem (fun w hw =>
        ihυ w hw (Values.LC_iff.mp hlc.2 w hw) (fun a ha => h a ?_))
      simp only [Value.lifetimes]
      exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩)

theorem Value.AllValidLifetimes.of_lifetimes_subset {Γ : LftCtx} {τ : Value} {A : List Nat}
    (hlc : τ.LC A) (h : τ.lifetimes ⊆ Γ.live) : Value.AllValidLifetimes Γ τ A :=
  Value.allLive_of_lifetimes τ hlc (fun _ ha => h ha)

/-! ### Shifting bound lifetimes -/

/-- The arities `A'` are `A` with one binder inserted at depth `c`. -/
def ShiftArities (c : Nat) (A A' : List Nat) : Prop :=
  ∀ d, A[d]? = A'[if c ≤ d then d + 1 else d]?

theorem ShiftArities.cons {c n : Nat} {A A' : List Nat}
    (hA : ShiftArities c A A') : ShiftArities (c + 1) (n :: A) (n :: A') := by
  intro d
  match d with
  | 0 => simp
  | d + 1 =>
      have hd := hA d
      by_cases hc : c ≤ d
      · simp only [hc, if_true] at hd
        simp only [Nat.add_le_add_iff_right, hc, if_true, List.getElem?_cons_succ, hd]
      · simp only [hc, if_false] at hd
        simp only [Nat.add_le_add_iff_right, hc, if_false, List.getElem?_cons_succ, hd]

theorem ShiftArities.zero (m : Nat) (A : List Nat) :
    ShiftArities 0 A (m :: A) := by
  intro d
  simp

theorem ShiftArities.nil (c : Nat) : ShiftArities c [] [] := by
  intro d
  simp

theorem LftVar.LC.shift {c : Nat} {A A' : List Nat}
    (hA : ShiftArities c A A') {α : Option LftVar}
    (h : LftVar.LC A α) : LftVar.LC A' (α.map (LftVar.shift c)) := by
  match α with
  | none => trivial
  | some (.free _) => trivial
  | some (.bound ⟨d, i⟩) =>
      have hd := hA d
      by_cases hc : c ≤ d
      · simp only [hc, if_true] at hd
        simp only [Option.map_some, LftVar.shift, hc, if_true]
        simp only [LftVar.LC, ← hd]
        exact h
      · simp only [hc, if_false] at hd
        simp only [Option.map_some, LftVar.shift, hc, if_false]
        simp only [LftVar.LC, ← hd]
        exact h

theorem LftValidOrBound.shift {Γ : LftCtx} {c : Nat} {A A' : List Nat}
    (hA : ShiftArities c A A') {α : Option LftVar}
    (h : LftValidOrBound Γ α A) :
    LftValidOrBound Γ (α.map (LftVar.shift c)) A' := by
  match α with
  | none => trivial
  | some (.free _) => exact h
  | some (.bound ⟨d, i⟩) =>
      have hd := hA d
      by_cases hc : c ≤ d
      · simp only [hc, if_true] at hd
        simp only [Option.map_some, LftVar.shift, hc, if_true]
        simp only [LftValidOrBound, LftVar.LC, ← hd]
        exact h
      · simp only [hc, if_false] at hd
        simp only [Option.map_some, LftVar.shift, hc, if_false]
        simp only [LftValidOrBound, LftVar.LC, ← hd]
        exact h

/-- Shifting the bound lifetimes of a value keeps its lifetimes valid, once the
    arities are shifted accordingly. -/
theorem Value.AllValidLifetimes.shiftLft_gen {Γ : LftCtx} (τ : Value) :
    ∀ c A A', ShiftArities c A A' → τ.AllValidLifetimes Γ A →
      (τ.shiftLft c).AllValidLifetimes Γ A' := by
  induction τ using Value.induct with
  | lit l =>
      intro _ _ _ _ _
      simp only [Value.shiftLft, Value.AllValidLifetimes]
  | var a =>
      intro _ _ _ _ _
      simp only [Value.shiftLft, Value.AllValidLifetimes]
  | symbolic s l =>
      intro _ _ _ _ _
      simp only [Value.shiftLft, Value.AllValidLifetimes]
  | bot τ ih =>
      intro _ _ _ _ _
      simp only [Value.shiftLft, Value.AllValidLifetimes]
  | box τ ih =>
      intro c A A' hA h
      simp only [Value.shiftLft, Value.AllValidLifetimes] at h ⊢
      exact ih c A A' hA h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c A A' hA h
      simp only [Value.shiftLft, Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ c A A' hA h.1, ih₁ c A A' hA h.2⟩
  | tuple τs ih =>
      intro c A A' hA h
      simp only [Value.shiftLft, Value.AllValidLifetimes] at h ⊢
      refine Values.AllValidLifetimes.of_mem (fun w hw => ?_)
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
      exact ih τ hτ c A A' hA (Values.AllValidLifetimes.mem h hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro c A A' hA h
      simp only [Value.shiftLft, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.shift hA, ihp c A A' hA h.2.1, ihc c A A' hA h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro c A A' hA h
      simp only [Value.shiftLft, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.shift hA, ih c A A' hA h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro c A A' hA h
      simp only [Value.shiftLft, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.shift hA, h.2.1.shift hA,
        ihp c A A' hA h.2.2.1, ihc c A A' hA h.2.2.2.1, ihf c A A' hA h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro c A A' hA h
      simp only [Value.shiftLft, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.shift hA, h.2.1.shift hA,
        ihp c A A' hA h.2.2.1, ihf c A A' hA h.2.2.2⟩
  | adt T αs τs ih =>
      intro c A A' hA h
      simp only [Value.shiftLft, Value.AllValidLifetimes] at h ⊢
      refine ⟨?_, Values.AllValidLifetimes.of_mem (fun w hw => ?_)⟩
      · intro a ha
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp ha
        exact (h.1 α hα).shift hA
      · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
        exact ih τ hτ c A A' hA (Values.AllValidLifetimes.mem h.2 hτ)
  | cons T n τs υs iht ihv =>
      intro c A A' hA h
      simp only [Value.shiftLft, Value.AllValidLifetimes] at h ⊢
      refine Values.AllValidLifetimes.of_mem (fun w hw => ?_)
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hw
      exact ihv υ hυ c A A' hA (Values.AllValidLifetimes.mem h hυ)
  | fnPtr n C τs τ ihs ih =>
      intro c A A' hA h
      simp only [Value.shiftLft, Value.AllValidLifetimes,
        LftVarConstraint.lifetimes_shift] at h ⊢
      refine ⟨h.1, ?_, Values.AllValidLifetimes.of_mem (fun w hw => ?_),
        ih (c + 1) _ _ hA.cons h.2.2.2⟩
      · intro c' hc'
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hc'
        exact ⟨LftVar.LC.shift hA.cons (h.2.1 γ hγ).1, LftVar.LC.shift hA.cons (h.2.1 γ hγ).2⟩
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
      exact ihs τ' hτ' (c + 1) _ _ hA.cons (Values.AllValidLifetimes.mem h.2.2.1 hτ')

/-- Shifting by `0` moves a type under one more binder, of any arity `m`. -/
theorem Value.AllValidLifetimes.shiftLft_zero {Γ : LftCtx} {A : List Nat} (m : Nat)
    {τ : Value} (h : τ.AllValidLifetimes Γ A) :
    (τ.shiftLft 0).AllValidLifetimes Γ (m :: A) :=
  Value.AllValidLifetimes.shiftLft_gen τ 0 A (m :: A) (ShiftArities.zero m A) h

/-! ### Validity of instantiated declared types -/

private theorem TypeDecl.substLftVar_validOrBound {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {A : List Nat} {αs : List (Option LftVar)}
    (hαs : ∀ α ∈ αs, LftValidOrBound Γ α A)
    {a : Option LftVar} (ha : LftValidOrBound Γ' a A) :
    LftValidOrBound Γ (T_d.substLftVar αs a) A := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · simp only [TypeDecl.substLftVar]
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := α) with h | h
    · rw [h]; trivial
    · exact hαs _ h
  · exact ha

private theorem TypeDecl.substLftVar_LC {Γ : LftCtx} {T_d : TypeDecl}
    {A : List Nat} {αs : List (Option LftVar)}
    (hαs : ∀ α ∈ αs, LftValidOrBound Γ α A)
    {a : Option LftVar} (ha : LftVar.LC A a) :
    LftVar.LC A (T_d.substLftVar αs a) := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · simp only [TypeDecl.substLftVar]
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := α) with h | h
    · rw [h]; trivial
    · have hv := hαs _ h
      match hm : T_d.lftArg αs α with
      | none => trivial
      | some (.free _) => trivial
      | some (.bound _) => rw [hm] at hv; exact hv
  · exact ha

/-- **Instantiation keeps lifetimes valid.** The bound lifetimes of the
    declared type are valid in some context `Γ'` (the free lifetimes of a
    declared type are its own binders, which are replaced), and the arguments
    are valid in `Γ`. -/
theorem Value.substDecl_allValid {Γ Γ' : LftCtx} {T_d : TypeDecl} :
    ∀ (f : Value) {A : List Nat} {αs : List (Option LftVar)} {τs : List Value},
      f.AllValidLifetimes Γ' A → (∀ α ∈ αs, LftValidOrBound Γ α A) →
        Values.AllValidLifetimes Γ τs A →
          (f.substDecl T_d αs τs).AllValidLifetimes Γ A := by
  intro f
  induction f using Value.induct with
  | lit | symbolic | bot =>
      intro _ _ _ _ _ _
      simp only [Value.substDecl, Value.AllValidLifetimes]
  | var a =>
      intro A αs τs _ _ hτs
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simp only [Option.getD_none, Value.AllValidLifetimes]
        | some v =>
            simp only [Option.getD_some]
            exact Values.AllValidLifetimes.mem hτs (List.mem_of_getElem? hj)
      · simp only [Option.getD_none, Value.AllValidLifetimes]
  | tuple vs ih =>
      intro A αs τs hf hαs hτs
      simp only [Value.substDecl, Value.AllValidLifetimes] at hf ⊢
      refine Values.AllValidLifetimes.of_mem (fun w hw => ?_)
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ih v hv (Values.AllValidLifetimes.mem hf hv) hαs hτs
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro A αs τs hf hαs hτs
      simp only [Value.substDecl, Value.AllValidLifetimes] at hf ⊢
      exact ⟨TypeDecl.substLftVar_validOrBound hαs hf.1, ihp hf.2.1 hαs hτs,
        ihc hf.2.2 hαs hτs⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro A αs τs hf hαs hτs
      simp only [Value.substDecl, Value.AllValidLifetimes] at hf ⊢
      exact ⟨TypeDecl.substLftVar_validOrBound hαs hf.1, ih hf.2 hαs hτs⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro A αs τs hf hαs hτs
      simp only [Value.substDecl, Value.AllValidLifetimes] at hf ⊢
      exact ⟨TypeDecl.substLftVar_validOrBound hαs hf.1,
        TypeDecl.substLftVar_validOrBound hαs hf.2.1,
        ihp hf.2.2.1 hαs hτs, ihf hf.2.2.2 hαs hτs⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro A αs τs hf hαs hτs
      simp only [Value.substDecl, Value.AllValidLifetimes] at hf ⊢
      exact ⟨TypeDecl.substLftVar_validOrBound hαs hf.1,
        TypeDecl.substLftVar_validOrBound hαs hf.2.1,
        ihp hf.2.2.1 hαs hτs, ihc hf.2.2.2.1 hαs hτs, ihf hf.2.2.2.2 hαs hτs⟩
  | box τ ih =>
      intro A αs τs hf hαs hτs
      simp only [Value.substDecl, Value.AllValidLifetimes] at hf ⊢
      exact ih hf hαs hτs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A αs τs hf hαs hτs
      simp only [Value.substDecl, Value.AllValidLifetimes] at hf ⊢
      exact ⟨ih₀ hf.1 hαs hτs, ih₁ hf.2 hαs hτs⟩
  | adt U βs υs ih =>
      intro A αs τs hf hαs hτs
      simp only [Value.substDecl, Value.AllValidLifetimes] at hf ⊢
      refine ⟨?_, Values.AllValidLifetimes.of_mem (fun w hw => ?_)⟩
      · intro a ha
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp ha
        exact TypeDecl.substLftVar_validOrBound hαs (hf.1 β hβ)
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        exact ih v hv (Values.AllValidLifetimes.mem hf.2 hv) hαs hτs
  | cons U n υs ws ihυ ihw =>
      intro A αs τs hf hαs hτs
      simp only [Value.substDecl, Value.AllValidLifetimes] at hf ⊢
      refine Values.AllValidLifetimes.of_mem (fun w hw => ?_)
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ihw v hv (Values.AllValidLifetimes.mem hf hv) hαs hτs
  | fnPtr n C υs τ ihs ih =>
      intro A αs τs hf hαs hτs
      have hαs' : ∀ α ∈ αs.map (·.map (LftVar.shift 0)), LftValidOrBound Γ α (n :: A) := by
        intro a ha
        obtain ⟨α, hα, rfl⟩ := List.mem_map.mp ha
        exact (hαs α hα).shift (ShiftArities.zero n A)
      have hτs' : Values.AllValidLifetimes Γ (τs.map (Value.shiftLft 0)) (n :: A) := by
        refine Values.AllValidLifetimes.of_mem (fun w hw => ?_)
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        exact (Values.AllValidLifetimes.mem hτs hv).shiftLft_zero n
      have hC : ∀ α ∈ ((Value.fnPtr n C υs τ).substDecl T_d αs τs).lifetimes, LftLive Γ α := by
        intro α hα
        rcases Value.mem_substDecl_lifetimes _ hα with hmem | ⟨v, hv, hvα⟩
        · exact hαs _ hmem
        · exact Value.lifetimes_allLive (Values.AllValidLifetimes.mem hτs hv) α hvα
      simp only [Value.substDecl, Value.AllValidLifetimes] at hf hC ⊢
      refine ⟨fun α hα => hC α ?_, ?_, Values.AllValidLifetimes.of_mem (fun w hw => ?_),
        ih hf.2.2.2 hαs' hτs'⟩
      · simp only [Value.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hα)
      · intro c' hc'
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hc'
        exact ⟨TypeDecl.substLftVar_LC hαs' (hf.2.1 γ hγ).1,
          TypeDecl.substLftVar_LC hαs' (hf.2.1 γ hγ).2⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        exact ihs v hv (Values.AllValidLifetimes.mem hf.2.2.1 hv) hαs' hτs'

/-- The fields of a well-formed declaration are locally closed. -/
theorem TypeDecl.ctor_fields_LC {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {f : Value} (hf : f ∈ (T_d.ctor n).fields) : f.LC [] := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ((hD.1 T T_d hd).2.1 _ hctor i hi).1

/-- A locally closed declared type has valid lifetimes in the context whose live
    lifetimes are its own. -/
theorem Value.allValid_own {f : Value} (hf : f.LC []) :
    f.AllValidLifetimes
      { live := f.lifetimes, frozen := ∅, constraints := ∅,
        frozenLive := by simp, liveValid := by simp } :=
  Value.allLive_of_lifetimes f hf (fun _ ha => ha)

/-- **Every instantiated field type of a live folded ADT is live.**

    A declared field type mentions only the declaration's own binders, so after
    substitution it can only mention lifetimes coming from the ADT's lifetime
    arguments or from its type arguments -- all of which are live. -/
theorem TypeDecl.fieldTypes_allLive {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {Γ : LftCtx} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {αs : List (Option LftVar)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftValidOrBound Γ α) (hτs : Values.AllValidLifetimes Γ τs)
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Value.AllValidLifetimes Γ τ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  exact Value.substDecl_allValid f (Value.allValid_own (TypeDecl.ctor_fields_LC hD hd n hf))
    hαs hτs

private theorem Value.noEmptyLifetime_shiftLft :
    ∀ τ : Value, ∀ c, τ.noEmptyLifetime → (τ.shiftLft c).noEmptyLifetime := by
  have hopt : ∀ {α : Option LftVar} {c : Nat}, α ≠ none → α.map (LftVar.shift c) ≠ none := by
    intro α c h
    simpa using h
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => intro _ _; simp only [Value.shiftLft, Value.noEmptyLifetime]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨ih₀ c h.1, ih₁ c h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, hopt h.2.1, ihp c h.2.2.1, ihc c h.2.2.2.1, ihf c h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, hopt h.2.1, ihp c h.2.2.1, ihf c h.2.2.2⟩
  | tuple vs ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime, List.mem_map] at h ⊢
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv c (h v hv)
  | mutBorrow _ _ _ ihp ihc =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ihp c h.2.1, ihc c h.2.2⟩
  | shrBorrow _ _ ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih c h.2⟩
  | mutLoan _ _ ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih c h.2⟩
  | shrLoan _ _ ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ⟨hopt h.1, ih c h.2⟩
  | box _ ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ih c h
  | bot _ ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime] at h ⊢
      exact ih c h
  | adt _ βs vs ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨β, hβ, rfl⟩
        exact hopt (h.1 β hβ)
      · rintro _ ⟨v, hv, rfl⟩
        exact ih v hv c (h.2 v hv)
  | cons _ _ vs ws ihv ihw =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihv v hv c (h.1 v hv)
      · rintro _ ⟨w, hw, rfl⟩
        exact ihw w hw c (h.2 w hw)
  | fnPtr _ C vs τ ihs ih =>
      intro c h
      simp only [Value.shiftLft, Value.noEmptyLifetime, List.mem_map,
        LftVarConstraint.shift] at h ⊢
      refine ⟨?_, ?_, ih (c + 1) h.2.2⟩
      · rintro _ ⟨γ, hγ, rfl⟩
        exact ⟨hopt (h.1 γ hγ).1, hopt (h.1 γ hγ).2⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihs v hv (c + 1) (h.2.1 v hv)

private theorem Value.noEmptyLifetime_substDecl {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
    (hlen : T_d.lifetimes.length = αs.length)
    (hαs : ∀ α ∈ αs, α ≠ none)
    (hτs : ∀ τ ∈ τs, τ.noEmptyLifetime) :
    ∀ {f : Value}, f.noEmptyLifetime →
      (∀ a ∈ f.allLifetimes, a ∈ T_d.boundLifetimes) →
      (f.substDecl T_d αs τs).noEmptyLifetime := by
  have hopt : ∀ {αs : List (Option LftVar)}, T_d.lifetimes.length = αs.length →
      (∀ α ∈ αs, α ≠ none) → ∀ {β : Option LftVar}, β ≠ none →
      (∀ a, β = some (.free a) → a ∈ T_d.boundLifetimes) →
      T_d.substLftVar αs β ≠ none := by
    intro αs hlen hαs β hne hb
    rcases β with _ | (a | b)
    · exact (hne rfl).elim
    · exact hαs _ (TypeDecl.lftArg_mem (hb a rfl) hlen)
    · simp [TypeDecl.substLftVar]
  intro f
  induction f using Value.induct generalizing αs τs with
  | symbolic => intro hn hb; simp only [Value.substDecl, Value.noEmptyLifetime]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.substDecl, Value.noEmptyLifetime]
      exact ⟨ih₀ hlen hαs hτs hn.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ih₁ hlen hαs hτs hn.2 (fun a ha => hb a (by simp [Value.allLifetimes, ha]))⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.substDecl, Value.noEmptyLifetime]
      exact ⟨hopt hlen hαs hn.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        hopt hlen hαs hn.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihp hlen hαs hτs hn.2.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihc hlen hαs hτs hn.2.2.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihf hlen hαs hτs hn.2.2.2.2 (fun a ha => hb a (by simp [Value.allLifetimes, ha]))⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.substDecl, Value.noEmptyLifetime]
      exact ⟨hopt hlen hαs hn.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        hopt hlen hαs hn.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihp hlen hαs hτs hn.2.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihf hlen hαs hτs hn.2.2.2 (fun a ha => hb a (by simp [Value.allLifetimes, ha]))⟩
  | lit => intro hne hb; simp only [Value.substDecl, Value.noEmptyLifetime]
  | var a =>
      intro hne hb
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i i hi
        cases hτ : τs[i]? with
        | none => trivial
        | some τ => exact hτs τ (List.mem_of_getElem? hτ)
      · trivial
  | tuple fs ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map]
      rintro _ ⟨f, hf, rfl⟩
      exact ih f hf hlen hαs hτs (hne f hf)
        (fun a ha => hb a (Values.mem_foldl_allLifetimes hf ha))
  | fnPtr n C fs f ihs ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map,
        TypeDecl.substConstraints]
      have hlen' : T_d.lifetimes.length = (αs.map (·.map (LftVar.shift 0))).length := by
        simpa using hlen
      have hαs' : ∀ α ∈ αs.map (·.map (LftVar.shift 0)), α ≠ none := by
        intro α hα
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        simpa using hαs β hβ
      have hτs' : ∀ τ ∈ τs.map (Value.shiftLft 0), τ.noEmptyLifetime := by
        intro τ hτ
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
        exact Value.noEmptyLifetime_shiftLft v 0 (hτs v hv)
      have hbC : ∀ c ∈ C, ∀ a, (c.shorter = some (.free a) ∨ c.longer = some (.free a)) →
          a ∈ T_d.boundLifetimes := fun c hc a ha =>
        hb a (Finset.mem_union_left _ (Finset.mem_union_left _
          (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, by simpa using ha⟩)))
      refine ⟨?_, ?_, ih hlen' hαs' hτs' hne.2.2
        (fun a ha => hb a (Finset.mem_union_right _ ha))⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨hopt hlen' hαs' (hne.1 c hc).1 (fun a ha => hbC c hc a (.inl ha)),
          hopt hlen' hαs' (hne.1 c hc).2 (fun a ha => hbC c hc a (.inr ha))⟩
      · rintro _ ⟨g, hg, rfl⟩
        exact ihs g hg hlen' hαs' hτs' (hne.2.1 g hg)
          (fun a ha => hb a (Finset.mem_union_left _
            (Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hg ha))))
  | mutBorrow β p c ihp ihc =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ihp hlen hαs hτs hne.2.1 ?_, ihc hlen hαs hτs hne.2.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
      · exact fun a ha => hb a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | shrBorrow β τ ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ih hlen hαs hτs hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | mutLoan β τ ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ih hlen hαs hτs hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | shrLoan β τ ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hlen hαs hne.1 (fun a ha => hb a ?_), ih hlen hαs hτs hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | box τ ih =>
      simpa only [Value.substDecl, Value.noEmptyLifetime, Value.allLifetimes] using
        ih hlen hαs hτs
  | adt U βs fs ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨β, hβ, rfl⟩
        exact hopt hlen hαs (hne.1 β hβ) (fun a ha => hb a (Finset.mem_union_left _ (by
          simp only [List.mem_toFinset, List.mem_flatMap]
          exact ⟨β, hβ, by simp [ha, LftVar.toFree?]⟩)))
      · rintro _ ⟨f, hf, rfl⟩
        exact ih f hf hlen hαs hτs (hne.2 f hf)
          (fun a ha => hb a (Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hf ha)))
  | cons U n fs gs ihf ihg =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨f, hf, rfl⟩
        exact ihf f hf hlen hαs hτs (hne.1 f hf)
          (fun a ha => hb a (Finset.mem_union_left _ (Values.mem_foldl_allLifetimes hf ha)))
      · rintro _ ⟨g, hg, rfl⟩
        exact ihg g hg hlen hαs hτs (hne.2 g hg)
          (fun a ha => hb a (Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hg ha)))
  | bot τ ih =>
      simpa only [Value.substDecl, Value.noEmptyLifetime, Value.allLifetimes] using
        ih hlen hαs hτs

private theorem TypeDecl.fieldTypes_noEmptyLifetime {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    {βs : List (Option LftVar)} {υs : List Value}
    (hlen : U_d.lifetimes.length = βs.length)
    (hβ : ∀ β ∈ βs, β ≠ none) (hυ : ∀ υ ∈ υs, υ.noEmptyLifetime)
    {n : Nat} {f : Value} (hf : f ∈ U_d.fieldTypes n βs υs) :
    f.noEmptyLifetime := by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  have hctor : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hg ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hg; simp at hg
    | some Ctor => simpa using List.mem_of_getElem? hn
  exact Value.noEmptyLifetime_substDecl hlen hβ hυ
    ((hD.1 U U_d hd).1.2.1 _ hctor g hg)
    (fun a ha => ((hD.1 U U_d hd).1.1 _ hctor g hg).1 ha)

private theorem Value.substDecl_allLive {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftValidOrBound Γ α) (hτs : Values.AllValidLifetimes Γ τs)
    (f : Value) (hf : f.AllValidLifetimes Γ') : (f.substDecl T_d αs τs).AllValidLifetimes Γ :=
  Value.substDecl_allValid f hf hαs hτs

private theorem endable_equiv_list {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : LftCtx}
    {fs : List Value}
    (h : ∀ i (hi : i < fs.length), ∃ g, EquivType D Δ Γ fs[i] g ∧
      g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀) :
    ∃ gs, ∃ hlen : fs.length = gs.length,
      (∀ i (hi : i < fs.length), EquivType D Δ Γ fs[i] gs[i]) ∧
      Values.EndableAll D Δ Γ gs ∧ Values.AllValidLifetimes Γ₀ gs := by
  induction fs with
  | nil => exact ⟨[], rfl, by simp, True.intro, True.intro⟩
  | cons f fs ih =>
      obtain ⟨g, heq, he, hl⟩ := h 0 (by simp)
      obtain ⟨gs, hlen, heqs, hes, hls⟩ := ih (fun i hi => h (i + 1) (by simpa using hi))
      refine ⟨g :: gs, by simp [hlen], ?_, ⟨he, hes⟩, ⟨hl, hls⟩⟩
      intro i hi
      cases i with
      | zero => exact heq
      | succ i => exact heqs i (by simpa using hi)

private theorem endable_equiv_selected_list {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : LftCtx}
    {fs : List Value} {bs : List Bool}
    (hl : Values.AllValidLifetimes Γ₀ fs)
    (h : ∀ i (hi : i < fs.length), bs[i]? = some true →
      ∃ g, EquivType D Δ Γ fs[i] g ∧ g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀) :
    ∃ gs, ∃ hlen : fs.length = gs.length,
      (∀ i (hi : i < fs.length), EquivType D Δ Γ fs[i] gs[i]) ∧
      Values.EndableSel D Δ Γ gs bs ∧ Values.AllValidLifetimes Γ₀ gs := by
  induction fs generalizing bs with
  | nil => exact ⟨[], rfl, by simp, True.intro, True.intro⟩
  | cons f fs ih =>
      cases bs with
      | nil => exact ⟨f :: fs, rfl, fun _ _ => ⟨.refl rfl, .refl rfl⟩, True.intro, hl⟩
      | cons b bs =>
          have hh : ∃ g, EquivType D Δ Γ f g ∧
              (b = true → g.Endable D Δ Γ) ∧ g.AllValidLifetimes Γ₀ := by
            by_cases hb : b = true
            · obtain ⟨g, heq, he, hl'⟩ := h 0 (by simp) (by simpa using hb)
              exact ⟨g, heq, fun _ => he, hl'⟩
            · exact ⟨f, ⟨.refl rfl, .refl rfl⟩, fun hb' => (hb hb').elim, hl.1⟩
          obtain ⟨g, heq, he, hl'⟩ := hh
          obtain ⟨gs, hlen, heqs, hes, hls⟩ := ih hl.2
            (fun i hi hb => h (i + 1) (by simpa using hi) (by simpa using hb))
          refine ⟨g :: gs, by simp [hlen], ?_, ⟨he, hes⟩, ⟨hl', hls⟩⟩
          intro i hi
          cases i with
          | zero => exact heq
          | succ i => exact heqs i (by simpa using hi)

private theorem Forgettable.substDecl_endable_equiv
    {D : DeclCtx} {Δ Δ_d : TyVarCtx} {Γ Γ₀ : LftCtx}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs : List Value}
    (hD : D.WellFormed)
    (hαs : ∀ α ∈ αs, LftValidOrBound Γ₀ α)
    (hτs : Values.AllValidLifetimes Γ₀ τs)
    (hvars : ∀ a, TyVarForget Δ_d a →
      ((T_d.tyArg τs a).getD (.var a)).Endable D Δ Γ)
    {Γ_d : LftCtx} {Α : LftSet} {inside : Bool} {f : Value}
    (hf : Forgettable D Δ_d Γ_d Α inside f) :
    (∀ a ∈ Γ_d.live, ¬ LftDead Γ (T_d.lftArg αs a)) →
    f.AllValidLifetimes Γ_d → f.noEmptyLifetime →
    ∃ f', EquivType D Δ Γ (f.substDecl T_d αs τs) f' ∧
      f'.Endable D Δ Γ ∧ f'.AllValidLifetimes Γ₀ := by
  let P : Value → Prop := fun f =>
    ∀ Γ_v : LftCtx, (∀ a ∈ Γ_v.live, ¬ LftDead Γ (T_d.lftArg αs a)) →
      f.AllValidLifetimes Γ_v → f.noEmptyLifetime →
      ∃ f', EquivType D Δ Γ (f.substDecl T_d αs τs) f' ∧
        f'.Endable D Δ Γ ∧ f'.AllValidLifetimes Γ₀
  let Q : Value → Prop := fun f =>
    match f with
    | .mutLoan _ τ => P τ
    | .mutBorrow _ _ τ_c => P τ_c
    | _ => True
  suffices h : P f ∧ Q f from h.1 Γ_d
  refine Forgettable.recSub (t := hf)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ f _ => P f ∧ Q f)
    ?refl ?transRule ?literalValue ?subMutBorrow ?shrBorrow ?subMutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight
    ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?forgetVar ?forgetBox ?forgetTuple ?forgetLit ?forgetMutBorrow ?forgetShrBorrow
    ?forgetMutLoan ?forgetShrLoan ?forgetResBorrow ?forgetResLoan
    ?forgetAdt ?forgetCons ?forgetStruct ?forgetBot ?forgetFnPtr
    ?forgetSymbolic ?forgetIfThenElse
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case forgetFnPtr =>
      intro Γ_d Α inside f n C τs τ ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _ hl⟩
  case forgetSymbolic =>
      intros; rename_i he
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _ hl⟩
  case forgetIfThenElse =>
      intro Γ_d Α inside f τ₀ τ₁ s he h₀ h₁ ih₀ ih₁
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨f₀, he₀, hend₀, hl₀⟩ := ih₀.1 Γ_v htarget hl.1 hn.1
      obtain ⟨f₁, he₁, hend₁, hl₁⟩ := ih₁.1 Γ_v htarget hl.2 hn.2
      refine ⟨.ifThenElse s f₀ f₁, ?_, ⟨hend₀, hend₁⟩, ⟨hl₀, hl₁⟩⟩
      simp only [Value.substDecl]
      exact ⟨.ifThenElse rfl rfl he₀.1 he₁.1, .ifThenElse rfl rfl he₀.2 he₁.2⟩
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case resLoanActivate => intros; trivial
  case resBorrowActivate => intros; trivial
  case resLoanDeadRight => intros; trivial
  case resBorrowRight => intros; trivial
  case forgetResLoan =>
      intro Γ_d Α inside f α β τ_p τ_c τ_f ht hcurrent hfuture ihc ihf
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ'_c, hc, hec, hlc⟩ := ihc.2 Γ_v htarget hl.2.2.2.1 hn.2.2.2.1
      obtain ⟨τ'_f, hf, hef, hlf⟩ := ihf.2 Γ_v htarget hl.2.2.2.2 hn.2.2.2.2
      have hnot : ¬ LftDead Γ (T_d.substLftVar αs α) := by
        rcases α with _ | (α | b)
        · exact (hn.1 rfl).elim
        · exact htarget α hl.1
        · intro hd; cases hd
      refine ⟨.resLoan (T_d.substLftVar αs α) (τ_p.substDecl T_d αs τs)
        τ'_c (T_d.substLftVar αs β) τ'_f, ?_, ?_, ?_⟩
      · exact ⟨.resLoan (by simp only [Value.substDecl]) rfl
            (.refl rfl) (.refl rfl) (.refl rfl) hc.1.of_empty_alpha hf.1,
          .resLoan rfl (by simp only [Value.substDecl])
            (.refl rfl) (.refl rfl) (.refl rfl) hc.2.of_empty_alpha hf.2⟩
      · exact ⟨hec, hef, fun hd => (hnot hd).elim⟩
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs
          (.resLoan α τ_p τ_c β τ_f) hl
        simp only [Value.substDecl, Value.AllValidLifetimes] at hbase ⊢
        exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hlc, hlf⟩
  case forgetResBorrow =>
      intro Γ_d Α inside f α β τ_p τ_f ht hcurrent ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ'_p, hp, hep, hlp⟩ := ih.2 Γ_v htarget hl.2.2.1 hn.2.2.1
      have hnot : ¬ LftDead Γ (T_d.substLftVar αs β) := by
        rcases β with _ | (β | b)
        · exact (hn.2.1 rfl).elim
        · exact htarget β hl.2.1
        · intro hd; cases hd
      refine ⟨.resBorrow (T_d.substLftVar αs α) τ'_p
        (T_d.substLftVar αs β) (τ_f.substDecl T_d αs τs), ?_, ?_, ?_⟩
      · exact ⟨.resBorrow (by simp only [Value.substDecl]) rfl
            (.refl rfl) (.refl rfl) hp.1.of_empty_alpha (.refl rfl),
          .resBorrow rfl (by simp only [Value.substDecl])
            (.refl rfl) (.refl rfl) hp.2.of_empty_alpha (.refl rfl)⟩
      · exact ⟨hep, fun hd => (hnot hd).elim⟩
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs
          (.resBorrow α τ_p β τ_f) hl
        simp only [Value.substDecl, Value.AllValidLifetimes] at hbase ⊢
        exact ⟨hbase.1, hbase.2.1, hlp, hbase.2.2.2⟩
  case refl => intros; trivial
  case transRule => intros; trivial
  case subMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case subMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanSubsumed => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case mutLoanDeadLeft => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case mutLoanRight => intros; trivial
  case mutLoanSame => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case cons => intros; trivial
  case consAdt => intros; trivial
  case adtStruct => intros; trivial
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case forgetVar =>
      intro Γ_d Α inside f a ht hv
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simpa only [Value.substDecl] using hvars _ hv,
        Value.substDecl_allLive hαs hτs _ hl⟩
  case forgetBox =>
      intro Γ_d Α inside f τ ht hforget ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl hn
      refine ⟨.box τ', ?_, ?_, ?_⟩
      · exact ⟨.box (by simp only [Value.substDecl]) rfl heq.1,
          .box rfl (by simp only [Value.substDecl]) heq.2⟩
      · simpa only [Value.Endable] using hend
      · simpa only [Value.AllValidLifetimes] using hl'
  case forgetTuple =>
      intro Γ_d Α inside f fs ht hforget ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      have hw : ∀ i (hi : i < (fs.map (Value.substDecl T_d αs τs)).length),
          ∃ g, EquivType D Δ Γ (fs.map (Value.substDecl T_d αs τs))[i] g ∧
            g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ := by
        intro i hi
        have hi' : i < fs.length := by simpa using hi
        simpa only [List.getElem_map] using
          (ih i hi').1 Γ_v htarget (Values.AllValidLifetimes.mem hl (List.getElem_mem hi'))
            (hn _ (List.getElem_mem hi'))
      obtain ⟨gs, hlen, heq, he, hl'⟩ := endable_equiv_list hw
      refine ⟨.tuple gs, ?_, he, hl'⟩
      constructor
      · exact .tuple (by simp only [Value.substDecl]) rfl hlen (fun i hi => (heq i hi).1)
      · exact .tuple rfl (by simp only [Value.substDecl]) hlen.symm
          (fun i hi => (heq i (by omega)).2)
  case forgetLit =>
      intro Γ_d Α inside f l ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _ hl⟩
  case forgetMutBorrow =>
      intro Γ_d Α inside f β p c ht hsub hforget ihsub ih
      subst f
      refine ⟨?_, ih.1⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨c', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl.2.2 hn.2.2
      have hnot : ¬ LftDead Γ (T_d.substLftVar αs β) := by
        rcases β with _ | (β | b)
        · exact (hn.1 rfl).elim
        · exact htarget β hl.1
        · intro hd; cases hd
      refine ⟨.mutBorrow (T_d.substLftVar αs β) (p.substDecl T_d αs τs) c',
        ?_, ?_, ?_⟩
      · exact ⟨.mutBorrow (by simp only [Value.substDecl]) rfl
            (.refl rfl) (.refl rfl) heq.1.of_empty_alpha,
          .mutBorrow rfl (by simp only [Value.substDecl])
            (.refl rfl) (.refl rfl) heq.2.of_empty_alpha⟩
      · exact ⟨fun hd => (hnot hd).elim, hend⟩
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.mutBorrow β p c) hl
        simp only [Value.substDecl, Value.AllValidLifetimes] at hbase ⊢
        exact ⟨hbase.1, hbase.2.1, hl'⟩
  case forgetShrBorrow =>
      intro Γ_d Α inside f β τ ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _ hl⟩
  case forgetMutLoan =>
      intro Γ_d Α inside f β τ ht hforget hallow ih
      subst f
      refine ⟨?_, ih.1⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl.2 hn.2
      refine ⟨.mutLoan (T_d.substLftVar αs β) τ', ?_, ?_, ?_⟩
      · exact ⟨.mutLoan (by simp only [Value.substDecl]) rfl (.refl rfl) heq.1,
          .mutLoan rfl (by simp only [Value.substDecl]) (.refl rfl) heq.2⟩
      · simpa only [Value.Endable] using hend
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.mutLoan β τ) hl
        simp only [Value.substDecl, Value.AllValidLifetimes] at hbase ⊢
        exact ⟨hbase.1, hl'⟩
  case forgetShrLoan =>
      intro Γ_d Α inside f β τ ht hforget hallow ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl.2 hn.2
      refine ⟨.shrLoan (T_d.substLftVar αs β) τ', ?_, ?_, ?_⟩
      · exact ⟨.shrLoan (by simp only [Value.substDecl]) rfl (.refl rfl)
            (heq.1.mono_alpha (Finset.empty_subset _)),
          .shrLoan rfl (by simp only [Value.substDecl]) (.refl rfl)
            (heq.2.mono_alpha (Finset.empty_subset _))⟩
      · simpa only [Value.Endable] using hend
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.shrLoan β τ) hl
        simp only [Value.substDecl, Value.AllValidLifetimes] at hbase ⊢
        exact ⟨hbase.1, hl'⟩
  case forgetAdt =>
      intro Γ_d Α inside f U U_d βs us ht hd hlenβ hlenus hlft hforget ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      have hnot : ¬ AdtLftPending Γ (βs.map (fun β => T_d.substLftVar αs β)) := by
        rintro ⟨i, hi, hdead⟩
        have hi' : i < βs.length := by simpa using hi
        rw [List.getElem_map] at hdead
        have hβlive := hl.1 _ (List.getElem_mem hi')
        have hβne := hn.1 _ (List.getElem_mem hi')
        rcases hβ : βs[i] with _ | (β | b)
        · exact hβne hβ
        · simp only [hβ] at hβlive hdead
          exact htarget β hβlive hdead
        · simp only [hβ, TypeDecl.substLftVar] at hdead
          cases hdead
      have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.adt U βs us) hl
      simp only [Value.substDecl, Value.AllValidLifetimes] at hbase
      have hw : ∀ i (hi : i < (us.map (Value.substDecl T_d αs τs)).length),
          U_d.forget[i]? = some true →
          ∃ g, EquivType D Δ Γ (us.map (Value.substDecl T_d αs τs))[i] g ∧
            g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ := by
        intro i hi hb
        have hi' : i < us.length := by simpa using hi
        simpa only [List.getElem_map] using
          (ih i hi' hb).1 Γ_v htarget
            (Values.AllValidLifetimes.mem hl.2 (List.getElem_mem hi'))
            (hn.2 _ (List.getElem_mem hi'))
      obtain ⟨gs, hlen, heq, he, hl'⟩ := endable_equiv_selected_list hbase.2 hw
      have hvariance : ∀ {u v : Value}, EquivType D Δ Γ u v →
          ∀ p, SubtypeV D Δ Γ p u v := by
        intro u v heq p
        cases p with
        | covariant => exact .covariant heq.1
        | contravariant => exact .contravariant heq.2
        | invariant => exact .invariant heq.1 heq.2
      refine ⟨.adt U (βs.map (fun β => T_d.substLftVar αs β)) gs, ?_, ?_, ?_⟩
      · constructor
        · exact .adt (by simp only [Value.substDecl]) rfl hd rfl
            (fun _ _ => LftComp.refl_self) hlen (fun i hi => hvariance (heq i hi) _)
        · exact .adt rfl (by simp only [Value.substDecl]) hd rfl
            (fun _ _ => LftComp.refl_self) hlen.symm
            (fun i hi => hvariance ⟨(heq i (by omega)).2, (heq i (by omega)).1⟩ _)
      · exact ⟨U_d, hd, by rwa [if_neg hnot]⟩
      · exact ⟨hbase.1, hl'⟩
  case forgetCons =>
      intro Γ_d Α inside f U U_d n us fs ht hd hlenus hnctor hlenfs hforget ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      have hw : ∀ i (hi : i < (fs.map (Value.substDecl T_d αs τs)).length),
          ∃ g, EquivType D Δ Γ (fs.map (Value.substDecl T_d αs τs))[i] g ∧
            g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ := by
        intro i hi
        have hi' : i < fs.length := by simpa using hi
        simpa only [List.getElem_map] using
          (ih i hi').1 Γ_v htarget (Values.AllValidLifetimes.mem hl (List.getElem_mem hi'))
            (hn.2 _ (List.getElem_mem hi'))
      obtain ⟨gs, hlen, heq, he, hl'⟩ := endable_equiv_list hw
      refine ⟨.cons U n (us.map (Value.substDecl T_d αs τs)) gs, ?_, he, hl'⟩
      constructor
      · exact .cons (by simp only [Value.substDecl]) rfl rfl
          (fun _ _ => .refl rfl) hlen (fun i hi => (heq i hi).1)
      · exact .cons rfl (by simp only [Value.substDecl]) rfl
          (fun _ _ => .refl rfl) hlen.symm (fun i hi => (heq i (by omega)).2)
  case forgetStruct =>
      intro Γ_d Α inside f U U_d βs us fs ht hd hlenβ hlenus hone hfields hforget ih
      subst f fs
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      have hw : ∀ i
          (hi : i < ((U_d.fieldTypes 0 βs us).map (Value.substDecl T_d αs τs)).length),
          ∃ g, EquivType D Δ Γ
              ((U_d.fieldTypes 0 βs us).map (Value.substDecl T_d αs τs))[i] g ∧
            g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ := by
        intro i hi
        have hi' : i < (U_d.fieldTypes 0 βs us).length := by simpa using hi
        simpa only [List.getElem_map] using
          (ih i hi').1 Γ_v htarget
            (TypeDecl.fieldTypes_allLive hD hd hl.1 hl.2 0 (List.getElem_mem hi'))
            (TypeDecl.fieldTypes_noEmptyLifetime hD hd hlenβ hn.1 hn.2
              (List.getElem_mem hi'))
      obtain ⟨gs, hlen, heq, he, hl'⟩ := endable_equiv_list hw
      have hfields' := (TypeDecl.fieldTypes_substDecl (T_d := T_d)
        (αs := αs) (τs := τs) (n := 0) (βs := βs) hD hd (Nat.le_of_eq hlenus)).symm
      refine ⟨.cons U 0 (us.map (Value.substDecl T_d αs τs)) gs, ?_, he, hl'⟩
      constructor
      · exact .adtStruct (by simp only [Value.substDecl]) rfl hd
          (by simpa using hlenβ.symm) hone rfl (fun _ _ => .refl rfl)
          hfields' hlen (fun i hi => (heq i hi).1)
      · exact .consAdt rfl (by simp only [Value.substDecl]) hd
          (by simpa using hlenβ.symm) rfl (fun _ _ => .refl rfl)
          (by omega) hfields' hlen.symm (fun i hi => (heq i (by omega)).2)
  case forgetBot =>
      intro Γ_d Α inside f τ ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _ hl⟩

private theorem Value.lifetimes_subset_allLifetimes (f : Value) :
    f.lifetimes ⊆ f.allLifetimes := by
  induction f using Value.induct with
  | symbolic => simp only [Value.lifetimes, Finset.empty_subset]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union ih₀ ih₁
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union
          (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihp) ihc)
          (Finset.Subset.refl _)) ihf
  | resBorrow _ _ _ _ ihp ihf =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union
        (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihp)
          (Finset.Subset.refl _)) ihf
  | lit => simp only [Value.lifetimes, Finset.empty_subset]
  | var => simp only [Value.lifetimes, Finset.empty_subset]
  | tuple fs ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      intro a ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ih g hg hag)
  | mutBorrow β p c ihp ihc =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ihp) ihc
  | shrBorrow β τ ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | mutLoan β τ ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | shrLoan β τ ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | box τ ih => simpa only [Value.lifetimes, Value.allLifetimes] using ih
  | adt U βs fs ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      apply Finset.union_subset_union (Finset.Subset.refl _)
      intro a ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ih g hg hag)
  | cons U n us fs ihu ihf =>
      simp only [Value.lifetimes, Value.allLifetimes]
      intro a ha
      apply Finset.mem_union_right
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ihf g hg hag)
  | bot τ ih => simp only [Value.lifetimes, Finset.empty_subset]
  | fnPtr n C fs f ihs ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      refine Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) ?_) ih
      intro a ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ihs g hg hag)

/-- A field of a non-pending endable ADT has an equivalent endable,
source-live witness. Struct unfolding may be needed; literal field
endability is not required. -/
theorem TypeDecl.fieldTypes_endable_equiv {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ₀ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlenα : T_d.lifetimes.length = αs.length)
    (hlenτ : T_d.typeVars.length = τs.length)
    (hnot : ¬ AdtLftPending Γ αs)
    (hsel : Values.EndableSel D Δ Γ τs T_d.forget)
    (hαs : ∀ α ∈ αs, LftValidOrBound Γ₀ α)
    (hτs : Values.AllValidLifetimes Γ₀ τs)
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    ∃ τ', EquivType D Δ Γ τ τ' ∧
      τ'.Endable D Δ Γ ∧ τ'.AllValidLifetimes Γ₀ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hcon := (hD.1 T T_d hd).1
  apply Forgettable.substDecl_endable_equiv hD hαs hτs
    (fun a ha => Values.EndableSel.tyArg hcon.2.2.2.2.1 hlenτ hsel ha)
    ((hD.1 T T_d hd).2.2.2.2.2.1 _ hctor f hf)
  · intro a ha hdead
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp
      (TypeDecl.lftArg_mem ha hlenα)
    exact hnot ⟨i, hi, heq ▸ hdead⟩
  · refine Value.allLive_of_lifetimes f (TypeDecl.ctor_fields_LC hD hd n hf) (fun a ha => ?_)
    exact (hcon.1 _ hctor f hf).1 (f.lifetimes_subset_allLifetimes ha)
  · exact hcon.2.1 _ hctor f hf

end BorrowCheck.BC

end
