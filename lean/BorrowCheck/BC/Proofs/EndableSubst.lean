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
  rcases hb with ⟨i, hi, C, _, hmove⟩ | ⟨i, hi, hvar, heq⟩ | ⟨i, hi, _, _, _⟩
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
  rcases ha with ⟨i, hi, C, _, hmove⟩ | ⟨i, hi, hvar, heq⟩ | ⟨i, hi, _, _, _⟩
  · exact absurd hmove.2 (by simp)
  · simp only [TyVarConstraint.mk.injEq, and_true] at heq
    subst a
    rw [TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact h.get i (by omega) hvar

/-! ### Liveness of instantiated field types -/

private theorem Values.AllValidLifetimes.of_mem {Γ : LftCtx} {τs : List Value}
    (h : ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ) : Values.AllValidLifetimes Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih => exact ⟨h τ (by simp), ih (fun w hw => h w (by simp [hw]))⟩

private theorem Values.AllValidLifetimes.mem {Γ : LftCtx} {τs : List Value}
    (h : Values.AllValidLifetimes Γ τs) {τ : Value} (hτ : τ ∈ τs) : Value.AllValidLifetimes Γ τ := by
  induction τs with
  | nil => simp at hτ
  | cons w ws ih =>
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact h.1
      · exact ih h.2 hmem

/-- `Value.AllValidLifetimes` implies liveness of every lifetime the value mentions. -/
private theorem Value.lifetimes_allLive {Γ : LftCtx} :
    ∀ {τ : Value}, Value.AllValidLifetimes Γ τ → ∀ α ∈ τ.lifetimes, LftLive Γ α := by
  have hopt : ∀ {a : Option Lifetime}, LftLiveOpt Γ a →
      ∀ α ∈ a.toList.toFinset, LftLive Γ α := by
    rintro (_ | a) h α hα
    · simp at hα
    · rw [show α = a by simpa using hα]; exact h
  have hlist : ∀ {a : List (Option Lifetime)}, (∀ β ∈ a, LftLiveOpt Γ β) →
      ∀ α ∈ (a.flatMap Option.toList).toFinset, LftLive Γ α := by
    intro a h α hα
    simp only [List.mem_toFinset, List.mem_flatMap] at hα
    obtain ⟨β, hβ, hαβ⟩ := hα
    exact hopt (h β hβ) α (by simpa using hαβ)
  intro τ
  induction τ using Value.induct with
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
  | fnPtr τs τ ihs ih =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨w, hw, haw⟩
        · simp at ha
        · exact ihs w hw (Values.AllValidLifetimes.mem h.1 hw) a haw
      · exact ih h.2 a ha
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

/-- `Value.AllValidLifetimes` is exactly liveness of every lifetime the value mentions. -/
private theorem Value.allLive_of_lifetimes {Γ : LftCtx} :
    ∀ τ : Value, (∀ α ∈ τ.lifetimes, LftLive Γ α) → Value.AllValidLifetimes Γ τ := by
  have hopt : ∀ {a : Option Lifetime},
      (∀ α ∈ a.toList.toFinset, LftLive Γ α) → LftLiveOpt Γ a := by
    rintro (_ | a) h
    · trivial
    · exact h a (by simp)
  have hlist : ∀ {a : List (Option Lifetime)},
      (∀ α ∈ (a.flatMap Option.toList).toFinset, LftLive Γ α) →
        ∀ β ∈ a, LftLiveOpt Γ β := by
    intro a h β hβ
    refine hopt (fun α hα => h α ?_)
    simp only [List.mem_toFinset, List.mem_flatMap]
    exact ⟨β, hβ, by simpa using hα⟩
  intro τ
  induction τ using Value.induct with
  | symbolic => intro h; trivial
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      exact ⟨ih₀ (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ih₁ (fun a ha => h a (by simp [Value.lifetimes, ha]))⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      exact ⟨hopt (fun a ha => h a (by simp [Value.lifetimes, ha])),
        hopt (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ihp (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ihc (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ihf (fun a ha => h a (by simp [Value.lifetimes, ha]))⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      exact ⟨hopt (fun a ha => h a (by simp [Value.lifetimes, ha])),
        hopt (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ihp (fun a ha => h a (by simp [Value.lifetimes, ha])),
        ihf (fun a ha => h a (by simp [Value.lifetimes, ha]))⟩
  | lit => intro _; trivial
  | var => intro _; trivial
  | bot => intro _; trivial
  | shrBorrow α τ ih =>
      intro h
      exact ⟨hopt (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_left _ ha)),
        ih (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_right _ ha))⟩
  | mutLoan α τ ih =>
      intro h
      exact ⟨hopt (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_left _ ha)),
        ih (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_right _ ha))⟩
  | shrLoan α τ ih =>
      intro h
      exact ⟨hopt (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_left _ ha)),
        ih (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_right _ ha))⟩
  | box τ ih => intro h; exact ih (fun a ha => h a (by simpa [Value.lifetimes] using ha))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      refine ⟨hopt (fun a ha => h a (by
          simp only [Value.lifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ ha))), ?_, ?_⟩
      · exact ihp (fun a ha => h a (by
          simp only [Value.lifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
      · exact ihc (fun a ha => h a (by
          simp only [Value.lifetimes]; exact Finset.mem_union_right _ ha))
  | tuple τs ih =>
      intro h
      refine Values.AllValidLifetimes.of_mem (fun w hw => ih w hw (fun a ha => h a ?_))
      simpa only [Value.lifetimes] using Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩)
  | fnPtr τs τ ihs ih =>
      intro h
      refine ⟨Values.AllValidLifetimes.of_mem (fun w hw => ihs w hw (fun a ha => h a ?_)),
        ih (fun a ha => h a ?_)⟩
      · simp only [Value.lifetimes]
        exact Finset.mem_union_left _ (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩))
      · simp only [Value.lifetimes]
        exact Finset.mem_union_right _ ha
  | adt U βs τs ih =>
      intro h
      refine ⟨hlist (fun a ha => h a (by
          simp only [Value.lifetimes]; exact Finset.mem_union_left _ ha)), ?_⟩
      refine Values.AllValidLifetimes.of_mem (fun w hw => ih w hw (fun a ha => h a ?_))
      simp only [Value.lifetimes]
      exact Finset.mem_union_right _ (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩))
  | cons U n τs υs ihτ ihυ =>
      intro h
      refine Values.AllValidLifetimes.of_mem (fun w hw => ihυ w hw (fun a ha => h a ?_))
      simp only [Value.lifetimes]
      exact Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩)

theorem Value.AllValidLifetimes.of_lifetimes_subset {Γ : LftCtx} {τ : Value}
    (h : τ.lifetimes ⊆ Γ.live) : Value.AllValidLifetimes Γ τ :=
  Value.allLive_of_lifetimes τ (fun _ ha => h ha)

/-- **Every instantiated field type of a live folded ADT is live.**

    A declared field type mentions only the declaration's own binders, so after
    substitution it can only mention lifetimes coming from the ADT's lifetime
    arguments or from its type arguments -- all of which are live. -/
theorem TypeDecl.fieldTypes_allLive {Γ : LftCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (hτs : Values.AllValidLifetimes Γ τs)
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Value.AllValidLifetimes Γ τ := by
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hτ
  refine Value.allLive_of_lifetimes _ (fun α hα => ?_)
  rcases Value.mem_substDecl_lifetimes _ hα with hmem | ⟨v, hv, hvα⟩
  · exact hαs _ hmem
  · exact Value.lifetimes_allLive (Values.AllValidLifetimes.mem hτs hv) α hvα

private theorem Value.noEmptyLifetime_substDecl {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : T_d.lifetimes.length = αs.length)
    (hαs : ∀ α ∈ αs, α ≠ none)
    (hτs : ∀ τ ∈ τs, τ.noEmptyLifetime) :
    ∀ {f : Value}, f.noEmptyLifetime →
      (∀ a ∈ f.allLifetimes, a ∈ T_d.boundLifetimes) →
      (f.substDecl T_d αs τs).noEmptyLifetime := by
  have hopt : ∀ {β : Option Lifetime}, β ≠ none →
      (∀ a, β = some a → a ∈ T_d.boundLifetimes) →
      β.bind (T_d.lftArg αs) ≠ none := by
    intro β hne hb
    cases β with
    | none => exact (hne rfl).elim
    | some a => exact hαs _ (TypeDecl.lftArg_mem (hb a rfl) hlen)
  intro f
  induction f using Value.induct with
  | symbolic => intro hn hb; simp only [Value.substDecl, Value.noEmptyLifetime]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.substDecl, Value.noEmptyLifetime]
      exact ⟨ih₀ hn.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ih₁ hn.2 (fun a ha => hb a (by simp [Value.allLifetimes, ha]))⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.substDecl, Value.noEmptyLifetime]
      exact ⟨hopt hn.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        hopt hn.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihp hn.2.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihc hn.2.2.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihf hn.2.2.2.2 (fun a ha => hb a (by simp [Value.allLifetimes, ha]))⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro hn hb
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.substDecl, Value.noEmptyLifetime]
      exact ⟨hopt hn.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        hopt hn.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihp hn.2.2.1 (fun a ha => hb a (by simp [Value.allLifetimes, ha])),
        ihf hn.2.2.2 (fun a ha => hb a (by simp [Value.allLifetimes, ha]))⟩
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
      exact ih f hf (hne f hf)
        (fun a ha => hb a (Values.mem_foldl_allLifetimes hf ha))
  | fnPtr fs f ihs ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map]
      refine ⟨?_, ih hne.2 (fun a ha => hb a (Finset.mem_union_right _ ha))⟩
      rintro _ ⟨g, hg, rfl⟩
      exact ihs g hg (hne.1 g hg)
        (fun a ha => hb a (Finset.mem_union_left _ (Values.mem_foldl_allLifetimes hg ha)))
  | mutBorrow β p c ihp ihc =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hne.1 (fun a ha => hb a ?_), ihp hne.2.1 ?_, ihc hne.2.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
      · exact fun a ha => hb a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | shrBorrow β τ ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hne.1 (fun a ha => hb a ?_), ih hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | mutLoan β τ ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hne.1 (fun a ha => hb a ?_), ih hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | shrLoan β τ ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime]
      refine ⟨hopt hne.1 (fun a ha => hb a ?_), ih hne.2 ?_⟩
      · simp only [ha]
        exact Finset.mem_union_left _ (by simp)
      · exact fun a ha => hb a (Finset.mem_union_right _ ha)
  | box τ ih =>
      simpa only [Value.substDecl, Value.noEmptyLifetime, Value.allLifetimes] using ih
  | adt U βs fs ih =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨β, hβ, rfl⟩
        exact hopt (hne.1 β hβ) (fun a ha => hb a (Finset.mem_union_left _ (by
          simp only [List.mem_toFinset, List.mem_flatMap]
          exact ⟨β, hβ, by simp [ha]⟩)))
      · rintro _ ⟨f, hf, rfl⟩
        exact ih f hf (hne.2 f hf)
          (fun a ha => hb a (Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hf ha)))
  | cons U n fs gs ihf ihg =>
      intro hne hb
      simp only [Value.noEmptyLifetime, Value.allLifetimes] at hne hb
      simp only [Value.substDecl, Value.noEmptyLifetime, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨f, hf, rfl⟩
        exact ihf f hf (hne.1 f hf)
          (fun a ha => hb a (Finset.mem_union_left _ (Values.mem_foldl_allLifetimes hf ha)))
      · rintro _ ⟨g, hg, rfl⟩
        exact ihg g hg (hne.2 g hg)
          (fun a ha => hb a (Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hg ha)))
  | bot τ ih =>
      simpa only [Value.substDecl, Value.noEmptyLifetime, Value.allLifetimes] using ih

private theorem TypeDecl.fieldTypes_noEmptyLifetime {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    {βs : List (Option Lifetime)} {υs : List Value}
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

private theorem Value.substDecl_allLive {Γ : LftCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (hτs : Values.AllValidLifetimes Γ τs)
    (f : Value) : (f.substDecl T_d αs τs).AllValidLifetimes Γ := by
  refine Value.allLive_of_lifetimes _ (fun α hα => ?_)
  rcases Value.mem_substDecl_lifetimes _ hα with hmem | ⟨v, hv, hvα⟩
  · exact hαs _ hmem
  · exact Value.lifetimes_allLive (Values.AllValidLifetimes.mem hτs hv) α hvα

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
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hD : D.WellFormed)
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ₀ α)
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
      intro Γ_d Α inside f τs τ ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _⟩
  case forgetSymbolic =>
      intros; rename_i he
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _⟩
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
      have hnot : ¬ LftDead Γ (α.bind (T_d.lftArg αs)) := by
        cases α with
        | none => exact (hn.1 rfl).elim
        | some α => exact htarget α hl.1
      refine ⟨.resLoan (α.bind (T_d.lftArg αs)) (τ_p.substDecl T_d αs τs)
        τ'_c (β.bind (T_d.lftArg αs)) τ'_f, ?_, ?_, ?_⟩
      · exact ⟨.resLoan (by simp only [Value.substDecl]) rfl
            (.refl rfl) (.refl rfl) (.refl rfl) hc.1.of_empty_alpha hf.1,
          .resLoan rfl (by simp only [Value.substDecl])
            (.refl rfl) (.refl rfl) (.refl rfl) hc.2.of_empty_alpha hf.2⟩
      · exact ⟨hec, hef, fun hd => (hnot hd).elim⟩
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs
          (.resLoan α τ_p τ_c β τ_f)
        simp only [Value.substDecl, Value.AllValidLifetimes] at hbase ⊢
        exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hlc, hlf⟩
  case forgetResBorrow =>
      intro Γ_d Α inside f α β τ_p τ_f ht hcurrent ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ'_p, hp, hep, hlp⟩ := ih.2 Γ_v htarget hl.2.2.1 hn.2.2.1
      have hnot : ¬ LftDead Γ (β.bind (T_d.lftArg αs)) := by
        cases β with
        | none => exact (hn.2.1 rfl).elim
        | some β => exact htarget β hl.2.1
      refine ⟨.resBorrow (α.bind (T_d.lftArg αs)) τ'_p
        (β.bind (T_d.lftArg αs)) (τ_f.substDecl T_d αs τs), ?_, ?_, ?_⟩
      · exact ⟨.resBorrow (by simp only [Value.substDecl]) rfl
            (.refl rfl) (.refl rfl) hp.1.of_empty_alpha (.refl rfl),
          .resBorrow rfl (by simp only [Value.substDecl])
            (.refl rfl) (.refl rfl) hp.2.of_empty_alpha (.refl rfl)⟩
      · exact ⟨hep, fun hd => (hnot hd).elim⟩
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs
          (.resBorrow α τ_p β τ_f)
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
        Value.substDecl_allLive hαs hτs _⟩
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
        Value.substDecl_allLive hαs hτs _⟩
  case forgetMutBorrow =>
      intro Γ_d Α inside f β p c ht hsub hforget ihsub ih
      subst f
      refine ⟨?_, ih.1⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨c', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl.2.2 hn.2.2
      have hnot : ¬ LftDead Γ (β.bind (T_d.lftArg αs)) := by
        cases β with
        | none => exact (hn.1 rfl).elim
        | some β => exact htarget β hl.1
      refine ⟨.mutBorrow (β.bind (T_d.lftArg αs)) (p.substDecl T_d αs τs) c',
        ?_, ?_, ?_⟩
      · exact ⟨.mutBorrow (by simp only [Value.substDecl]) rfl
            (.refl rfl) (.refl rfl) heq.1.of_empty_alpha,
          .mutBorrow rfl (by simp only [Value.substDecl])
            (.refl rfl) (.refl rfl) heq.2.of_empty_alpha⟩
      · exact ⟨fun hd => (hnot hd).elim, hend⟩
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.mutBorrow β p c)
        simp only [Value.substDecl, Value.AllValidLifetimes] at hbase ⊢
        exact ⟨hbase.1, hbase.2.1, hl'⟩
  case forgetShrBorrow =>
      intro Γ_d Α inside f β τ ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simp only [Value.substDecl, Value.Endable],
        Value.substDecl_allLive hαs hτs _⟩
  case forgetMutLoan =>
      intro Γ_d Α inside f β τ ht hforget hallow ih
      subst f
      refine ⟨?_, ih.1⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl.2 hn.2
      refine ⟨.mutLoan (β.bind (T_d.lftArg αs)) τ', ?_, ?_, ?_⟩
      · exact ⟨.mutLoan (by simp only [Value.substDecl]) rfl (.refl rfl) heq.1,
          .mutLoan rfl (by simp only [Value.substDecl]) (.refl rfl) heq.2⟩
      · simpa only [Value.Endable] using hend
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.mutLoan β τ)
        simp only [Value.substDecl, Value.AllValidLifetimes] at hbase ⊢
        exact ⟨hbase.1, hl'⟩
  case forgetShrLoan =>
      intro Γ_d Α inside f β τ ht hforget hallow ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      obtain ⟨τ', heq, hend, hl'⟩ := ih.1 Γ_v htarget hl.2 hn.2
      refine ⟨.shrLoan (β.bind (T_d.lftArg αs)) τ', ?_, ?_, ?_⟩
      · exact ⟨.shrLoan (by simp only [Value.substDecl]) rfl (.refl rfl)
            (heq.1.mono_alpha (Finset.empty_subset _)),
          .shrLoan rfl (by simp only [Value.substDecl]) (.refl rfl)
            (heq.2.mono_alpha (Finset.empty_subset _))⟩
      · simpa only [Value.Endable] using hend
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.shrLoan β τ)
        simp only [Value.substDecl, Value.AllValidLifetimes] at hbase ⊢
        exact ⟨hbase.1, hl'⟩
  case forgetAdt =>
      intro Γ_d Α inside f U U_d βs us ht hd hlenβ hlenus hlft hforget ih
      subst f
      refine ⟨?_, trivial⟩
      intro Γ_v htarget hl hn
      simp only [Value.AllValidLifetimes, Value.noEmptyLifetime] at hl hn
      have hnot : ¬ AdtLftPending Γ (βs.map (fun β => β.bind (T_d.lftArg αs))) := by
        rintro ⟨i, hi, hdead⟩
        have hi' : i < βs.length := by simpa using hi
        rw [List.getElem_map] at hdead
        have hβlive := hl.1 _ (List.getElem_mem hi')
        have hβne := hn.1 _ (List.getElem_mem hi')
        cases hβ : βs[i] with
        | none => exact hβne hβ
        | some β =>
            simp only [hβ, LftLiveOpt] at hβlive
            simp only [hβ, Option.bind_some] at hdead
            exact htarget β hβlive hdead
      have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.adt U βs us)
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
      refine ⟨.adt U (βs.map (fun β => β.bind (T_d.lftArg αs))) gs, ?_, ?_, ?_⟩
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
            (TypeDecl.fieldTypes_allLive hl.1 hl.2 0 (List.getElem_mem hi'))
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
        Value.substDecl_allLive hαs hτs _⟩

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
  | fnPtr fs f ihs ih =>
      simp only [Value.lifetimes, Value.allLifetimes]
      refine Finset.union_subset_union ?_ ih
      intro a ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨g, hg, hag⟩
      · simp at ha
      · exact Values.mem_foldl_allLifetimes hg (ihs g hg hag)

/-- A field of a non-pending endable ADT has an equivalent endable,
source-live witness. Struct unfolding may be needed; literal field
endability is not required. -/
theorem TypeDecl.fieldTypes_endable_equiv {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ₀ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlenα : T_d.lifetimes.length = αs.length)
    (hlenτ : T_d.typeVars.length = τs.length)
    (hnot : ¬ AdtLftPending Γ αs)
    (hsel : Values.EndableSel D Δ Γ τs T_d.forget)
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ₀ α)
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
  · apply Value.allLive_of_lifetimes
    intro a ha
    exact (hcon.1 _ hctor f hf).1 (f.lifetimes_subset_allLifetimes ha)
  · exact hcon.2.1 _ hctor f hf

end BorrowCheck.BC

end
