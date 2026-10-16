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



theorem Value.AllValidLifetimes.of_lifetimes_subset {Γ : LftCtx} {τ : Value}
    (hlc : τ.Closed) (h : τ.lifetimes ⊆ Γ.live) : Value.AllValidLifetimes Γ τ :=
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


/-! ### Validity of instantiated declared types -/

private theorem TypeDecl.substLftVar_LC {Γ : LftCtx} {T_d : TypeDecl} {αs : List (Option LftVar)}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α)
    {a : Option LftVar} (ha : LftVar.Closed a) :
    LftVar.Closed (T_d.substLftVar αs a) := by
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
    ∀ (f : Value) {αs : List (Option LftVar)} {τs : List Value},
      f.AllValidLifetimes Γ' → (∀ α ∈ αs, LftLiveOpt Γ α) →
        Values.AllValidLifetimes Γ τs →
          (f.substDecl T_d αs τs).AllValidLifetimes Γ := by
  suffices H : ∀ (f : Value) (T_d : TypeDecl) (Γ Γ' : LftCtx) (αs : List (Option LftVar))
      (τs : List Value), f.AllValidLifetimes Γ' → (∀ α ∈ αs, LftLiveOpt Γ α) →
        Values.AllValidLifetimes Γ τs → (f.substDecl T_d αs τs).AllValidLifetimes Γ from
    fun f {_} {_} => H f T_d Γ Γ' _ _
  have hsub : ∀ {T_d : TypeDecl} {Γ Γ' : LftCtx} {αs : List (Option LftVar)},
      (∀ α ∈ αs, LftLiveOpt Γ α) → ∀ {x : Option LftVar}, LftLiveOpt Γ' x →
        LftLiveOpt Γ (T_d.substLftVar αs x) := by
    rintro T_d Γ Γ' αs hαs (_ | ⟨a⟩ | b) hx
    · trivial
    · simp only [TypeDecl.substLftVar]
      rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := a) with h | h
      · rw [h]; trivial
      · exact hαs _ h
    · exact hx.elim
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.substDecl, Value.AllValidLifetimes]
  case symbolic => intros; simp only [Value.substDecl, Value.AllValidLifetimes]
  case bot => intros; simp only [Value.substDecl, Value.AllValidLifetimes]
  case var =>
    intro a T_d Γ Γ' αs τs _ _ hτs
    rw [Values.allValidLifetimes_iff] at hτs
    simp only [Value.substDecl, TypeDecl.tyArg]
    split
    · rename_i j _
      cases hj : τs[j]? with
      | none => simp only [Option.getD_none, Value.AllValidLifetimes]
      | some v =>
          simp only [Option.getD_some]
          exact hτs v (List.mem_of_getElem? hj)
    · simp only [Option.getD_none, Value.AllValidLifetimes]
  case tuple =>
    intro vs ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at hf
    rw [Value.substDecl, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ih v hv T_d Γ Γ' αs τs (hf v hv) hαs hτs
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes] at hf
    rw [Value.substDecl, Value.AllValidLifetimes]
    exact ⟨hsub hαs hf.1, ihp T_d Γ Γ' αs τs hf.2.1 hαs hτs, ihc T_d Γ Γ' αs τs hf.2.2 hαs hτs⟩
  case shrBorrow =>
    intro α τ ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes] at hf
    rw [Value.substDecl, Value.AllValidLifetimes]
    exact ⟨hsub hαs hf.1, ih T_d Γ Γ' αs τs hf.2 hαs hτs⟩
  case mutLoan =>
    intro α τ ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes] at hf
    rw [Value.substDecl, Value.AllValidLifetimes]
    exact ⟨hsub hαs hf.1, ih T_d Γ Γ' αs τs hf.2 hαs hτs⟩
  case shrLoan =>
    intro α τ ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes] at hf
    rw [Value.substDecl, Value.AllValidLifetimes]
    exact ⟨hsub hαs hf.1, ih T_d Γ Γ' αs τs hf.2 hαs hτs⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes] at hf
    rw [Value.substDecl, Value.AllValidLifetimes]
    exact ⟨hsub hαs hf.1, hsub hαs hf.2.1, ihp T_d Γ Γ' αs τs hf.2.2.1 hαs hτs,
      ihf T_d Γ Γ' αs τs hf.2.2.2 hαs hτs⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes] at hf
    rw [Value.substDecl, Value.AllValidLifetimes]
    exact ⟨hsub hαs hf.1, hsub hαs hf.2.1, ihp T_d Γ Γ' αs τs hf.2.2.1 hαs hτs,
      ihc T_d Γ Γ' αs τs hf.2.2.2.1 hαs hτs, ihf T_d Γ Γ' αs τs hf.2.2.2.2 hαs hτs⟩
  case box =>
    intro τ ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes] at hf
    rw [Value.substDecl, Value.AllValidLifetimes]
    exact ih T_d Γ Γ' αs τs hf hαs hτs
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes] at hf
    rw [Value.substDecl, Value.AllValidLifetimes]
    exact ⟨ih₀ T_d Γ Γ' αs τs hf.1 hαs hτs, ih₁ T_d Γ Γ' αs τs hf.2 hαs hτs⟩
  case adt =>
    intro U βs υs ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at hf
    rw [Value.substDecl, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp ha
      exact hsub hαs (hf.1 β hβ)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ih v hv T_d Γ Γ' αs τs (hf.2 v hv) hαs hτs
  case cons =>
    intro U n υs ws _ ihw T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at hf
    rw [Value.substDecl, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ihw v hv T_d Γ Γ' αs τs (hf v hv) hαs hτs
  case fnPtr =>
    intro n C υs τ _ _ ihop T_d Γ Γ' αs τs hf hαs hτs
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ'.lifetimes ∪ (Value.fnPtr n C υs τ).allLifetimes ∪
      (Γ.lifetimes ∪ ((Value.fnPtr n C υs τ).substDecl T_d αs τs).allLifetimes ∪
        T_d.boundLifetimes)) n
    obtain ⟨hC, hυs, hτ⟩ := hf.fnPtr_forall (hfr.mono Finset.subset_union_left)
    have hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes := fun β hβ hb =>
      hfr.not_mem hβ (Finset.mem_union_right _ (Finset.mem_union_right _ hb))
    have hnot : ∀ x ∈ (Value.fnPtr n C υs τ).allLifetimes, ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    obtain ⟨hlC, hlυs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := υs) (τ := τ)
    have hαs' : ∀ α ∈ T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs,
        LftLiveOpt (Γ.addLives βs) α := by
      intro α hα
      simp only [TypeDecl.extendArgs, List.mem_append, List.mem_map, List.mem_range] at hα
      rcases hα with ⟨i, -, rfl⟩ | ⟨β, hβ, rfl⟩
      · cases hi : αs[i]? with
        | none =>
            simp only [List.getElem?_map, hi, Option.map_none, Option.getD_none]
            trivial
        | some a =>
            have ha := hαs a (List.mem_of_getElem? hi)
            have ha' : a.map (LftVar.shift 0) = a := by
              rcases a with _ | ⟨γ⟩ | b
              · rfl
              · rfl
              · exact ha.elim
            simp only [List.getElem?_map, hi, Option.map_some, Option.getD_some, ha']
            exact ha.addLives
      · exact LftLive.addLives_iff.mpr (Or.inr hβ)
    have hτs' : Values.AllValidLifetimes (Γ.addLives βs) (τs.map (Value.shiftLft 0)) := by
      rw [Values.allValidLifetimes_iff] at hτs ⊢
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ((hτs v hv).mono fun α hα => LftLive.addLives_iff.mpr (Or.inl hα)).shiftLft 0
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C υs τ).allLifetimes) →
        ((v.openLft 0 (βs.map some)).substDecl (T_d.extendLfts βs)
          (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs)
          (τs.map (Value.shiftLft 0))).AllValidLifetimes (Γ.addLives βs) →
        ((v.substDecl T_d (αs.map (·.map (LftVar.shift 0))) (τs.map (Value.shiftLft 0))).openBody
          (βs.map some)).AllValidLifetimes (Γ.addLives βs) := by
      intro v hv h
      rw [Value.openBody, Value.substDecl_openLft_extend hT v 0 αs τs
        fun β hβ hx => hnot _ (hv _ hx) β hβ rfl]
      exact h
    rw [Value.substDecl, Value.AllValidLifetimes]
    refine ⟨βs, hfr.mono fun x hx => ?_, ?_, ?_, ?_⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (by rw [Value.substDecl]; exact hx)))
    · rw [LftVarConstraint.openBody, TypeDecl.substConstraints_openLft_extend hT 0 αs
        fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl]
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ⟨hsub hαs' (hC c₀ hc₀).1, hsub hαs' (hC c₀ hc₀).2⟩
    · rw [Values.allValidLifetimes_iff]
      intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      exact hcomp v (hlυs v hv) ((ihop 0 (βs.map some)).1 v hv _ _ _ _ _ (hυs v hv) hαs' hτs')
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 _ _ _ _ _ hτ hαs' hτs')

/-- The fields of a well-formed declaration are locally closed. -/
theorem TypeDecl.ctor_fields_LC {D : DeclCtx} (hD : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    {f : Value} (hf : f ∈ (T_d.ctor n).fields) : f.ClosedIn [] := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ((hD.1 T T_d hd).2.1 _ hctor i hi).closed

/-- A locally closed declared type has valid lifetimes in the context whose live
    lifetimes are its own. -/
theorem Value.allValid_own {f : Value} (hf : f.ClosedIn []) :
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
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (hτs : Values.AllValidLifetimes Γ τs)
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Value.AllValidLifetimes Γ τ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  exact Value.substDecl_allValid f (Value.allValid_own (TypeDecl.ctor_fields_LC hD hd n hf))
    hαs hτs

private theorem Value.substDecl_allLive {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (hτs : Values.AllValidLifetimes Γ τs)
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
  | nil => exact ⟨[], rfl, by simp, True.intro, by rw [Values.AllValidLifetimes]; trivial⟩
  | cons f fs ih =>
      obtain ⟨g, heq, he, hl⟩ := h 0 (by simp)
      obtain ⟨gs, hlen, heqs, hes, hls⟩ := ih (fun i hi => h (i + 1) (by simpa using hi))
      refine ⟨g :: gs, by simp [hlen], ?_, ⟨he, hes⟩,
        by rw [Values.AllValidLifetimes]; exact ⟨hl, hls⟩⟩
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
  | nil => exact ⟨[], rfl, by simp, True.intro, by rw [Values.AllValidLifetimes]; trivial⟩
  | cons f fs ih =>
      cases bs with
      | nil => exact ⟨f :: fs, rfl, fun _ _ => ⟨.refl rfl, .refl rfl⟩, True.intro, hl⟩
      | cons b bs =>
          have hh : ∃ g, EquivType D Δ Γ f g ∧
              (b = true → g.Endable D Δ Γ) ∧ g.AllValidLifetimes Γ₀ := by
            by_cases hb : b = true
            · obtain ⟨g, heq, he, hl'⟩ := h 0 (by simp) (by simpa using hb)
              exact ⟨g, heq, fun _ => he, hl'⟩
            · rw [Values.AllValidLifetimes] at hl
              exact ⟨f, ⟨.refl rfl, .refl rfl⟩, fun hb' => (hb hb').elim, hl.1⟩
          obtain ⟨g, heq, he, hl'⟩ := hh
          obtain ⟨gs, hlen, heqs, hes, hls⟩ := ih (by rw [Values.AllValidLifetimes] at hl; exact hl.2)
            (fun i hi hb => h (i + 1) (by simpa using hi) (by simpa using hb))
          refine ⟨g :: gs, by simp [hlen], ?_, ⟨he, hes⟩,
            by rw [Values.AllValidLifetimes]; exact ⟨hl', hls⟩⟩
          intro i hi
          cases i with
          | zero => exact heq
          | succ i => exact heqs i (by simpa using hi)

private theorem Forgettable.substDecl_endable_equiv
    {D : DeclCtx} {Δ Δ_d : TyVarCtx} {Γ Γ₀ : LftCtx}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs : List Value}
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
      refine ⟨.ifThenElse s f₀ f₁, ?_, ⟨hend₀, hend₁⟩,
        by rw [Value.AllValidLifetimes]; exact ⟨hl₀, hl₁⟩⟩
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
          (.resLoan α τ_p τ_c β τ_f)
          (by rw [Value.AllValidLifetimes]; exact hl)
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
          (.resBorrow α τ_p β τ_f)
          (by rw [Value.AllValidLifetimes]; exact hl)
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
          (ih i hi').1 Γ_v htarget (Values.allValidLifetimes_iff.mp hl _ (List.getElem_mem hi'))
            (hn _ (List.getElem_mem hi'))
      obtain ⟨gs, hlen, heq, he, hl'⟩ := endable_equiv_list hw
      refine ⟨.tuple gs, ?_, he, by rw [Value.AllValidLifetimes]; exact hl'⟩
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
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.mutBorrow β p c)
          (by rw [Value.AllValidLifetimes]; exact hl)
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
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.mutLoan β τ)
          (by rw [Value.AllValidLifetimes]; exact hl)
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
      · have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.shrLoan β τ)
          (by rw [Value.AllValidLifetimes]; exact hl)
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
      have hbase := Value.substDecl_allLive (T_d := T_d) hαs hτs (.adt U βs us)
          (by rw [Value.AllValidLifetimes]; exact hl)
      simp only [Value.substDecl, Value.AllValidLifetimes] at hbase
      have hw : ∀ i (hi : i < (us.map (Value.substDecl T_d αs τs)).length),
          U_d.forget[i]? = some true →
          ∃ g, EquivType D Δ Γ (us.map (Value.substDecl T_d αs τs))[i] g ∧
            g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ := by
        intro i hi hb
        have hi' : i < us.length := by simpa using hi
        simpa only [List.getElem_map] using
          (ih i hi' hb).1 Γ_v htarget
            (Values.allValidLifetimes_iff.mp hl.2 _ (List.getElem_mem hi'))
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
      · rw [Value.AllValidLifetimes]
        exact ⟨hbase.1, hl'⟩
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
          (ih i hi').1 Γ_v htarget (Values.allValidLifetimes_iff.mp hl _ (List.getElem_mem hi'))
            (hn.2 _ (List.getElem_mem hi'))
      obtain ⟨gs, hlen, heq, he, hl'⟩ := endable_equiv_list hw
      refine ⟨.cons U n (us.map (Value.substDecl T_d αs τs)) gs, ?_, he,
        by rw [Value.AllValidLifetimes]; exact hl'⟩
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
      refine ⟨.cons U 0 (us.map (Value.substDecl T_d αs τs)) gs, ?_, he,
        by rw [Value.AllValidLifetimes]; exact hl'⟩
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
  · refine Value.allLive_of_lifetimes f (TypeDecl.ctor_fields_LC hD hd n hf) (fun a ha => ?_)
    exact (hcon.1 _ hctor f hf).1 (f.lifetimes_subset_allLifetimes ha)
  · exact hcon.2.1 _ hctor f hf

end BorrowCheck.BC

end
