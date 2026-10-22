/-
  BorrowCheck.BC.Proofs.EndableSubst — sources for instantiated field types.

  Forget constraints select the arguments required by non-pending ADT
  endability. A field may need to unfold a Forgettable-Struct to obtain an
  endable source; literal field endability is not preserved by folding.
-/
module

public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.CompatClosed

@[expose] public section

namespace BorrowCheck.BC

/-- The Forget-selected endability premise of `Endable-Adt`, read at a named
    type variable. -/
theorem Value.Endable.tyArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlenτ : T_d.typeVars.length = τs.length)
    (h : ∀ j (hj : j < τs.length), T_d.forget[j]? = some true → Value.Endable D Δ Γ τs[j])
    {a : String} (ha : TyVarForget T_d.tyVarCtx a) :
    Value.Endable D Δ Γ ((T_d.tyArg τs a).getD (.var a)) := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨i, hi, C, _, hmove⟩ | ⟨i, hi, hvar, heq⟩ | ⟨_, _, _, heq⟩
  · exact absurd hmove.2 (by simp)
  · simp only [TyVarConstraint.mk.injEq, and_true] at heq
    subst a
    rw [TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact h i (by omega) hvar
  · exact absurd heq (by simp)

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

/-- An instantiated optional free lifetime is valid when the arguments are. -/
theorem TypeDecl.liveOpt_bind_lftArg {Γ : LftCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (x : Option Lifetime) :
    LftLiveOpt Γ (x.bind (T_d.lftArg αs)) := by
  rcases x with _ | a
  · trivial
  · rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := a) with h | h
    · simp only [Option.bind_some, h]
      trivial
    · exact hαs _ h

/-- **Instantiation keeps lifetimes valid.** The lifetimes of the declared type
    are valid in some context `Γ'` (they are its own binders, which are
    replaced), and the arguments are valid in `Γ`. -/
theorem Value.substDecl_allValid {Γ Γ' : LftCtx} {T_d : TypeDecl} :
    ∀ (f : Value) {αs : List (Option Lifetime)} {τs : List Value},
      f.AllValidLifetimes Γ' → (∀ α ∈ αs, LftLiveOpt Γ α) →
        Values.AllValidLifetimes Γ τs →
          (f.substDecl T_d (αs.map LftVar.ofOpt) τs).AllValidLifetimes Γ := by
  suffices H : ∀ (f : Value) (T_d : TypeDecl) (Γ Γ' : LftCtx) (αs : List (Option Lifetime))
      (τs : List Value), f.AllValidLifetimes Γ' → (∀ α ∈ αs, LftLiveOpt Γ α) →
        Values.AllValidLifetimes Γ τs →
          (f.substDecl T_d (αs.map LftVar.ofOpt) τs).AllValidLifetimes Γ from
    fun f {_} {_} => H f T_d Γ Γ' _ _
  have hsub : ∀ {T_d : TypeDecl} {Γ Γ' : LftCtx} {αs : List (Option Lifetime)},
      (∀ α ∈ αs, LftLiveOpt Γ α) → ∀ {x : Option LftVar}, LftLiveOptV Γ' x →
        LftLiveOptV Γ (T_d.substLftVar (αs.map LftVar.ofOpt) x) := by
    rintro T_d Γ Γ' αs hαs x ⟨a, rfl, -⟩
    rw [TypeDecl.substLftVar_ofOpt, LftLiveOptV_ofOpt]
    exact TypeDecl.liveOpt_bind_lftArg hαs a
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.substDecl, Value.AllValidLifetimes_lit]
  case symbolic => intros; simp only [Value.substDecl, Value.AllValidLifetimes_symbolic]
  case bot => intros; simp only [Value.substDecl, Value.AllValidLifetimes_bot]
  case var =>
    intro a T_d Γ Γ' αs τs _ _ hτs
    rw [Values.allValidLifetimes_iff] at hτs
    simp only [Value.substDecl, TypeDecl.tyArg]
    split
    · rename_i j _
      cases hj : τs[j]? with
      | none => simp only [Option.getD_none, Value.AllValidLifetimes_var]
      | some v =>
          simp only [Option.getD_some]
          exact hτs v (List.mem_of_getElem? hj)
    · simp only [Option.getD_none, Value.AllValidLifetimes_var]
  case tuple =>
    intro vs ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_tuple] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_tuple]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ih v hv T_d Γ Γ' αs τs (hf v hv) hαs hτs
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_mutBorrow] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_mutBorrow]
    exact ⟨hsub hαs hf.1, ihp T_d Γ Γ' αs τs hf.2.1 hαs hτs, ihc T_d Γ Γ' αs τs hf.2.2 hαs hτs⟩
  case shrBorrow =>
    intro α τ ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_shrBorrow] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_shrBorrow]
    exact ⟨hsub hαs hf.1, ih T_d Γ Γ' αs τs hf.2 hαs hτs⟩
  case mutLoan =>
    intro α τ ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_mutLoan] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_mutLoan]
    exact ⟨hsub hαs hf.1, ih T_d Γ Γ' αs τs hf.2 hαs hτs⟩
  case shrLoan =>
    intro α τ ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_shrLoan] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_shrLoan]
    exact ⟨hsub hαs hf.1, ih T_d Γ Γ' αs τs hf.2 hαs hτs⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_resBorrow] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_resBorrow]
    exact ⟨hsub hαs hf.1, hsub hαs hf.2.1, ihp T_d Γ Γ' αs τs hf.2.2.1 hαs hτs,
      ihf T_d Γ Γ' αs τs hf.2.2.2 hαs hτs⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_resLoan] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_resLoan]
    exact ⟨hsub hαs hf.1, hsub hαs hf.2.1, ihp T_d Γ Γ' αs τs hf.2.2.1 hαs hτs,
      ihc T_d Γ Γ' αs τs hf.2.2.2.1 hαs hτs, ihf T_d Γ Γ' αs τs hf.2.2.2.2 hαs hτs⟩
  case box =>
    intro τ ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_box] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_box]
    exact ih T_d Γ Γ' αs τs hf hαs hτs
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_ifThenElse] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_ifThenElse]
    exact ⟨ih₀ T_d Γ Γ' αs τs hf.1 hαs hτs, ih₁ T_d Γ Γ' αs τs hf.2 hαs hτs⟩
  case adt =>
    intro U βs υs ih T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_adt] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_adt]
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp ha
      exact hsub hαs (hf.1 β hβ)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ih v hv T_d Γ Γ' αs τs (hf.2 v hv) hαs hτs
  case cons =>
    intro U n υs ws _ ihw T_d Γ Γ' αs τs hf hαs hτs
    rw [Value.AllValidLifetimes_cons] at hf
    rw [Value.substDecl, Value.AllValidLifetimes_cons]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ihw v hv T_d Γ Γ' αs τs (hf v hv) hαs hτs
  case fnPtr =>
    intro n C υs τ _ _ ihop T_d Γ Γ' αs τs hf hαs hτs
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ'.lifetimes ∪ (Value.fnPtr n C υs τ).allLifetimes ∪
      (Γ.lifetimes ∪ ((Value.fnPtr n C υs τ).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        T_d.boundLifetimes)) n
    obtain ⟨hC, hυs, hτ⟩ := hf.fnPtr_forall (hfr.mono Finset.subset_union_left)
    have hT : ∀ β ∈ βs, β ∉ T_d.boundLifetimes := fun β hβ hb =>
      hfr.not_mem hβ (Finset.mem_union_right _ (Finset.mem_union_right _ hb))
    have hnot : ∀ x ∈ (Value.fnPtr n C υs τ).allLifetimes, ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    obtain ⟨hlC, hlυs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := υs) (τ := τ)
    have hαs' : ∀ α ∈ T_d.extendArgsOpt αs βs, LftLiveOpt (Γ.addLives βs) α := by
      intro α hα
      simp only [TypeDecl.extendArgsOpt, List.mem_append, List.mem_map, List.mem_range] at hα
      rcases hα with ⟨i, -, rfl⟩ | ⟨β, hβ, rfl⟩
      · cases hi : αs[i]? with
        | none =>
            simp only [Option.getD_none]
            trivial
        | some a =>
            have ha := hαs a (List.mem_of_getElem? hi)
            simp only [Option.getD_some]
            rcases a with _ | a
            · trivial
            · exact LftLive.addLives_iff.mpr (Or.inl ha)
      · exact LftLive.addLives_iff.mpr (Or.inr hβ)
    have hτs' : Values.AllValidLifetimes (Γ.addLives βs) (τs.map (Value.shiftLft 0)) := by
      rw [Values.allValidLifetimes_iff] at hτs ⊢
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ((hτs v hv).mono fun α hα => LftLive.addLives_iff.mpr (Or.inl hα)).shiftLft 0
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C υs τ).allLifetimes) →
        ((v.openLft 0 (βs.map some)).substDecl (T_d.extendLfts βs)
          ((T_d.extendArgsOpt αs βs).map LftVar.ofOpt)
          (τs.map (Value.shiftLft 0))).AllValidLifetimes (Γ.addLives βs) →
        ((v.substDecl T_d ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
          (τs.map (Value.shiftLft 0))).openBody (βs.map some)).AllValidLifetimes
            (Γ.addLives βs) := by
      intro v hv h
      rw [Value.openBody, Value.substDecl_openLft_extend hT v 0 (αs.map LftVar.ofOpt) τs
        fun β hβ hx => hnot _ (hv _ hx) β hβ rfl, LftVar.map_map_ofOpt_shift,
        TypeDecl.extendArgs_map_ofOpt]
      exact h
    rw [Value.substDecl, Value.AllValidLifetimes_fnPtr]
    refine ⟨βs, hfr.mono fun x hx => ?_, ?_, ?_, ?_⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (by rw [Value.substDecl]; exact hx)))
    · rw [LftVarConstraint.openBody, TypeDecl.substConstraints_openLft_extend hT 0
        (αs.map LftVar.ofOpt) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        LftVar.map_map_ofOpt_shift, TypeDecl.extendArgs_map_ofOpt]
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨a, b, rfl, -, -⟩ := hC c₀ hc₀
      refine ⟨a.bind ((T_d.extendLfts βs).lftArg (T_d.extendArgsOpt αs βs)),
        b.bind ((T_d.extendLfts βs).lftArg (T_d.extendArgsOpt αs βs)), ?_,
        TypeDecl.liveOpt_bind_lftArg hαs' a, TypeDecl.liveOpt_bind_lftArg hαs' b⟩
      simp only [TypeDecl.substLftVar_bind]
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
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
    {αs : List (Option Lifetime)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (hτs : Values.AllValidLifetimes Γ τs)
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Value.AllValidLifetimes Γ τ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  exact Value.substDecl_allValid f (Value.allValid_own (TypeDecl.ctor_fields_LC hD hd n hf))
    hαs hτs

private theorem endable_equiv_list {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : LftCtx}
    {fs : List Value} {R : Nat → Value → Prop}
    (h : ∀ i (hi : i < fs.length), ∃ g, EquivType D Δ Γ fs[i] g ∧
      g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ ∧ R i g) :
    ∃ gs, ∃ hlen : fs.length = gs.length,
      (∀ i (hi : i < fs.length), EquivType D Δ Γ fs[i] gs[i]) ∧
      (∀ i (hi : i < gs.length), gs[i].Endable D Δ Γ) ∧ Values.AllValidLifetimes Γ₀ gs ∧
      (∀ i (hi : i < gs.length), R i gs[i]) := by
  induction fs generalizing R with
  | nil => exact ⟨[], rfl, by simp, by simp, by simp [Values.AllValidLifetimes], by simp⟩
  | cons f fs ih =>
      obtain ⟨g, heq, he, hl, hr⟩ := h 0 (by simp)
      obtain ⟨gs, hlen, heqs, hes, hls, hrs⟩ :=
        ih (R := fun i => R (i + 1)) (fun i hi => h (i + 1) (by simpa using hi))
      refine ⟨g :: gs, by simp [hlen], ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact heq
        | succ i => exact heqs i (by simpa using hi)
      · intro i hi
        cases i with
        | zero => exact he
        | succ i => exact hes i (by simpa using hi)
      · intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ
        · exact hl
        · exact hls τ hτ
      · intro i hi
        cases i with
        | zero => exact hr
        | succ i => exact hrs i (by simpa using hi)

private theorem endable_equiv_selected_list {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : LftCtx}
    {fs : List Value} {bs : List Bool} {R : Nat → Value → Prop}
    (hl : Values.AllValidLifetimes Γ₀ fs)
    (hR : ∀ i (hi : i < fs.length), R i fs[i])
    (h : ∀ i (hi : i < fs.length), bs[i]? = some true →
      ∃ g, EquivType D Δ Γ fs[i] g ∧ g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ ∧ R i g) :
    ∃ gs, ∃ hlen : fs.length = gs.length,
      (∀ i (hi : i < fs.length), EquivType D Δ Γ fs[i] gs[i]) ∧
      (∀ j (hj : j < gs.length), bs[j]? = some true → gs[j].Endable D Δ Γ) ∧
      Values.AllValidLifetimes Γ₀ gs ∧ (∀ i (hi : i < gs.length), R i gs[i]) := by
  induction fs generalizing bs R with
  | nil => exact ⟨[], rfl, by simp, by simp, by simp [Values.AllValidLifetimes], by simp⟩
  | cons f fs ih =>
      cases bs with
      | nil =>
          exact ⟨f :: fs, rfl, fun _ _ => ⟨.refl rfl, .refl rfl⟩, by simp, hl, hR⟩
      | cons b bs =>
          have hl₀ : f.AllValidLifetimes Γ₀ := hl f (List.mem_cons_self ..)
          have hl₁ : Values.AllValidLifetimes Γ₀ fs := fun τ hτ => hl τ (List.mem_cons_of_mem _ hτ)
          have hh : ∃ g, EquivType D Δ Γ f g ∧
              (b = true → g.Endable D Δ Γ) ∧ g.AllValidLifetimes Γ₀ ∧ R 0 g := by
            by_cases hb : b = true
            · obtain ⟨g, heq, he, hl', hr⟩ := h 0 (by simp) (by simpa using hb)
              exact ⟨g, heq, fun _ => he, hl', hr⟩
            · exact ⟨f, ⟨.refl rfl, .refl rfl⟩, fun hb' => (hb hb').elim, hl₀, hR 0 (by simp)⟩
          obtain ⟨g, heq, he, hl', hr⟩ := hh
          obtain ⟨gs, hlen, heqs, hes, hls, hrs⟩ := ih (R := fun i => R (i + 1)) hl₁
            (fun i hi => hR (i + 1) (by simpa using hi))
            (fun i hi hb => h (i + 1) (by simpa using hi) (by simpa using hb))
          refine ⟨g :: gs, by simp [hlen], ?_, ?_, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => exact heq
            | succ i => exact heqs i (by simpa using hi)
          · intro j hj hb
            cases j with
            | zero => exact he (by simpa using hb)
            | succ j => exact hes j (by simpa using hj) (by simpa using hb)
          · intro τ hτ
            rcases List.mem_cons.mp hτ with rfl | hτ
            · exact hl'
            · exact hls τ hτ
          · intro i hi
            cases i with
            | zero => exact hr
            | succ i => exact hrs i (by simpa using hi)

/-- A valid, nonempty lifetime of a declared type is instantiated with a
    lifetime that is not dead, when the declared lifetimes are mapped to
    lifetimes that are not dead. -/
private theorem not_dead_bind_lftArg {Γ Γ_v : LftCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)}
    (htarget : ∀ a ∈ Γ_v.live, ¬ LftDead Γ (T_d.lftArg αs a)) {β : Option Lifetime}
    (hne : LftVar.ofOpt β ≠ none) (hl : LftLiveOptV Γ_v (LftVar.ofOpt β)) :
    ¬ LftDead Γ (β.bind (T_d.lftArg αs)) := by
  rcases β with _ | b
  · exact (hne rfl).elim
  · exact htarget b (LftLiveOptV_free.mp hl)

/-- Inversion of `callable` at the head constructor. -/
private theorem callable_inv {D : DeclCtx} {Δ : TyVarCtx} {τ : Value} (h : τ.Callable D Δ) :
    match τ with
    | .tuple τs => ∀ τ' ∈ τs, τ'.Callable D Δ
    | .mutBorrow _ τ_p τ_c => τ_p.Callable D Δ ∧ τ_c.Callable D Δ
    | .box τ' => τ'.Callable D Δ
    | .adt _ _ τs => ∀ τ' ∈ τs, τ'.Callable D Δ
    | .cons _ _ _ υs => ∀ υ ∈ υs, υ.Callable D Δ
    | _ => True := by
  cases h with
  | lit he => subst he; trivial
  | var he _ => subst he; trivial
  | tuple he hτ =>
      subst he
      intro τ' hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact hτ i hi
  | mutBorrow he hp hc => subst he; exact ⟨hp, hc⟩
  | shrBorrow he _ => subst he; trivial
  | box he h => subst he; exact h
  | adt he _ _ hτ =>
      subst he
      intro τ' hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact hτ i hi
  | cons he hυ =>
      subst he
      intro υ hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact hυ i hi
  | fnPtr he _ _ _ => subst he; trivial

/-- Inversion of `callable` at an ADT. -/
private theorem callable_adt_inv {D : DeclCtx} {Δ : TyVarCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value} (hd : D.HasTypeDecl T T_d)
    (h : (Value.adt T αs τs).Callable D Δ) :
    T_d.hasCallable = true ∧ ∀ τ ∈ τs, τ.Callable D Δ := by
  refine ⟨?_, callable_inv h⟩
  cases h with
  | adt he hd' hcl _ =>
      injection he with hT _ _
      subst hT
      rw [hd.unique hd']
      exact hcl
  | lit he => cases he
  | var he _ => cases he
  | tuple he _ => cases he
  | mutBorrow he _ _ => cases he
  | shrBorrow he _ => cases he
  | box he _ => cases he
  | cons he _ => cases he
  | fnPtr he _ _ _ => cases he

/-- The instantiated fields of a `callable`, well-formed ADT are `callable`. -/
private theorem callable_fieldTypes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)}
    {τs : List Value} (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Callable D Δ)
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ) (n : Nat) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, τ.Callable D Δ := by
  obtain ⟨hcall, hargs⟩ := callable_adt_inv hd hc
  obtain ⟨⟨T_d', hd', -, hlenτ, -⟩, hwargs, -⟩ := Value.WellFormed.adt_iff.mp hw
  obtain rfl := hd.unique hd'
  intro τ hτ
  obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
  have hmem : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hτ₀ ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hτ₀; simp at hτ₀
    | some Ctor => simpa using List.mem_of_getElem? hn
  exact Value.Callable.substDecl (hD.wfCallable hd hcall _ hmem τ₀ hτ₀) αs
    (fun v hv => (hwargs v hv).closed _)
    (TypeDecl.tyVarCtxAllCallable_args (hD.consistent hd).2.2.2.2.1 (le_of_eq hlenτ)
      (fun j hj => hargs _ (List.getElem_mem hj)))

private theorem Forgettable.substDecl_endable_equiv
    {D : DeclCtx} {Δ Δ_d : TyVarCtx} {Γ Γ₀ : LftCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hD : D.WellFormed)
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ₀ α)
    (hτs : Values.AllValidLifetimes Γ₀ τs)
    (hvars : ∀ a, TyVarForget Δ_d a →
      ((T_d.tyArg τs a).getD (.var a)).Endable D Δ Γ)
    (hlenτ : T_d.typeVars.length ≤ τs.length)
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ)
    (hnames : ∀ a ∈ Δ_d.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names)
    (hcallτ : ∀ a, TyVarCallable Δ_d a → ((T_d.tyArg τs a).getD (.var a)).Callable D Δ)
    {Γ_d : LftCtx} {Α : LftSet} {inside : Bool} {f : Value}
    (hf : Forgettable D Δ_d Γ_d Α inside f) (hwf : f.WellFormed D Δ_d) :
    (∀ a ∈ Γ_d.live, ¬ LftDead Γ (T_d.lftArg αs a)) →
    f.AllValidLifetimes Γ_d → f.noEmptyLifetime →
    ∃ f', EquivType D Δ Γ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) f' ∧
      f'.Endable D Δ Γ ∧ f'.AllValidLifetimes Γ₀ := by
  have hinst : ∀ {g : Value}, g.WellFormed D Δ_d →
      (g.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormed D Δ := fun hg =>
    (Value.WellFormed.substTy_of hD hlenτ hwτ hnames hcallτ _ hg).of_eraseFree hD
      (Value.eraseFree_substDecl (fun v hv => (hwτ v hv).closed) _ _
        (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))
  have hcinst : ∀ {g : Value}, g.Callable D Δ_d →
      (g.substDecl T_d (αs.map LftVar.ofOpt) τs).Callable D Δ := fun hg =>
    Value.Callable.substDecl hg αs (fun v hv => (hwτ v hv).closed _) hcallτ
  /- The motive also returns `callable` of the witness when the declared type is
     `callable`: an ADT argument at a `Callable`-marked parameter must stay `callable`. -/
  let P : Value → Prop := fun f =>
    f.WellFormed D Δ_d →
    ∀ Γ_v : LftCtx, (∀ a ∈ Γ_v.live, ¬ LftDead Γ (T_d.lftArg αs a)) →
      f.AllValidLifetimes Γ_v → f.noEmptyLifetime →
      ∃ f', EquivType D Δ Γ (f.substDecl T_d (αs.map LftVar.ofOpt) τs) f' ∧
        f'.Endable D Δ Γ ∧ f'.AllValidLifetimes Γ₀ ∧
        (f.Callable D Δ_d → f'.Callable D Δ)
  let Q : Value → Prop := fun f =>
    match f with
    | .mutLoan _ τ => P τ
    | .mutBorrow _ _ τ_c => P τ_c
    | _ => True
  suffices h : P f ∧ Q f from fun htarget hl hn => by
    obtain ⟨f', heq, hend, hl', -⟩ := h.1 hwf Γ_d htarget hl hn
    exact ⟨f', heq, hend, hl'⟩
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
      intro _ Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩, .fnPtr (by rw [Value.substDecl]),
        Value.substDecl_allValid _ hl hαs hτs, hcinst⟩
  case forgetSymbolic =>
      intros; rename_i he
      subst_vars
      refine ⟨?_, trivial⟩
      intro _ Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩, .symbolic (by rw [Value.substDecl]),
        Value.substDecl_allValid _ hl hαs hτs, hcinst⟩
  case forgetIfThenElse =>
      intro Γ_d Α inside f τ₀ τ₁ s he h₀ h₁ ih₀ ih₁
      subst f
      refine ⟨?_, trivial⟩
      intro hwf Γ_v htarget hl hn
      rw [Value.AllValidLifetimes_ifThenElse] at hl
      rw [Value.WellFormed.ifThenElse_iff] at hwf
      simp only [Value.noEmptyLifetime] at hn
      obtain ⟨f₀, he₀, hend₀, hl₀, -⟩ := ih₀.1 hwf.2.1 Γ_v htarget hl.1 hn.1
      obtain ⟨f₁, he₁, hend₁, hl₁, -⟩ := ih₁.1 hwf.2.2 Γ_v htarget hl.2 hn.2
      refine ⟨.ifThenElse s f₀ f₁, ?_, .ifThenElse rfl hend₀ hend₁,
        Value.AllValidLifetimes_ifThenElse.mpr ⟨hl₀, hl₁⟩, fun hc => False.elim hc.head⟩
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
      intro hwf Γ_v htarget hl hn
      have hbase := Value.substDecl_allValid (T_d := T_d) _ hl hαs hτs
      simp only [Value.substDecl, TypeDecl.substLftVar_bind] at hbase
      rw [Value.AllValidLifetimes_resLoan] at hl hbase
      rw [Value.WellFormed.resLoan_iff] at hwf
      simp only [Value.noEmptyLifetime] at hn
      obtain ⟨τ'_c, hc, hec, hlc, -⟩ := ihc.2 hwf.2.2.2.1 Γ_v htarget hl.2.2.2.1 hn.2.2.2.1
      obtain ⟨τ'_f, hf, hef, hlf, -⟩ := ihf.2 hwf.2.2.2.2.1 Γ_v htarget hl.2.2.2.2 hn.2.2.2.2
      simp only [LftVar.monadLift_eq_ofOpt] at hl hn
      have hnot := not_dead_bind_lftArg htarget hn.1 hl.1
      refine ⟨.resLoan ((α.bind (T_d.lftArg αs) : Option Lifetime) : Option LftVar)
        (τ_p.substDecl T_d (αs.map LftVar.ofOpt) τs)
        τ'_c ((β.bind (T_d.lftArg αs) : Option Lifetime) : Option LftVar) τ'_f, ?_,
        .resLoan rfl hec hef fun hd => (hnot hd).elim, ?_, fun hc => False.elim hc.head⟩
      · exact ⟨.resLoan (by simp only [Value.substDecl, TypeDecl.substLftVar_bind]) rfl
            (.refl rfl) (.refl rfl) (.refl rfl) (hinst hwf.2.2.1) hc.1.of_empty_alpha hf.1,
          .resLoan rfl (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
            (.refl rfl) (.refl rfl) (.refl rfl) (hinst hwf.2.2.1) hc.2.of_empty_alpha hf.2⟩
      · rw [Value.AllValidLifetimes_resLoan]
        exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hlc, hlf⟩
  case forgetResBorrow =>
      intro Γ_d Α inside f α β τ_p τ_f ht hcurrent ih
      subst f
      refine ⟨?_, trivial⟩
      intro hwf Γ_v htarget hl hn
      have hbase := Value.substDecl_allValid (T_d := T_d) _ hl hαs hτs
      simp only [Value.substDecl, TypeDecl.substLftVar_bind] at hbase
      rw [Value.AllValidLifetimes_resBorrow] at hl hbase
      rw [Value.WellFormed.resBorrow_iff] at hwf
      simp only [Value.noEmptyLifetime] at hn
      obtain ⟨τ'_p, hp, hep, hlp, -⟩ := ih.2 hwf.2.1 Γ_v htarget hl.2.2.1 hn.2.2.1
      simp only [LftVar.monadLift_eq_ofOpt] at hl hn
      have hnot := not_dead_bind_lftArg htarget hn.2.1 hl.2.1
      refine ⟨.resBorrow ((α.bind (T_d.lftArg αs) : Option Lifetime) : Option LftVar) τ'_p
        ((β.bind (T_d.lftArg αs) : Option Lifetime) : Option LftVar)
        (τ_f.substDecl T_d (αs.map LftVar.ofOpt) τs), ?_,
        .resBorrow rfl hep fun hd => (hnot hd).elim, ?_, fun hc => False.elim hc.head⟩
      · exact ⟨.resBorrow (by simp only [Value.substDecl, TypeDecl.substLftVar_bind]) rfl
            (.refl rfl) (.refl rfl) hp.1.of_empty_alpha (.refl rfl) (hinst hwf.2.2.1),
          .resBorrow rfl (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
            (.refl rfl) (.refl rfl) hp.2.of_empty_alpha (.refl rfl) (hinst hwf.2.2.1)⟩
      · rw [Value.AllValidLifetimes_resBorrow]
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
      intro _ Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        by simpa only [Value.substDecl] using hvars _ hv,
        Value.substDecl_allValid _ hl hαs hτs, hcinst⟩
  case forgetBox =>
      intro Γ_d Α inside f τ ht hforget ih
      subst f
      refine ⟨?_, trivial⟩
      intro hwf Γ_v htarget hl hn
      rw [Value.AllValidLifetimes_box] at hl
      rw [Value.WellFormed.box_iff] at hwf
      simp only [Value.noEmptyLifetime] at hn
      obtain ⟨τ', heq, hend, hl', hcl⟩ := ih.1 hwf Γ_v htarget hl hn
      refine ⟨.box τ', ?_, .box rfl hend, Value.AllValidLifetimes_box.mpr hl',
        fun hc => .box rfl (hcl (callable_inv hc))⟩
      exact ⟨.box (by simp only [Value.substDecl]) rfl heq.1,
        .box rfl (by simp only [Value.substDecl]) heq.2⟩
  case forgetTuple =>
      intro Γ_d Α inside f fs ht hforget ih
      subst f
      refine ⟨?_, trivial⟩
      intro hwf Γ_v htarget hl hn
      rw [Value.AllValidLifetimes_tuple] at hl
      rw [Value.WellFormed.tuple_iff] at hwf
      simp only [Value.noEmptyLifetime] at hn
      have hw : ∀ i (hi : i < (fs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          ∃ g, EquivType D Δ Γ (fs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[i] g ∧
            g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ ∧
            (∀ hi' : i < fs.length, fs[i].Callable D Δ_d → g.Callable D Δ) := by
        intro i hi
        have hi' : i < fs.length := by simpa using hi
        obtain ⟨g, heq, hend, hl', hcl⟩ := (ih i hi').1 (hwf _ (List.getElem_mem hi')) Γ_v htarget
          (hl _ (List.getElem_mem hi')) (hn _ (List.getElem_mem hi'))
        exact ⟨g, by simpa only [List.getElem_map] using heq, hend, hl', fun _ => hcl⟩
      obtain ⟨gs, hlen, heq, he, hl', hcl⟩ := endable_equiv_list hw
      refine ⟨.tuple gs, ?_, .tuple rfl he, Value.AllValidLifetimes_tuple.mpr hl', fun hc =>
        .tuple rfl fun i hi => hcl i hi (by simp only [List.length_map] at hlen; omega)
          (callable_inv hc _ (List.getElem_mem _))⟩
      constructor
      · exact .tuple (by simp only [Value.substDecl]) rfl hlen (fun i hi => (heq i hi).1)
      · exact .tuple rfl (by simp only [Value.substDecl]) hlen.symm
          (fun i hi => (heq i (by omega)).2)
  case forgetLit =>
      intro Γ_d Α inside f l ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro _ Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩, .lit (by rw [Value.substDecl]),
        Value.substDecl_allValid _ hl hαs hτs, hcinst⟩
  case forgetMutBorrow =>
      intro Γ_d Α inside f β p c ht hsub hforget ihsub ih
      subst f
      refine ⟨?_, ih.1⟩
      intro hwf Γ_v htarget hl hn
      have hbase := Value.substDecl_allValid (T_d := T_d) _ hl hαs hτs
      simp only [Value.substDecl, TypeDecl.substLftVar_bind] at hbase
      rw [Value.AllValidLifetimes_mutBorrow] at hl hbase
      rw [Value.WellFormed.mutBorrow_iff] at hwf
      simp only [Value.noEmptyLifetime] at hn
      obtain ⟨c', heq, hend, hl', hcl⟩ := ih.1 hwf.2.2.1 Γ_v htarget hl.2.2 hn.2.2
      simp only [LftVar.monadLift_eq_ofOpt] at hl hn
      have hnot := not_dead_bind_lftArg htarget hn.1 hl.1
      refine ⟨.mutBorrow ((β.bind (T_d.lftArg αs) : Option Lifetime) : Option LftVar)
        (p.substDecl T_d (αs.map LftVar.ofOpt) τs) c',
        ?_, .mutBorrow rfl (fun hd => (hnot hd).elim) hend, ?_,
        fun hc => .mutBorrow rfl (hcinst (callable_inv hc).1) (hcl (callable_inv hc).2)⟩
      · exact ⟨.mutBorrow (by simp only [Value.substDecl, TypeDecl.substLftVar_bind]) rfl
            (.refl rfl) (.refl rfl) (hinst hwf.2.1) heq.1.of_empty_alpha,
          .mutBorrow rfl (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
            (.refl rfl) (.refl rfl) (hinst hwf.2.1) heq.2.of_empty_alpha⟩
      · rw [Value.AllValidLifetimes_mutBorrow]
        exact ⟨hbase.1, hbase.2.1, hl'⟩
  case forgetShrBorrow =>
      intro Γ_d Α inside f β τ ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro _ Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩,
        .shrBorrow (by rw [Value.substDecl, TypeDecl.substLftVar_bind]),
        Value.substDecl_allValid _ hl hαs hτs, hcinst⟩
  case forgetMutLoan =>
      intro Γ_d Α inside f β τ ht hforget hallow ih
      subst f
      refine ⟨?_, ih.1⟩
      intro hwf Γ_v htarget hl hn
      have hbase := Value.substDecl_allValid (T_d := T_d) _ hl hαs hτs
      simp only [Value.substDecl, TypeDecl.substLftVar_bind] at hbase
      rw [Value.AllValidLifetimes_mutLoan] at hl hbase
      rw [Value.WellFormed.mutLoan_iff] at hwf
      simp only [Value.noEmptyLifetime] at hn
      obtain ⟨τ', heq, hend, hl', -⟩ := ih.1 hwf.1 Γ_v htarget hl.2 hn.2
      refine ⟨.mutLoan ((β.bind (T_d.lftArg αs) : Option Lifetime) : Option LftVar) τ', ?_,
        .mutLoan rfl hend, ?_, fun hc => False.elim hc.head⟩
      · exact ⟨.mutLoan (by simp only [Value.substDecl, TypeDecl.substLftVar_bind]) rfl
            (.refl rfl) heq.1,
          .mutLoan rfl (by simp only [Value.substDecl, TypeDecl.substLftVar_bind])
            (.refl rfl) heq.2⟩
      · rw [Value.AllValidLifetimes_mutLoan]
        exact ⟨hbase.1, hl'⟩
  case forgetShrLoan =>
      intro Γ_d Α inside f β τ ht hforget hallow ih
      subst f
      refine ⟨?_, trivial⟩
      intro hwf Γ_v htarget hl hn
      have hbase := Value.substDecl_allValid (T_d := T_d) _ hl hαs hτs
      simp only [Value.substDecl, TypeDecl.substLftVar_bind] at hbase
      rw [Value.AllValidLifetimes_shrLoan] at hl hbase
      rw [Value.WellFormed.shrLoan_iff] at hwf
      simp only [Value.noEmptyLifetime] at hn
      obtain ⟨τ', heq, hend, hl', -⟩ := ih.1 hwf.1 Γ_v htarget hl.2 hn.2
      refine ⟨.shrLoan ((β.bind (T_d.lftArg αs) : Option Lifetime) : Option LftVar) τ', ?_,
        .shrLoan rfl hend, ?_, fun hc => False.elim hc.head⟩
      · exact ⟨.shrLoan (by simp only [Value.substDecl, TypeDecl.substLftVar_bind]) rfl
            (.refl rfl) (heq.1.mono_alpha (Finset.empty_subset _)),
          .shrLoan rfl (by simp only [Value.substDecl, TypeDecl.substLftVar_bind]) (.refl rfl)
            (heq.2.mono_alpha (Finset.empty_subset _))⟩
      · rw [Value.AllValidLifetimes_shrLoan]
        exact ⟨hbase.1, hl'⟩
  case forgetAdt =>
      intro Γ_d Α inside f U U_d βs us ht hd hlenβ hlenus hlft hforget ih
      subst f
      refine ⟨?_, trivial⟩
      intro hwf Γ_v htarget hl hn
      have hbase := Value.substDecl_allValid (T_d := T_d) _ hl hαs hτs
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt] at hbase
      rw [Value.AllValidLifetimes_adt] at hl hbase
      obtain ⟨⟨U_dw, hdw, -, -, hcallus⟩, hwus, -⟩ := Value.WellFormed.adt_iff.mp hwf
      obtain rfl := hd.unique hdw
      simp only [Value.noEmptyLifetime] at hn
      have hnot : ¬ AdtLftPending Γ (βs.map (fun b => b.bind (T_d.lftArg αs))) := by
        rintro ⟨i, hi, hdead⟩
        have hi' : i < βs.length := by simpa using hi
        rw [List.getElem_map] at hdead
        have hmem : LftVar.ofOpt βs[i] ∈ βs.map LftVar.ofOpt :=
          List.mem_map.mpr ⟨_, List.getElem_mem hi', rfl⟩
        exact not_dead_bind_lftArg htarget (hn.1 _ hmem) (hl.1 _ hmem) hdead
      have hw : ∀ i (hi : i < (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          U_d.forget[i]? = some true →
          ∃ g, EquivType D Δ Γ (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[i] g ∧
            g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ ∧
            (∀ hi' : i < us.length, us[i].Callable D Δ_d → g.Callable D Δ) := by
        intro i hi hb
        have hi' : i < us.length := by simpa using hi
        obtain ⟨g, heq, hend, hl', hcl⟩ := (ih i hi' hb).1 (hwus _ (List.getElem_mem hi')) Γ_v
          htarget (hl.2 _ (List.getElem_mem hi')) (hn.2 _ (List.getElem_mem hi'))
        exact ⟨g, by simpa only [List.getElem_map] using heq, hend, hl', fun _ => hcl⟩
      have hR : ∀ i (hi : i < (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          ∀ hi' : i < us.length, us[i].Callable D Δ_d →
            (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[i].Callable D Δ :=
        fun i _ _ hc => by simpa only [List.getElem_map] using hcinst hc
      obtain ⟨gs, hlen, heq, he, hl', hcl⟩ := endable_equiv_selected_list hbase.2 hR hw
      have hwus' : ∀ j (hj : j < (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[j].WellFormed D Δ :=
        fun j hj => by simpa only [List.getElem_map] using hinst (hwus _ (List.getElem_mem _))
      have hvariance : ∀ {u v : Value}, EquivType D Δ Γ u v →
          ∀ p, SubtypeV D Δ Γ p u v := by
        intro u v heq p
        cases p with
        | covariant => exact .covariant heq.1
        | contravariant => exact .contravariant heq.2
        | invariant => exact .invariant heq.1 heq.2
      refine ⟨.adt U ((βs.map (fun b => b.bind (T_d.lftArg αs))).map LftVar.ofOpt) gs, ?_,
        .adt rfl hd hnot he, ?_, fun hc => ?_⟩
      · have hcall : ∀ j (hj : j < (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
            U_d.callable[j]? = some true →
            (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[j].Callable D Δ ∧
              (gs[j]'(hlen ▸ hj)).Callable D Δ := by
          intro j hj hcj
          have hj' : j < us.length := by simpa using hj
          have hc := hcallus j hj' hcj
          exact ⟨hR j hj hj' hc, hcl j (hlen ▸ hj) hj' hc⟩
        constructor
        · exact .adt (by simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]) rfl hd rfl
            (fun _ _ => LftComp.refl_self) hlen (fun i hi => hvariance (heq i hi) _)
            (fun j hj => (heq j (by omega)).1.wf_fwd hD (hwus' j (by omega))) hcall
        · exact .adt rfl (by simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]) hd rfl
            (fun _ _ => LftComp.refl_self) hlen.symm
            (fun i hi => hvariance ⟨(heq i (by omega)).2, (heq i (by omega)).1⟩ _)
            hwus' (Value.Callable.adtArgs_symm hlen hcall)
      · rw [Value.AllValidLifetimes_adt]
        exact ⟨hbase.1, hl'⟩
      · obtain ⟨hcU, hcus⟩ := callable_adt_inv hd hc
        exact .adt rfl hd hcU fun j hj =>
          hcl j hj (by simp only [List.length_map] at hlen; omega) (hcus _ (List.getElem_mem _))
  case forgetCons =>
      intro Γ_d Α inside f U U_d n us fs ht hd hlenus hnctor hlenfs hforget ih
      subst f
      refine ⟨?_, trivial⟩
      intro hwf Γ_v htarget hl hn
      rw [Value.AllValidLifetimes_cons] at hl
      obtain ⟨hwus, -, hwfs⟩ := Value.WellFormed.cons_iff.mp hwf
      simp only [Value.noEmptyLifetime] at hn
      have hw : ∀ i (hi : i < (fs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          ∃ g, EquivType D Δ Γ (fs.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[i] g ∧
            g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ ∧
            (∀ hi' : i < fs.length, fs[i].Callable D Δ_d → g.Callable D Δ) := by
        intro i hi
        have hi' : i < fs.length := by simpa using hi
        obtain ⟨g, heq, hend, hl', hcl⟩ := (ih i hi').1 (hwfs _ (List.getElem_mem hi')) Γ_v
          htarget (hl _ (List.getElem_mem hi')) (hn.2 _ (List.getElem_mem hi'))
        exact ⟨g, by simpa only [List.getElem_map] using heq, hend, hl', fun _ => hcl⟩
      obtain ⟨gs, hlen, heq, he, hl', hcl⟩ := endable_equiv_list hw
      have hwus' : ∀ j (hj : j < (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[j].WellFormed D Δ :=
        fun j hj => by simpa only [List.getElem_map] using hinst (hwus _ (List.getElem_mem _))
      refine ⟨.cons U n (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) gs, ?_,
        .cons rfl he, Value.AllValidLifetimes_cons.mpr hl', fun hc => .cons rfl fun k hk =>
          hcl k hk (by simp only [List.length_map] at hlen; omega)
            (callable_inv hc _ (List.getElem_mem _))⟩
      constructor
      · exact .cons (by simp only [Value.substDecl]) rfl rfl
          (fun _ _ => .refl rfl) hwus' hlen (fun i hi => (heq i hi).1)
      · exact .cons rfl (by simp only [Value.substDecl]) rfl
          (fun _ _ => .refl rfl) hwus' hlen.symm (fun i hi => (heq i (by omega)).2)
  case forgetStruct =>
      intro Γ_d Α inside f U U_d βs us fs ht hd hlenβ hlenus hone hfields hforget ih
      subst f fs
      refine ⟨?_, trivial⟩
      intro hwf Γ_v htarget hl hn
      rw [Value.AllValidLifetimes_adt] at hl
      have hwfields := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwf
      obtain ⟨⟨U_dw, hdw, -, -, hcallus⟩, hwus, -⟩ := Value.WellFormed.adt_iff.mp hwf
      obtain rfl := hd.unique hdw
      simp only [Value.noEmptyLifetime] at hn
      have hβl : ∀ β ∈ βs, LftLiveOpt Γ_v β := fun β hβ =>
        LftLiveOptV_ofOpt.mp (hl.1 _ (List.mem_map.mpr ⟨β, hβ, rfl⟩))
      have hβn : ∀ β ∈ βs, β ≠ none := fun β hβ hβn =>
        hn.1 _ (List.mem_map.mpr ⟨β, hβ, rfl⟩) (by rw [hβn]; rfl)
      have hw : ∀ i
          (hi : i < ((U_d.fieldTypes 0 βs us).map
            (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          ∃ g, EquivType D Δ Γ
              ((U_d.fieldTypes 0 βs us).map
                (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[i] g ∧
            g.Endable D Δ Γ ∧ g.AllValidLifetimes Γ₀ ∧
            (∀ hi' : i < (U_d.fieldTypes 0 βs us).length,
              (U_d.fieldTypes 0 βs us)[i].Callable D Δ_d → g.Callable D Δ) := by
        intro i hi
        have hi' : i < (U_d.fieldTypes 0 βs us).length := by simpa using hi
        obtain ⟨g, heq, hend, hl', hcl⟩ := (ih i hi').1 (hwfields i hi') Γ_v htarget
            (TypeDecl.fieldTypes_allLive hD hd hβl hl.2 0 (List.getElem_mem hi'))
            (TypeDecl.fieldTypes_noEmptyLifetime hD hd hlenβ hβn hn.2
              (List.getElem_mem hi'))
        exact ⟨g, by simpa only [List.getElem_map] using heq, hend, hl', fun _ => hcl⟩
      obtain ⟨gs, hlen, heq, he, hl', hcl⟩ := endable_equiv_list hw
      have hwus' : ∀ j (hj : j < (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[j].WellFormed D Δ :=
        fun j hj => by simpa only [List.getElem_map] using hinst (hwus _ (List.getElem_mem _))
      have hcsS : ∀ j (hj : j < (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          U_d.callable[j]? = some true →
          (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs))[j].Callable D Δ :=
        fun j hj hcj => by
          simpa only [List.getElem_map] using hcinst (hcallus j (by simpa using hj) hcj)
      have hfields' := (TypeDecl.fieldTypes_substDecl (T_d := T_d)
        (αs := αs) (τs := τs) (n := 0) (βs := βs) hD hd (Nat.le_of_eq hlenus)).symm
      refine ⟨.cons U 0 (us.map (Value.substDecl T_d (αs.map LftVar.ofOpt) τs)) gs, ?_,
        .cons rfl he, Value.AllValidLifetimes_cons.mpr hl', fun hc => .cons rfl fun k hk =>
          hcl k hk (by simp only [List.length_map] at hlen; omega)
            (callable_fieldTypes hD hd hc hwf 0 _ (List.getElem_mem _))⟩
      constructor
      · exact .adtStruct (by simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]) rfl hd
          (by simpa using hlenβ.symm) hone rfl (fun _ _ => .refl rfl)
          hcsS hwus' hwus' hfields' hlen (fun i hi => (heq i hi).1)
      · exact .consAdt rfl (by simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]) hd
          (by simpa using hlenβ.symm) rfl (fun _ _ => .refl rfl)
          hcsS hwus'
          (by omega) hfields' hlen.symm (fun i hi => (heq i (by omega)).2)
  case forgetBot =>
      intro Γ_d Α inside f τ ht
      subst_vars
      refine ⟨?_, trivial⟩
      intro _ Γ_v htarget hl hn
      exact ⟨_, ⟨.refl rfl, .refl rfl⟩, .bot (by rw [Value.substDecl]),
        Value.substDecl_allValid _ hl hαs hτs, hcinst⟩

/-- A field of a non-pending endable ADT has an equivalent endable,
source-live witness. Struct unfolding may be needed; literal field
endability is not required. The arguments must be `well_formed`, and `callable` at
the `Callable`-marked parameters: the witnesses compare the instantiated annotations
by subtyping rules whose targets must be `well_formed`. -/
theorem TypeDecl.fieldTypes_endable_equivWF {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ₀ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlenα : T_d.lifetimes.length = αs.length)
    (hlenτ : T_d.typeVars.length = τs.length)
    (hnot : ¬ AdtLftPending Γ αs)
    (hsel : ∀ j (hj : j < τs.length), T_d.forget[j]? = some true → Value.Endable D Δ Γ τs[j])
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ₀ α)
    (hτs : Values.AllValidLifetimes Γ₀ τs)
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ)
    (hcallτ : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true → τs[j].Callable D Δ)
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
    (fun a ha => Value.Endable.tyArg hcon.2.2.2.2.1 hlenτ hsel ha) (le_of_eq hlenτ) hwτ
    (fun a ha => Or.inl (by rw [TypeDecl.tyVarCtx_names] at ha; exact ha))
    (VarCallableHyp.of_positional hcon.2.2.2.2.1 (le_of_eq hlenτ) hcallτ)
    ((hD.1 T T_d hd).2.2.2.2.2.1 _ hctor f hf) (hD.ctor_wellFormed hd n hf)
  · intro a ha hdead
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp
      (TypeDecl.lftArg_mem ha hlenα)
    exact hnot ⟨i, hi, heq ▸ hdead⟩
  · refine Value.allLive_of_lifetimes f (TypeDecl.ctor_fields_LC hD hd n hf) (fun a ha => ?_)
    exact (hcon.1 _ hctor f hf).1 (f.lifetimes_subset_allLifetimes ha)
  · exact hcon.2.1 _ hctor f hf

end BorrowCheck.BC

end
