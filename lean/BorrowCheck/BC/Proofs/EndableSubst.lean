/-
  BorrowCheck.BC.Proofs.EndableSubst — instantiated declared types.

  Forget constraints select the arguments required by non-pending ADT
  endability, and instantiating a declared type keeps its lifetimes valid.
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
  obtain ⟨i, hi, hvar, heq⟩ := ha
  simp only [TyVarConstraint.mk.injEq, and_true] at heq
  subst a
  rw [TypeDecl.tyArg_getElem hnd hi,
    List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact h i (by omega) hvar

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
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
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
    {f : Value} (hf : f ∈ (T_d.ctor n).types) : f.ClosedIn [] := by
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  exact ((hD.typeDecl hd).2.1.types hctor i hi).closed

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
    (n : Nat) {γs : List (Option Lifetime)} (hγs : ∀ γ ∈ γs, LftLiveOpt Γ γ) {τ : Value}
    (hτ : τ ∈ T_d.fieldTypes n αs τs γs) :
    Value.AllValidLifetimes Γ τ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  refine Value.substDecl_allValid f (Value.allValid_own (TypeDecl.ctor_fields_LC hD hd n hf))
    (fun α hα => ?_) hτs
  rcases List.mem_append.mp hα with hα | hα
  · rcases α with _ | a
    · trivial
    · exact hαs _ (TypeDecl.mem_of_mem_mapIdx_getD hα)
  · exact hγs α hα

end BorrowCheck.BC

end
