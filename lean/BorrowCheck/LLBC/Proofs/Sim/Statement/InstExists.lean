module

public import BorrowCheck.LLBC.Proofs.Sim.Statement.Blockers
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.RenameHidden
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Rehide
@[expose] public section

/-! # `InstExists` keeps the LLBC execution state

Eval-Match first instantiates the existential lifetimes of the matched constructor
(`InstExists`, -Reveal or -View). InstExists-View only extends the context with hidden
constraints. InstExists-Reveal renames the hidden lifetimes by a bijection `σ` outside the
layout annotations (`σ_nl`), empties the hidden list of the matched value and strips the
revealed lifetimes from the retained lists. The renaming is a layout map of a lifetime
renaming (as for Reorg-RenameHidden, with a left inverse of `σ` instead of an involution),
and the two last steps are `≈_hidden` steps (`Env.Rehide`). -/

namespace BorrowCheck.LLBCA

local notation "BCL" => BCValue.layoutMap

/-! ### `σ_nl` for a bijection -/

/-- A left inverse undoes the renaming on BC types. -/
private theorem substLifetimes_leftInv {σ φ : Lifetime → Lifetime} (hσ : ∀ x, φ (σ x) = x)
    (τ : BC.Value) : (τ.substLifetimes σ).substLifetimes φ = τ := by
  rw [BC.Value.substLifetimes_comp]
  have h : φ ∘ σ = id := funext hσ
  rw [h, BC.Value.substLifetimes_id]

/-- `σ_nl = L_φ ∘ σ` on BC types, for a left inverse `φ` of `σ`. -/
private theorem bc_substLifetimesNL_eq_layoutMap {σ φ : Lifetime → Lifetime}
    (hσ : ∀ x, φ (σ x) = x) :
    ∀ τ : BC.Value, BCValue.substLifetimesNL σ τ = BCL φ (τ.substLifetimes σ)
  | .lit _ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap]
  | .var _ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap]
  | .tuple τs => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => bc_substLifetimesNL_eq_layoutMap hσ τ
  | .mutBorrow _ τ_p τ_c => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        bc_substLifetimesNL_eq_layoutMap hσ τ_p, bc_substLifetimesNL_eq_layoutMap hσ τ_c]
  | .shrBorrow _ τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        bc_substLifetimesNL_eq_layoutMap hσ τ]
  | .mutLoan _ τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        bc_substLifetimesNL_eq_layoutMap hσ τ]
  | .shrLoan _ τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        bc_substLifetimesNL_eq_layoutMap hσ τ]
  | .resBorrow _ τ_p _ τ_f => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        bc_substLifetimesNL_eq_layoutMap hσ τ_p, bc_substLifetimesNL_eq_layoutMap hσ τ_f]
  | .resLoan _ τ_p τ_c _ τ_f => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        bc_substLifetimesNL_eq_layoutMap hσ τ_p, bc_substLifetimesNL_eq_layoutMap hσ τ_c,
        bc_substLifetimesNL_eq_layoutMap hσ τ_f]
  | .box τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        bc_substLifetimesNL_eq_layoutMap hσ τ]
  | .adt _ _ τs => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => bc_substLifetimesNL_eq_layoutMap hσ τ
  | .cons _ _ τs υs => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        List.map_map]
      congr 1
      · conv => lhs; rw [← List.map_id τs]
        exact List.map_congr_left fun τ _ => (substLifetimes_leftInv hσ τ).symm
      · exact List.map_congr_left fun τ _ => bc_substLifetimesNL_eq_layoutMap hσ τ
  | .bot τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        substLifetimes_leftInv hσ τ]
  | .fnPtr _ _ τs τ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        List.map_map, bc_substLifetimesNL_eq_layoutMap hσ τ]
      congr 1
      exact List.map_congr_left fun τ _ => bc_substLifetimesNL_eq_layoutMap hσ τ
  | .symbolic _ _ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap]
  | .ifThenElse _ τ₀ τ₁ => by
      simp only [BCValue.substLifetimesNL, BC.Value.substLifetimes, BCValue.layoutMap,
        bc_substLifetimesNL_eq_layoutMap hσ τ₀, bc_substLifetimesNL_eq_layoutMap hσ τ₁]

/-- `σ_nl = L_φ ∘ σ` on LLBC^α values. -/
private theorem value_substLifetimesNL_eq_layoutMap {σ φ : Lifetime → Lifetime}
    (hσ : ∀ x, φ (σ x) = x)
    (hfun : BCValue.substLifetimesNL σ = BCL φ ∘ BC.Value.substLifetimes σ) :
    ∀ v : Value, v.substLifetimesNL σ = (v.substLifetimes σ).layoutMap φ
  | .lit _ _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap]
  | .var _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .tuple vs => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, List.map_map]
      congr 1
      exact List.map_congr_left fun v _ => value_substLifetimesNL_eq_layoutMap hσ hfun v
  | .mutLoan .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .deadMutBorrow .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply]
  | .cyclicMutLoan .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .fakeMutLoan _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .shrLoan _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .shrBorrow .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply]
  | .deadShrBorrow .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply]
  | .resBorrow .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .cyclicResBorrow .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .activatedResLoan _ _ _ _ _ v _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .ghost v _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .box v => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .adt _ _ cons _ τs vs _ => by
      have hvs : vs.map (Value.substLifetimesNL σ) =
          (vs.map (Value.substLifetimes σ)).map (Value.layoutMap φ) := by
        rw [List.map_map]
        exact List.map_congr_left fun v _ => value_substLifetimesNL_eq_layoutMap hσ hfun v
      cases cons with
      | true =>
          have hτs : (τs.map (BC.Value.substLifetimes σ)).map (BC.Value.substLifetimes φ) = τs := by
            rw [List.map_map]
            conv => rhs; rw [← List.map_id τs]
            exact List.map_congr_left fun τ _ => substLifetimes_leftInv hσ τ
          simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, if_true, hτs,
            hvs]
      | false =>
          simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap,
            Bool.false_eq_true, if_false, hfun, List.map_map, hvs]
  | .bot none τ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, substLifetimes_leftInv hσ τ]
  | .bot (some v) τ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, substLifetimes_leftInv hσ τ, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | .fnPtr .. => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, List.map_map, Function.comp_def]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.substLifetimesNL, Value.substLifetimes, Value.layoutMap, hfun, Function.comp_apply, value_substLifetimesNL_eq_layoutMap hσ hfun v]

/-- `σ_nl = L_φ ∘ σ` on environments, for a left inverse `φ` of `σ`. -/
theorem Env.substLifetimesNL_eq_layoutMap_of_leftInv {σ φ : Lifetime → Lifetime}
    (hσ : ∀ x, φ (σ x) = x) (Ω : Env) :
    Ω.substLifetimesNL σ = (Ω.substLifetimes σ).layoutMap φ := by
  have hfun : BCValue.substLifetimesNL σ = BCL φ ∘ BC.Value.substLifetimes σ :=
    funext (bc_substLifetimesNL_eq_layoutMap hσ)
  simp only [Env.substLifetimesNL, Env.substLifetimes, Env.layoutMap, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  cases e with
  | binding b v =>
      simp only [Function.comp_apply, value_substLifetimesNL_eq_layoutMap hσ hfun v]
  | frame => rfl


/-! ### `≈_hidden` steps -/

/-- Replacing the value at a path by a `≈_hidden` image of every value read there is a
    `≈_hidden` step. -/
theorem Write.rehide {Y : Finset Lifetime} {v new out : Value} {P : PathElems}
    (hw : Write v P new out)
    (hnew : ∀ old, Read v P old → ∀ typed, Value.Rehide Y typed old new) :
    ∀ typed, Value.Rehide Y typed v out := by
  induction hw with
  | base hP hout =>
      subst hout
      exact hnew _ (.base hP rfl)
  | var hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .var rfl rfl (ih (fun old hr => hnew old (.var rfl hP hr)) false)
  | derefBox hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .box rfl rfl (ih (fun old hr => hnew old (.derefBox rfl hP hr)) false)
  | derefMutBorrow hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .mutBorrow rfl rfl (ih (fun old hr => hnew old (.derefMutBorrow rfl hP hr)) false)
  | cyclicMutBorrow hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .cyclicMutBorrow rfl rfl
        (ih (fun old hr => hnew old (.cyclicMutBorrow rfl hP hr)) true)
  | virtualMutLoan hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .virtualMutLoan rfl rfl
        (ih (fun old hr => hnew old (.virtualMutLoan rfl hP hr)) true)
  | fakeMutLoan hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .fakeMutLoan rfl rfl (ih (fun old hr => hnew old (.fakeMutLoan rfl hP hr)) false)
  | bot hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .botSome rfl rfl (ih (fun old hr => hnew old (.bot rfl hP hr)) false)
  | shrLoan hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .shrLoan rfl rfl (ih (fun old hr => hnew old (.shrLoan rfl hP hr)) false)
  | activatedResBorrow hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .activatedResBorrow rfl rfl
        (ih (fun old hr => hnew old (.activatedResBorrow rfl hP hr)) true)
  | resLoan hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .resLoan rfl rfl (ih (fun old hr => hnew old (.resLoan rfl hP hr)) true)
  | activatedResLoan hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .activatedResLoan rfl rfl (List.Sublist.refl _)
        (ih (fun old hr => hnew old (.activatedResLoan rfl hP hr)) true)
  | ghost hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .ghost rfl rfl (List.Sublist.refl _)
        (ih (fun old hr => hnew old (.ghost rfl hP hr)) false)
  | cyclicResLoan hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .cyclicResLoan rfl rfl
        (ih (fun old hr => hnew old (.cyclicResLoan rfl hP hr)) true)
  | ifThenElse hv hP hout hinner ih =>
      subst hv hout
      intro typed
      exact .ifThenElse rfl rfl (ih (fun old hr => hnew old (.ifThenElse rfl hP hr)) false)
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hget hP hout hinner ih =>
      subst hv hout
      intro typed
      obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
      refine .tuple rfl rfl (by simp) ?_
      intro j hj
      rw [List.getElem_set]
      by_cases hij : i = j
      case pos =>
        subst hij
        rw [if_pos rfl, hvi]
        exact ih (fun old hr => hnew old (.fieldTuple rfl hget hP hr)) false
      case neg =>
        rw [if_neg hij]
        exact .refl rfl
  | @fieldAdt v v_n out υ_f υ' T n cons αs? τs υs ηs f projs Pi hv hget hP hout hinner ih =>
      subst hv hout
      intro typed
      obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
      refine .adt rfl rfl (by simp) ?_
      intro j hj
      rw [List.getElem_set]
      by_cases hij : f = j
      case pos =>
        subst hij
        rw [if_pos rfl, hvi]
        exact ih (fun old hr => hnew old (.fieldAdt rfl hget hP hr)) _
      case neg =>
        rw [if_neg hij]
        exact .refl rfl

mutual
theorem Value.rehide_stripRetained (Y X : Finset Lifetime) :
    ∀ (v : Value) (typed : Bool), Value.Rehide Y typed v (v.stripRetained X)
  | .lit .., _ | .mutLoan .., _ | .cyclicMutLoan .., _ | .shrBorrow .., _
  | .deadShrBorrow .., _ | .resBorrow .., _ | .cyclicResBorrow .., _ | .bot none _, _
  | .fnPtr .., _ => .refl (by simp only [Value.stripRetained])
  | .var _ v, _ => .var rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v false)
  | .tuple vs, _ => by
      refine .tuple (vs' := vs.map (Value.stripRetained X)) rfl
        (by simp only [Value.stripRetained]) (by simp) ?_
      intro i hi
      simp only [List.getElem_map]
      exact Values.rehide_stripRetained Y X vs false _ (List.getElem_mem hi)
  | .mutBorrow _ _ _ _ _ v, _ => .mutBorrow rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v false)
  | .deadMutBorrow .., _ => .deadMutBorrow rfl (by simp only [Value.stripRetained]) (List.filter_sublist (p := fun x => decide (x ∉ X)))
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, _ =>
      .cyclicMutBorrow rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v true)
  | .virtualMutLoan _ _ v _ _, _ =>
      .virtualMutLoan rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v true)
  | .fakeMutLoan _ v, _ => .fakeMutLoan rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v false)
  | .shrLoan _ _ _ v, _ => .shrLoan rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v false)
  | .activatedResBorrow _ _ _ _ v, _ =>
      .activatedResBorrow rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v true)
  | .resLoan _ _ _ _ _ v _ _ _ _ _, _ =>
      .resLoan rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v true)
  | .activatedResLoan _ _ _ _ _ v _, _ =>
      .activatedResLoan rfl (by simp only [Value.stripRetained]) (List.filter_sublist (p := fun x => decide (x ∉ X))) (Value.rehide_stripRetained Y X v true)
  | .ghost v _, _ => .ghost rfl (by simp only [Value.stripRetained]) (List.filter_sublist (p := fun x => decide (x ∉ X))) (Value.rehide_stripRetained Y X v false)
  | .cyclicResLoan _ _ _ _ _ _ _ v, _ =>
      .cyclicResLoan rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v true)
  | .box v, _ => .box rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v false)
  | .adt _ _ cons _ _ vs ηs, _ => by
      refine .adt (vs' := vs.map (Value.stripRetained X)) (ηs' := ηs) rfl
        (by simp only [Value.stripRetained]) (by simp) ?_
      intro i hi
      simp only [List.getElem_map]
      exact Values.rehide_stripRetained Y X vs (!cons) _ (List.getElem_mem hi)
  | .bot (some v) _, _ =>
      .botSome rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v false)
  | .ifThenElse _ _ v _ _, _ =>
      .ifThenElse rfl (by simp only [Value.stripRetained]) (Value.rehide_stripRetained Y X v false)

theorem Values.rehide_stripRetained (Y X : Finset Lifetime) :
    ∀ (vs : List Value) (typed : Bool) (v : Value), v ∈ vs →
      Value.Rehide Y typed v (v.stripRetained X)
  | [], _, _, h => absurd h List.not_mem_nil
  | w :: ws, typed, v, h =>
      match List.mem_cons.mp h with
      | .inl he => he ▸ Value.rehide_stripRetained Y X w typed
      | .inr h => Values.rehide_stripRetained Y X ws typed v h
end

private theorem rehide_elems_refl {Y : Finset Lifetime} (el : List EnvElem) :
    List.Forall₂
      (fun e e' =>
        (e = .frame ∧ e' = .frame) ∨
        ∃ b v v', e = .binding b v ∧ e' = .binding b v' ∧ Value.Rehide Y false v v')
      el el := by
  apply List.forall₂_same.mpr
  intro e _
  cases e with
  | frame => exact .inl ⟨rfl, rfl⟩
  | binding b v => exact .inr ⟨b, v, v, rfl, rfl, .refl rfl⟩

theorem Env.Rehide.stripRetained (Y X : Finset Lifetime) (Ω : Env) :
    Env.Rehide Y Ω (Ω.stripRetained X) := by
  obtain ⟨el⟩ := Ω
  unfold Env.Rehide Env.stripRetained
  simp only
  induction el with
  | nil => exact List.Forall₂.nil
  | cons e el ih =>
      refine List.Forall₂.cons ?_ ih
      cases e with
      | frame => exact .inl ⟨rfl, rfl⟩
      | binding b v => exact .inr ⟨b, v, _, rfl, rfl, Value.rehide_stripRetained Y X v false⟩

private theorem rehide_updateElems {Y : Finset Lifetime} {v v' : Value}
    (hv : Value.Rehide Y false v v') :
    ∀ (el : List EnvElem) (i : Nat), (Env.mk el).lookup i = some v →
      List.Forall₂
        (fun e e' =>
          (e = .frame ∧ e' = .frame) ∨
          ∃ b v v', e = .binding b v ∧ e' = .binding b v' ∧ Value.Rehide Y false v v')
        el (Env.updateElems el i v')
  | [], i, h => by simp [Env.lookup, Env.bindings] at h
  | .frame :: el, i, h => by
      simp only [Env.updateElems]
      refine List.Forall₂.cons (.inl ⟨rfl, rfl⟩) (rehide_updateElems hv el i ?_)
      simpa [Env.lookup] using h
  | .binding b w :: el, 0, h => by
      simp only [Env.updateElems]
      have hw : w = v := by simpa [Env.lookup] using h
      subst hw
      exact List.Forall₂.cons (.inr ⟨b, w, v', rfl, rfl, hv⟩) (rehide_elems_refl el)
  | .binding b w :: el, i + 1, h => by
      simp only [Env.updateElems]
      refine List.Forall₂.cons (.inr ⟨b, w, w, rfl, rfl, .refl rfl⟩)
        (rehide_updateElems hv el i ?_)
      simpa [Env.lookup] using h

/-- An environment write whose replacement is a `≈_hidden` image of the replaced value is a
    `≈_hidden` step. -/
theorem EnvWrite.rehide {Y : Finset Lifetime} {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    (hnew : ∀ old, EnvRead Ω π old → ∀ typed, Value.Rehide Y typed old new) :
    Env.Rehide Y Ω Ω' := by
  obtain ⟨hlook, hwrite, rfl⟩ := hw
  have hv := hwrite.rehide (fun old hr => hnew old (.base hlook hr)) false
  exact rehide_updateElems hv Ω.elems π.pos hlook

mutual
theorem Value.hiddenAdtM_stripRetained (X : Finset Lifetime) :
    ∀ v : Value, (v.stripRetained X).hiddenAdtM = v.hiddenAdtM
  | .lit .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.stripRetained, Value.hiddenAdtM]
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v _ | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .ghost v _ | .bot (some v) _ | .ifThenElse _ _ v _ _ => by
      simp only [Value.stripRetained, Value.hiddenAdtM]
      exact Value.hiddenAdtM_stripRetained X v
  | .tuple vs => by
      simp only [Value.stripRetained, Value.hiddenAdtM]
      exact Values.hiddenAdtM_stripRetained X vs
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.stripRetained, Value.hiddenAdtM]
      rw [Values.hiddenAdtM_stripRetained X vs]

theorem Values.hiddenAdtM_stripRetained (X : Finset Lifetime) :
    ∀ vs : List Value, ((vs.map (Value.stripRetained X)).map fun v => v.hiddenAdtM).sum =
      (vs.map fun v => v.hiddenAdtM).sum
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, List.sum_cons]
      rw [Value.hiddenAdtM_stripRetained X v, Values.hiddenAdtM_stripRetained X vs]
end

private theorem sum_map_stripRetained (X : Finset Lifetime) :
    ∀ l : List (Binder × Value),
      ((l.map fun bv : Binder × Value => (bv.1, bv.2.stripRetained X)).map
          fun bv : Binder × Value => bv.2.hiddenAdtM).sum =
        (l.map fun bv : Binder × Value => bv.2.hiddenAdtM).sum
  | [] => rfl
  | bv :: l => by
      simp only [List.map_cons, List.sum_cons, Value.hiddenAdtM_stripRetained,
        sum_map_stripRetained X l]

private theorem bindings_stripRetained (X : Finset Lifetime) :
    ∀ el : List EnvElem, (Env.stripRetained ⟨el⟩ X).bindings =
      (Env.mk el).bindings.map (fun bv => (bv.1, bv.2.stripRetained X))
  | [] => rfl
  | .frame :: el => by
      simpa only [Env.stripRetained, List.map_cons, Env.bindings_cons_frame] using
        bindings_stripRetained X el
  | .binding b v :: el => by
      simp only [Env.stripRetained, List.map_cons, Env.bindings_cons_binding, List.cons.injEq,
        true_and]
      exact bindings_stripRetained X el

theorem Env.hiddenAdtM_stripRetained (Ω : Env) (X : Finset Lifetime) :
    (Ω.stripRetained X).hiddenAdtM = Ω.hiddenAdtM := by
  unfold Env.hiddenAdtM
  rw [bindings_stripRetained X Ω.elems]
  exact sum_map_stripRetained X _

/-! ### The execution state across `InstExists` -/

private theorem lftLe_of_constraints_dead' {Γ Γ' : BC.LftCtx}
    (hc : ∀ c ∈ Γ.constraints, BC.LftLe Γ' (some c.shorter) (some c.longer))
    (hd : ∀ α, α ∉ Γ.live → α ∉ Γ'.live) {a b : Option Lifetime} (h : BC.LftLe Γ a b) :
    BC.LftLe Γ' a b := by
  induction h with
  | refl he => exact .refl he
  | assum hc' => exact hc _ hc'
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd' =>
      cases hd' with
      | mem hn => exact .deadLe (.mem (hd _ hn))
      | empty => exact .deadLe .empty

/-- InstExists-Reveal keeps every constraint of `σ(Γ)` derivable in the output context. -/
private theorem reveal_ctxLe {Γ₀ Γ' : LftCtx} {γs : List Lifetime}
    {C C_H : Finset BC.LftConstraint}
    (hrec : Γ'.IsRecord Γ₀.live Γ₀.frozen
      (Γ₀.constraints.filter (fun c => c.longer ∉ γs.toFinset) ∪ C ∪ C_H)
      (Γ₀.hidden \ γs.toFinset))
    (hle : ∀ c ∈ Γ₀.constraints, c.longer ∈ γs →
      BC.LftLe Γ' (some c.shorter) (some c.longer)) :
    Γ₀.toLftCtx.Le Γ'.toLftCtx := by
  refine ⟨fun α hα => by rw [BC.LftLive, hrec.1]; exact hα,
    fun α hα => by rw [hrec.2.1]; exact hα, ?_⟩
  intro a b hab
  refine lftLe_of_constraints_dead' (fun c hc => ?_) (fun α hα hα' => hα (hrec.1 ▸ hα')) hab
  by_cases hγ : c.longer ∈ γs
  case pos => exact hle c hc hγ
  case neg =>
    apply BC.LftLe.assum
    rw [hrec.2.2.1]
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
    exact .inl (.inl ⟨hc, hγ⟩)

/-- InstExists-Reveal keeps the execution state, and is invisible in LLBC. -/
private theorem reveal_state {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {π : Path} {T : String} {n : Nat} {cons : Bool}
    {γs : List Lifetime} {σ : Lifetime → Lifetime} {Γ₀ : LftCtx} {Ω₀ : Env}
    {αs'? : Option (List (Option Lifetime))} {τs' : List BC.Value} {υs' : List Value}
    {C C_H : Finset BC.LftConstraint} {Ω₁ : Env}
    (hσ : Function.Bijective σ)
    (hfix : ∀ «λ», («λ» ∈ Γ.hidden ∨ Γ.fresh «λ») ∨ σ «λ» = «λ»)
    (hΓ₀ : LftCtx.IsSubst σ Γ Γ₀) (hΩ₀ : Ω₀ = Env.substLifetimesNL σ Ω)
    (hr₀ : EnvRead Ω₀ π (.adt T n cons αs'? τs' υs' γs))
    (hrec : Γ'.IsRecord Γ₀.live Γ₀.frozen
      (Γ₀.constraints.filter (fun c => c.longer ∉ γs.toFinset) ∪ C ∪ C_H)
      (Γ₀.hidden \ γs.toFinset))
    (hle : ∀ c ∈ Γ₀.constraints, c.longer ∈ γs →
      BC.LftLe Γ' (some c.shorter) (some c.longer))
    (hw : EnvWrite Ω₀ π (.adt T n cons αs'? τs' υs' []) Ω₁)
    (hΩ' : Ω' = Ω₁.stripRetained γs.toFinset)
    (hs : ExecutionState D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ExecutionState D Δ Γ' Ω' ∧ EnvToLLBC D Δ Ω' Ω_l := by
  obtain ⟨φ, hφ, -⟩ := Function.bijective_iff_has_inverse.mp hσ
  have hfixes : ∀ α ∈ Γ.frozen, σ α = α := by
    intro α hα
    rcases hfix α with (hh | hf) | he
    case inl.inl =>
      have h := Finset.mem_inter.mpr ⟨hh, hα⟩
      rw [Γ.hiddenFrozen] at h
      exact absurd h (Finset.notMem_empty _)
    case inl.inr => exact absurd hα hf.2.1
    case inr => exact he
  have hΔc : Δ.TypesClosed := hs.1.1.tyVarsWf.typesClosed
  have hlayout : Ω₀ = (Ω.substLifetimes σ).layoutMap φ := by
    rw [hΩ₀]
    exact Env.substLifetimesNL_eq_layoutMap_of_leftInv hφ Ω
  have hs₀ : LLBC.SimInv D Δ Γ₀ Ω₀ := by
    rw [hlayout, hΓ₀.1]
    exact ⟨(hs.1.1.renameLifetimes _ (LftSubstCompat.of_injective hσ.1) hfixes
        hs.1.2).layoutMap _,
      (Env.ClosedCycles.renameLifetimes _ hs.1.2).layoutMap _⟩
  have hrh₁ : Env.Rehide ∅ Ω₀ Ω₁ := by
    refine hw.rehide (fun old hrd typed => ?_)
    have he := EnvRead.det (π := π.projs) (pos := π.pos) hrd hr₀
    subst he
    exact .adt rfl rfl rfl (fun k hk => .refl rfl)
  have hrh₂ : Env.Rehide ∅ Ω₁ Ω' := hΩ' ▸ Env.Rehide.stripRetained ∅ _ Ω₁
  have hctx := reveal_ctxLe hrec hle
  have hM₀ : Ω₀.hiddenAdtM = Ω.hiddenAdtM.map σ := by
    rw [hΩ₀]
    exact Env.hiddenAdtM_substLifetimesNL σ Ω
  have hM₁ : Ω₁.hiddenAdtM + (γs : Multiset Lifetime) = Ω₀.hiddenAdtM := by
    have h := hw.hiddenAdtM_add hr₀
    simp only [Value.hiddenAdtM, Multiset.coe_nil, add_zero] at h
    ext x
    have h1 := congrArg (Multiset.count x) h
    simp only [Multiset.count_add] at h1 ⊢
    omega
  have hM' : Ω'.hiddenAdtM = Ω₁.hiddenAdtM := by
    rw [hΩ']
    exact Env.hiddenAdtM_stripRetained Ω₁ _
  have hnd₀ : Ω₀.hiddenAdtM.Nodup := by
    rw [hM₀]
    exact hs.2.2.nodup.map hσ.1
  have hnd₁ : (Ω₁.hiddenAdtM + (γs : Multiset Lifetime)).Nodup := by
    rw [hM₁]
    exact hnd₀
  refine ⟨⟨⟨(hrh₂.weakWellFormed (hrh₁.weakWellFormed hs₀.1)).mono hctx,
      hrh₂.closedCycles (hrh₁.closedCycles hs₀.2)⟩, ?_, ?_⟩, ?_⟩
  case refine_1 =>
    intro x hx
    rw [← Env.mem_hiddenAdtM, hM'] at hx
    rw [hrec.2.2.2, hΓ₀.2]
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    case refine_1 =>
      have hx₀ : x ∈ Ω₀.hiddenAdtM := by
        rw [← hM₁]
        exact Multiset.mem_add.mpr (.inl hx)
      rw [hM₀] at hx₀
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx₀
      exact Finset.mem_image_of_mem σ (hs.2.1 (Env.mem_hiddenAdtM.mp hy))
    case refine_2 =>
      intro hγ
      exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnd₁).2.2 hx
        (Multiset.mem_coe.mpr (List.mem_toFinset.mp hγ))
  case refine_2 =>
    apply Env.HiddenListsDistinct.of_nodup
    rw [hM']
    exact Multiset.nodup_of_le (Multiset.le_add_right _ _) hnd₁
  case refine_3 =>
    have hm := hs.refinement.memory
    have hEnv₀ : EnvToLLBC D Δ Ω₀ Ω_l := by
      rw [hlayout]
      exact (hEnv.substLifetimes hm σ).layoutMap (hm.substLifetimes σ) φ
    exact hrh₂.toLLBC (hrh₁.toLLBC hEnv₀)

/-- `InstExists` keeps the execution state, and is invisible in LLBC. -/
theorem InstExists.execution_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {π : Path} (h : InstExists Γ Ω π Γ' Ω')
    (hs : ExecutionState D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ExecutionState D Δ Γ' Ω' ∧ EnvToLLBC D Δ Ω' Ω_l := by
  cases h with
  | reveal hr hlen hσ hσγ hfix hΓ₀ hΩ₀ htoBC hr₀ hC hCH hrec hle hw hΩ' hshc hhcv =>
      exact reveal_state hσ hfix hΓ₀ hΩ₀ hr₀ hrec hle hw hΩ' hs hEnv
  | view hr hC hC' hext hshc hhcv hΩ' =>
      subst hΩ'
      refine ⟨ExecutionState.extendC_hidden hext (fun c hc => ?_) hs, hEnv⟩
      rcases Finset.mem_union.mp hc with hc | hc
      case inl =>
        obtain ⟨«λ», -, l, hl, rfl⟩ := hC hc
        exact hr.hiddenAdt_subset_of hs.2.1
          (Value.mem_hiddenAdt_adt.mpr (.inr (List.getElem_mem hl)))
      case inr =>
        obtain ⟨«λ», -, η, hη, rfl⟩ := hC' hc
        exact hη

end BorrowCheck.LLBCA

end
