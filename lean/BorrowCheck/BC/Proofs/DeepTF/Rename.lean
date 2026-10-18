/-
  BorrowCheck.BC.Proofs.DeepTF.Rename — renaming the lifetimes of a height
  certificate (`SubtypeDTFH`, `SharedDTFH`) along a permutation, at the same
  height. Used by `hasHeight` (`DeepTF/HeightExists.lean`) to give the deep
  function-pointer premises a uniform height over every fresh opening.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Height

@[expose] public section

namespace BorrowCheck.BC

section
variable (ρ : Equiv.Perm Lifetime)

/-- Lifetimes fresh for a renamed avoided set come from lifetimes fresh for the
    original one. -/
theorem Fresh.rename_back {n : Nat} {βs' : List Lifetime} {L : Finset Lifetime}
    {Γ : LftCtx} {a b : Value}
    (h : Fresh n βs' (L.image ρ ∪ (Γ.substLifetimes ρ).lifetimes ∪
      (a.substLifetimes ρ).allLifetimes ∪ (b.substLifetimes ρ).allLifetimes)) :
    Fresh n (βs'.map ρ.symm) (L ∪ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) := by
  have := Fresh.substLifetimes ρ.symm h
  rwa [LftCtx.lifetimes_substLifetimes, Value.allLifetimes_substLifetimes,
    Value.allLifetimes_substLifetimes, Finset.image_union, Finset.image_union,
    Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image,
    Finset.image_image, Equiv.symm_comp_self, Finset.image_id, Finset.image_id,
    Finset.image_id, Finset.image_id] at this

/-- Renaming the opened context of a function-pointer premise. -/
theorem LftCtx.extend_openFree_rename (Γ : LftCtx) (βs' : List Lifetime)
    (C : List LftVarConstraint) :
    (Γ.extend (βs'.map ρ.symm) (LftVarConstraint.openFree ((βs'.map ρ.symm).map some) C)).substLifetimes ρ =
      (Γ.substLifetimes ρ).extend βs'
        (LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.substLifetimes ρ C)) := by
  rw [LftCtx.extend_substLifetimes, LftVarConstraint.substLifetimes_openFree, List.map_map,
    Equiv.self_comp_symm, List.map_id]

/-- Renaming an opened component of a function pointer. -/
theorem Value.openBody_rename (βs' : List Lifetime) (τ : Value) :
    (τ.openBody ((βs'.map ρ.symm).map some)).substLifetimes ρ =
      (τ.substLifetimes ρ).openBody (βs'.map some) := by
  rw [Value.substLifetimes_openBody]
  simp only [List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id']

/-- Renaming the side conditions of a function-pointer premise. -/
theorem fnPtr_cond_rename {Γ : LftCtx} (βs' : List Lifetime) {C C' : List LftVarConstraint}
    (hc : LftVarConstraint.Closed (LftVarConstraint.openBody ((βs'.map ρ.symm).map some) C') ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody ((βs'.map ρ.symm).map some) C) ∧
      (Γ.extend (βs'.map ρ.symm)
        (LftVarConstraint.openFree ((βs'.map ρ.symm).map some) C')).SatisfiesList
        (LftVarConstraint.openFree ((βs'.map ρ.symm).map some) C)) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some)
        (LftVarConstraint.substLifetimes ρ C')) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some)
        (LftVarConstraint.substLifetimes ρ C)) ∧
      ((Γ.substLifetimes ρ).extend βs'
        (LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.substLifetimes ρ C'))).SatisfiesList
        (LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.substLifetimes ρ C)) := by
  obtain ⟨hC', hC, hsat⟩ := hc
  have hcl : ∀ C₀ : List LftVarConstraint,
      LftVarConstraint.Closed (LftVarConstraint.openBody ((βs'.map ρ.symm).map some) C₀) →
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some)
        (LftVarConstraint.substLifetimes ρ C₀)) := by
    intro C₀ h₀
    rw [← LftVarConstraint.closed_substLifetimes_iff (f := ρ),
      LftVarConstraint.substLifetimes_openBody] at h₀
    simpa only [List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id'] using h₀
  refine ⟨hcl C' hC', hcl C hC, ?_⟩
  intro c hc
  have heq : LftVarConstraint.openFree (βs'.map some) (LftVarConstraint.substLifetimes ρ C) =
      LftOptConstraint.substLifetimes ρ
        (LftVarConstraint.openFree ((βs'.map ρ.symm).map some) C) := by
    rw [LftVarConstraint.substLifetimes_openFree]
    simp only [List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id']
  rw [heq] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
  rw [← LftCtx.extend_openFree_rename]
  exact LftLe.substLifetimes ρ (hsat c₀ hc₀)

end

mutual

theorem SubtypeDTFH.rename {D : DeclCtx} {Δ : TyVarCtx} (ρ : Equiv.Perm Lifetime) :
    ∀ {n : Nat} {Γ : LftCtx} {Α : LftSet} {v w : Value},
    SubtypeDTFH D Δ n Γ Α v w →
    SubtypeDTFH D Δ n (Γ.substLifetimes ρ) (Α.image (Option.map ρ))
      (v.substLifetimes ρ) (w.substLifetimes ρ)
  | _, _, _, _, _, .refl he => by subst he; exact .refl rfl
  | _, Γ, Α, _, _, .literalValue (lit := l) he₀ he₁ => by
      subst he₀ he₁
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (SubtypeDTFH.literalValue (D := D) (Δ := Δ) (n := _)
          (Γ := Γ.substLifetimes ρ) (Α := Α.image (Option.map ρ)) (lit := l) rfl rfl)
  | _, _, _, _, _, .symbolicElim he₀ he₁ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .symbolicElim rfl rfl
  | _, _, _, _, _, .symbolicSubtype he₀ he₁ h => by
      subst he₀ he₁
      have ih := h.rename ρ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  | _, _, _, _, _, .ifThenElse he₀ he₁ h₀ h₁ => by
      subst he₀ he₁
      have ih₀ := h₀.rename ρ
      have ih₁ := h₁.rename ρ
      simp only [Value.substLifetimes] at ih₀ ih₁ ⊢
      exact .ifThenElse rfl rfl ih₀ ih₁
  | _, _, _, _, _, .symbolicLeft he h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicLeft rfl ih
  | _, _, _, _, _, .mutBorrow he₀ he₁ hl hp hc => by
      subst he₀ he₁
      have ihp := hp.rename ρ
      have ihc := hc.rename ρ
      simp only [Finset.image_empty] at ihp
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl (LftLe.substLifetimesR ρ hl) ihp
        (ihc.retarget (LftSet.filterLe_image_subst_retarget ρ))
  | _, _, _, _, _, .shrBorrow he₀ he₁ hl h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl (LftLe.substLifetimesR ρ hl) (h.rename ρ)
  | _, _, _, _, _, .mutLoan he₀ he₁ hl h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl (LftLe.substLifetimesR ρ hl) (h.rename ρ)
  | _, _, _, _, _, .shrLoan he₀ he₁ hl h => by
      subst he₀ he₁
      have ih := h.rename ρ
      rw [Finset.image_insert] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl rfl (LftLe.substLifetimesR ρ hl) ih
  | _, _, _, _, _, .resLoan he₀ he₁ hα hβ hp hc hf => by
      subst he₀ he₁
      have ihp := hp.rename ρ
      simp only [Finset.image_empty] at ihp
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (LftLe.substLifetimesR ρ hα) (LftLe.substLifetimesR ρ hβ) ihp
        ((hc.rename ρ).retarget (LftSet.filterLe_image_subst_retarget ρ)) (hf.rename ρ)
  | _, _, _, _, _, .resBorrow he₀ he₁ hα hβ hp hf => by
      subst he₀ he₁
      have ihf := hf.rename ρ
      simp only [Finset.image_empty] at ihf
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (LftLe.substLifetimesR ρ hα) (LftLe.substLifetimesR ρ hβ)
        ((hp.rename ρ).retarget (LftSet.filterLe_image_subst_retarget ρ)) ihf
  | _, _, _, _, _, .resLoanLeft he hpc hcf hs hce hguard h => by
      subst he
      have ih := h.rename ρ
      have hs' := ((subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.1 hs (σ := ρ)).change_alpha
        (LftSet.filterLe_image_subst ρ)
      have hg := Forgettable.substLifetimesR ρ hguard
      simp only [Finset.image_empty, Value.substLifetimes] at hg
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resLoanLeft rfl (Compat.substLifetimes ρ hpc) (Compat.substLifetimes ρ hcf) hs'
        (Compat.substLifetimes ρ hce) hg ih
  | _, _, _, _, _, .resBorrowLeft he hd h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowLeft rfl (LftDead.substLifetimesR ρ hd) ih
  | _, _, _, _, _, .resLoanRight he hd hpc hcf h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resLoanRight rfl (LftDead.substLifetimesR ρ hd) (Compat.substLifetimes ρ hpc)
        (Compat.substLifetimes ρ hcf) ih
  | _, _, _, _, _, .resBorrowRight he h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowRight rfl ih
  | _, _, _, _, _, .shrLoanSubsumed he₀ he₁ hm hl h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem (Option.map ρ) hm)
        (LftLe.substLifetimesR ρ hl) (h.rename ρ)
  | _, _, _, _, _, .box he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .box rfl rfl (h.rename ρ)
  | _, _, _, _, _, .tuple he₀ he₁ hlen h => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
        simpa only [List.getElem_map] using (h i (by simpa using hi)).rename ρ)
  | _, _, _, _, _, .bot he₀ he₁ hf hc => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .bot rfl rfl (Forgettable.substLifetimesR ρ hf) (Compat.substLifetimes ρ hc)
  | _, _, _, _, _, .mutLoanDeadLeft he₀ he₁ hd h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeft rfl rfl (LftDead.substLifetimesR ρ hd) (h.rename ρ)
  | _, _, _, _, _, .shrLoanDeadLeft he₀ he₁ hd h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanDeadLeft rfl rfl (LftDead.substLifetimesR ρ hd) (h.rename ρ)
  | _, _, _, _, _, .mutLoanRight he₀ he₁ h hf => by
      subst he₀ he₁
      have ih := h.rename ρ
      rw [LftCtx.kill_substLifetimesR] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRight rfl rfl ih (Forgettable.substLifetimesR ρ hf)
  | _, _, _, _, _, .mutLoanSame he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanSame rfl rfl (h.rename ρ)
  | _, _, _, _, _, .shrLoanRight he₀ he₁ h => by
      subst he₀ he₁
      have ih := h.rename ρ
      rw [Finset.image_insert] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRight rfl rfl ih
  | _, _, _, _, _, .adt he₀ he₁ hd hlenα hα hlenτ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adt rfl rfl hd (by simpa using hlenα)
        (fun i hi => by
          simpa only [List.getElem_map] using
            LftComp.substLifetimesR ρ (hα i (by simpa using hi)))
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using (h j (by simpa using hj)).rename ρ)
  | _, _, _, _, _, .cons he₀ he₁ hlenτ hc hlenυ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .cons rfl rfl (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
  | _, _, _, _, _, .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        hn (TypeDecl.fieldTypes_substLifetimes (σ := ρ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
  | _, _, _, _, _, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (TypeDecl.fieldTypes_substLifetimes (σ := ρ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
  | _, _, _, _, _, .adtStructAdt (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hone hlenα hlenα' hlenτ hc h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStructAdt rfl rfl hd hone (by simpa using hlenα) (by simpa using hlenα')
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (fun k hk => ?_)
      have e₀ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs) (τs := τs)
        (σ := ρ) rfl
      have e₁ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs')
        (τs := τs') (σ := ρ) rfl
      have hk' : k < (T_d.fieldTypes 0 αs τs).length := by simpa [e₀] using hk
      have ih := (h k hk').rename ρ
      simp only [e₀, e₁, List.getElem_map]
      exact ih
  | _, _, _, _, _, .fnPtr (m := m) (C := C) (C' := C') (τs := τs) (τs' := τs') (τ := τ)
      (τ' := τ') he₀ he₁ hlen L hc hs h => by
      subst he₀ he₁
      have e₀ : (Value.fnPtr m C τs τ).substLifetimes ρ = .fnPtr m
          (LftVarConstraint.substLifetimes ρ C) (τs.map (Value.substLifetimes ρ))
          (τ.substLifetimes ρ) := by
        simp [Value.substLifetimes, LftVarConstraint.substLifetimes]
      have e₁ : (Value.fnPtr m C' τs' τ').substLifetimes ρ = .fnPtr m
          (LftVarConstraint.substLifetimes ρ C') (τs'.map (Value.substLifetimes ρ))
          (τ'.substLifetimes ρ) := by
        simp [Value.substLifetimes, LftVarConstraint.substLifetimes]
      refine .fnPtr e₀ e₁ (by simpa using hlen) (L.image ρ) (fun βs' hfr' => ?_)
        (fun βs' hfr' k hk => ?_) (fun βs' hfr' => ?_)
      · exact fnPtr_cond_rename ρ βs' (hc _ (Fresh.rename_back ρ hfr'))
      · have ih := (hs _ (Fresh.rename_back ρ hfr') k (by simpa using hk)).rename ρ
        rw [LftCtx.extend_openFree_rename, Value.openBody_rename, Value.openBody_rename,
          Finset.image_empty] at ih
        simpa only [List.getElem_map] using ih
      · have ih := (h _ (Fresh.rename_back ρ hfr')).rename ρ
        rw [LftCtx.extend_openFree_rename, Value.openBody_rename, Value.openBody_rename,
          Finset.image_empty] at ih
        exact ih

theorem SubtypeVDTFH.rename {D : DeclCtx} {Δ : TyVarCtx} (ρ : Equiv.Perm Lifetime) :
    ∀ {n : Nat} {Γ : LftCtx} {q : Variance} {v w : Value},
    SubtypeVDTFH D Δ n Γ q v w →
    SubtypeVDTFH D Δ n (Γ.substLifetimes ρ) q (v.substLifetimes ρ) (w.substLifetimes ρ)
  | _, _, _, _, _, .covariant h => by
      have ih := h.rename ρ
      rw [Finset.image_empty] at ih
      exact .covariant ih
  | _, _, _, _, _, .contravariant h => by
      have ih := h.rename ρ
      rw [Finset.image_empty] at ih
      exact .contravariant ih
  | _, _, _, _, _, .invariant h h' => by
      have ih := h.rename ρ
      have ih' := h'.rename ρ
      rw [Finset.image_empty] at ih ih'
      exact .invariant ih ih'

theorem SharedDTFH.rename {D : DeclCtx} {Δ : TyVarCtx} (ρ : Equiv.Perm Lifetime) :
    ∀ {n : Nat} {Γ : LftCtx} {v w : Value},
    SharedDTFH D Δ n Γ v w →
    SharedDTFH D Δ n (Γ.substLifetimes ρ) (v.substLifetimes ρ) (w.substLifetimes ρ)
  | _, _, _, _, .refl he => by subst he; exact .refl rfl
  | _, Γ, _, _, .literalValue (lit := l) he₀ he₁ => by
      subst he₀ he₁
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (SharedDTFH.literalValue (D := D) (Δ := Δ) (n := _)
          (Γ := Γ.substLifetimes ρ) (lit := l) rfl rfl)
  | _, _, _, _, .mutBorrow he₀ he₁ hl hp hc => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl (LftLe.substLifetimesR ρ hl) (hp.rename ρ) (hc.rename ρ)
  | _, _, _, _, .shrBorrow he₀ he₁ hl h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl (LftLe.substLifetimesR ρ hl) (h.rename ρ)
  | _, _, _, _, .mutLoan he₀ he₁ hl h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl (LftLe.substLifetimesR ρ hl) (h.rename ρ)
  | _, _, _, _, .shrLoan he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl rfl (h.rename ρ)
  | _, _, _, _, .resBorrow he₀ he₁ hα hβ hp hf => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (LftLe.substLifetimesR ρ hα) (LftLe.substLifetimesR ρ hβ)
        (hp.rename ρ) (hf.rename ρ)
  | _, _, _, _, .resLoan he₀ he₁ hα hβ hp hc hf => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (LftLe.substLifetimesR ρ hα) (LftLe.substLifetimesR ρ hβ)
        (Compat.substLifetimes ρ hp) (hc.rename ρ) (hf.rename ρ)
  | _, _, _, _, .symbolicLeft he h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicLeft rfl ih
  | _, _, _, _, .resBorrowLeft he hd h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowLeft rfl (LftDead.substLifetimesR ρ hd) ih
  | _, _, _, _, .resBorrowRightF he h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrowRightF rfl ih
  | _, _, _, _, .resLoanLeft he hpc hcf h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resLoanLeft rfl (Compat.substLifetimes ρ hpc) (Compat.substLifetimes ρ hcf) ih
  | _, _, _, _, .resLoanRightF he hd hpc hcf h => by
      subst he
      have ih := h.rename ρ
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resLoanRightF rfl (LftDead.substLifetimesR ρ hd) (Compat.substLifetimes ρ hpc)
        (Compat.substLifetimes ρ hcf) ih
  | _, _, _, _, .box he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .box rfl rfl (h.rename ρ)
  | _, _, _, _, .tuple he₀ he₁ hlen h => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa using hlen) (fun i hi => by
        simpa only [List.getElem_map] using (h i (by simpa using hi)).rename ρ)
  | _, _, _, _, .bot he₀ he₁ hc => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .bot rfl rfl (Compat.substLifetimes ρ hc)
  | _, _, _, _, .mutLoanDeadLeft he₀ he₁ hd h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeft rfl rfl (LftDead.substLifetimesR ρ hd) (h.rename ρ)
  | _, _, _, _, .shrLoanLeft he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanLeft rfl rfl (h.rename ρ)
  | _, _, _, _, .mutLoanRight he₀ he₁ h => by
      subst he₀ he₁
      have ih := h.rename ρ
      rw [LftCtx.kill_substLifetimesR] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRight rfl rfl ih
  | _, _, _, _, .shrLoanRight he₀ he₁ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRight rfl rfl (h.rename ρ)
  | _, _, _, _, .adt he₀ he₁ hd hlenα hα hlenτ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adt rfl rfl hd (by simpa using hlenα)
        (fun i hi => by
          simpa only [List.getElem_map] using
            LftComp.substLifetimesR ρ (hα i (by simpa using hi)))
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using (h j (by simpa using hj)).rename ρ)
  | _, _, _, _, .cons he₀ he₁ hlenτ hc hlenυ h => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .cons rfl rfl (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
  | _, _, _, _, .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        hn (TypeDecl.fieldTypes_substLifetimes (σ := ρ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
  | _, _, _, _, .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h => by
      subst he₀ he₁ hτf
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (TypeDecl.fieldTypes_substLifetimes (σ := ρ) rfl)
        (by simpa using hlenυ)
        (fun k hk => by
          simpa only [List.getElem_map] using (h k (by simpa using hk)).rename ρ)
  | _, _, _, _, .adtStructAdt (T_d := T_d) (αs := αs) (αs' := αs') (τs := τs) (τs' := τs')
      he₀ he₁ hd hone hlenα hlenα' hlenτ hc h => by
      subst he₀ he₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStructAdt rfl rfl hd hone (by simpa using hlenα) (by simpa using hlenα')
        (by simpa using hlenτ)
        (fun j hj => by
          simpa only [List.getElem_map] using Compat.substLifetimes ρ (hc j (by simpa using hj)))
        (fun k hk => ?_)
      have e₀ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs) (τs := τs)
        (σ := ρ) rfl
      have e₁ := TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (n := 0) (αs := αs')
        (τs := τs') (σ := ρ) rfl
      have hk' : k < (T_d.fieldTypes 0 αs τs).length := by simpa [e₀] using hk
      have ih := (h k hk').rename ρ
      simp only [e₀, e₁, List.getElem_map]
      exact ih
  | _, _, _, _, .fnPtr (m := m) (C := C) (C' := C') (τs := τs) (τs' := τs') (τ := τ)
      (τ' := τ') he₀ he₁ hlen L hc hs h => by
      subst he₀ he₁
      have e₀ : (Value.fnPtr m C τs τ).substLifetimes ρ = .fnPtr m
          (LftVarConstraint.substLifetimes ρ C) (τs.map (Value.substLifetimes ρ))
          (τ.substLifetimes ρ) := by
        simp [Value.substLifetimes, LftVarConstraint.substLifetimes]
      have e₁ : (Value.fnPtr m C' τs' τ').substLifetimes ρ = .fnPtr m
          (LftVarConstraint.substLifetimes ρ C') (τs'.map (Value.substLifetimes ρ))
          (τ'.substLifetimes ρ) := by
        simp [Value.substLifetimes, LftVarConstraint.substLifetimes]
      refine .fnPtr e₀ e₁ (by simpa using hlen) (L.image ρ) (fun βs' hfr' => ?_)
        (fun βs' hfr' k hk => ?_) (fun βs' hfr' => ?_)
      · exact fnPtr_cond_rename ρ βs' (hc _ (Fresh.rename_back ρ hfr'))
      · have ih := (hs _ (Fresh.rename_back ρ hfr') k (by simpa using hk)).rename ρ
        rw [LftCtx.extend_openFree_rename, Value.openBody_rename, Value.openBody_rename] at ih
        simpa only [List.getElem_map] using ih
      · have ih := (h _ (Fresh.rename_back ρ hfr')).rename ρ
        rw [LftCtx.extend_openFree_rename, Value.openBody_rename, Value.openBody_rename] at ih
        exact ih
  | _, _, _, _, .symbolicElim he₀ he₁ => by
      subst he₀ he₁
      simp only [Value.substLifetimes]
      exact .symbolicElim rfl rfl
  | _, _, _, _, .symbolicSubtype he₀ he₁ h => by
      subst he₀ he₁
      have ih := h.rename ρ
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  | _, _, _, _, .ifThenElse he₀ he₁ h₀ h₁ => by
      subst he₀ he₁
      have ih₀ := h₀.rename ρ
      have ih₁ := h₁.rename ρ
      simp only [Value.substLifetimes] at ih₀ ih₁ ⊢
      exact .ifThenElse rfl rfl ih₀ ih₁

theorem SharedVDTFH.rename {D : DeclCtx} {Δ : TyVarCtx} (ρ : Equiv.Perm Lifetime) :
    ∀ {n : Nat} {Γ : LftCtx} {q : Variance} {v w : Value},
    SharedVDTFH D Δ n Γ q v w →
    SharedVDTFH D Δ n (Γ.substLifetimes ρ) q (v.substLifetimes ρ) (w.substLifetimes ρ)
  | _, _, _, _, _, .covariant h => .covariant (h.rename ρ)
  | _, _, _, _, _, .contravariant h => .contravariant (h.rename ρ)
  | _, _, _, _, _, .invariant h h' => .invariant (h.rename ρ) (h'.rename ρ)

end

end BorrowCheck.BC

end
