module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EndEntryCover
public import BorrowCheck.BC.Proofs.FullLifetimes
public import BorrowCheck.BC.Proofs.SubstDeclSyntax

/-!
# The walk through an instantiated field type (`Value.FieldWalkSplit`, r57 hand-off)

Proof-only. Three steps:
- `Ty.subst_comp_fws` / `Ty.subst_congr_fws`: substitutions compose, and only read the free
  lifetimes and type variables of the type (general `BC.Subst` API);
- `Value.instTransfer_fws`: the landing ⊥ transfers between two instantiations of the same type
  whose type arguments transfer it (at the non-contravariant positions, `WfVariance`);
- `Value.botTransfer_subst_fws`: a trans-free subtyping `C ≤ P` transfers the landing ⊥ under
  every instantiation, `C[σ]` to `P[σ]` (no `SubstOk.var`: a variable is compared by `refl`);
  the Dead-Right rules are dead-borrow sites (m4, `Value.BotOrSiteAt`).
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only: `σ ∘ ρ`, first `ρ`, then `σ`. -/
def Subst.comp_fws (ρ σ : Subst) : Subst where
  lftVars α := (ρ.lftVars α).bind σ.lftVars
  tyVars a := (ρ.tyVars a).subst σ

theorem LftVar.subst_subst_fws (ρ σ : Subst) (x : Option LftVar) :
    LftVar.subst σ (LftVar.subst ρ x) = LftVar.subst (ρ.comp_fws σ) x := by
  rcases x with _ | ⟨α⟩ | b
  · rfl
  · simp only [LftVar.subst, Subst.comp_fws]
    cases ρ.lftVars α with
    | none => rfl
    | some β => rfl
  · rfl

theorem LftVar.subst_ofOpt_fws (σ : Subst) (a : Option Lifetime) :
    LftVar.subst σ (LftVar.ofOpt a) = LftVar.ofOpt (a.bind σ.lftVars) := by
  rcases a with _ | a
  · rfl
  · rfl

private theorem Subst.comp_shift_fws (ρ σ : Subst) :
    ρ.shift.comp_fws σ.shift = (ρ.comp_fws σ).shift := by
  simp only [Subst.comp_fws, Subst.shift, Subst.mk.injEq, true_and]
  funext a
  exact Ty.shiftLft_subst (ρ.tyVars a) 0 σ σ.shift rfl (fun _ => rfl)

/-- **Substitutions compose.** -/
theorem Ty.subst_comp_fws (τ : Ty) :
    ∀ (ρ σ : Subst), (τ.subst ρ).subst σ = τ.subst (ρ.comp_fws σ) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (ρ σ : Subst), (τ.subst ρ).subst σ = τ.subst (ρ.comp_fws σ))
    (motive_2 := fun τs => ∀ (ρ σ : Subst),
      (τs.map (Ty.subst ρ)).map (Ty.subst σ) = τs.map (Ty.subst (ρ.comp_fws σ)))
    (motive_3 := fun V => ∀ (ρ σ : Subst),
      (V.map (Option.map (List.map (Ty.subst ρ)))).map (Option.map (List.map (Ty.subst σ))) =
        V.map (Option.map (List.map (Ty.subst (ρ.comp_fws σ)))))
    (motive_4 := fun o => ∀ (ρ σ : Subst),
      (o.map (List.map (Ty.subst ρ))).map (List.map (Ty.subst σ)) =
        o.map (List.map (Ty.subst (ρ.comp_fws σ))))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.subst]
  case var => intro a ρ σ; simp only [Ty.subst, Subst.comp_fws]
  case tuple =>
    intro τs ih ρ σ
    simp only [Ty.subst, ih ρ σ]
  case mutBorrow =>
    intro α p q ihp ihq ρ σ
    simp only [Ty.subst, ihp ρ σ, ihq ρ σ, LftVar.subst_subst_fws]
  case shrBorrow | mutLoan | shrLoan =>
    intro α p ih ρ σ
    simp only [Ty.subst, ih ρ σ, LftVar.subst_subst_fws]
  case box | bot =>
    intro p ih ρ σ
    simp only [Ty.subst, ih ρ σ]
  case resBorrow =>
    intro α p β f ihp ihf ρ σ
    simp only [Ty.subst, ihp ρ σ, ihf ρ σ, LftVar.subst_subst_fws]
  case resLoan =>
    intro α p q β f ihp ihq ihf ρ σ
    simp only [Ty.subst, ihp ρ σ, ihq ρ σ, ihf ρ σ, LftVar.subst_subst_fws]
  case adt =>
    intro T αs τs ih ρ σ
    simp only [Ty.subst, ih ρ σ, List.map_map, Function.comp_def, LftVar.subst_subst_fws]
  case cons =>
    intro T n τs υs ih ihυ ρ σ
    simp only [Ty.subst, ih ρ σ, ihυ ρ σ]
  case fnPtr =>
    intro n C τs τ ihs ih ρ σ
    simp only [Ty.subst, ihs ρ.shift σ.shift, ih ρ.shift σ.shift, Subst.comp_shift_fws,
      List.map_map, Function.comp_def, LftVar.subst_subst_fws]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ ρ σ
    simp only [Ty.subst, ih₀ ρ σ, ih₁ ρ σ]
  case variants =>
    intro T τs V ih ihV ρ σ
    simp only [Ty.subst_variants, ih ρ σ, ihV ρ σ]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs ρ σ
    simp only [List.map_cons, ih ρ σ, ihs ρ σ]
  case nil => intros; rfl
  case cons =>
    intro o V iho ihV ρ σ
    simp only [List.map_cons, iho ρ σ, ihV ρ σ]
  case none => intros; rfl
  case some =>
    intro val ih ρ σ
    simp only [Option.map_some, ih ρ σ]

private theorem Tys.mem_foldl_typeVars_fws {a : String} {τs : List Ty} {τ : Ty}
    (hτ : τ ∈ τs) (ha : a ∈ τ.allTypeVars) {acc : Finset String} :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) acc := by
  induction τs generalizing acc with
  | nil => simp at hτ
  | cons v vs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hτ with rfl | hτ
      · have key : ∀ (ws : List Ty) (acc' : Finset String), a ∈ acc' →
            a ∈ ws.foldl (fun acc τ => acc ∪ τ.allTypeVars) acc' := by
          intro ws
          induction ws with
          | nil => exact fun _ h => h
          | cons w ws ihw => exact fun acc' h => ihw _ (Finset.mem_union_left _ h)
        exact key _ _ (Finset.mem_union_right _ ha)
      · exact ih hτ

theorem LftVar.subst_congr_fws {σ σ' : Subst} {x : Option LftVar}
    (h : ∀ α ∈ LftVar.freeLifetimes x, σ.lftVars α = σ'.lftVars α) :
    LftVar.subst σ x = LftVar.subst σ' x := by
  rcases x with _ | ⟨α⟩ | b
  · rfl
  · simp only [LftVar.subst, h α (by simp [LftVar.freeLifetimes, LftVar.toFree?])]
  · rfl

/-- **A substitution only reads the free lifetimes and the type variables of the type.** -/
theorem Ty.subst_congr_fws (τ : Ty) :
    ∀ (σ σ' : Subst), (∀ α ∈ τ.fullLifetimes, σ.lftVars α = σ'.lftVars α) →
      (∀ a ∈ τ.allTypeVars, σ.tyVars a = σ'.tyVars a) → τ.subst σ = τ.subst σ' := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (σ σ' : Subst), (∀ α ∈ τ.fullLifetimes, σ.lftVars α = σ'.lftVars α) →
      (∀ a ∈ τ.allTypeVars, σ.tyVars a = σ'.tyVars a) → τ.subst σ = τ.subst σ')
    (motive_2 := fun τs => ∀ (σ σ' : Subst),
      (∀ τ ∈ τs, ∀ α ∈ τ.fullLifetimes, σ.lftVars α = σ'.lftVars α) →
      (∀ τ ∈ τs, ∀ a ∈ τ.allTypeVars, σ.tyVars a = σ'.tyVars a) →
      τs.map (Ty.subst σ) = τs.map (Ty.subst σ'))
    (motive_3 := fun V => ∀ (σ σ' : Subst),
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, ∀ α ∈ υ.fullLifetimes, σ.lftVars α = σ'.lftVars α) →
      (∀ υs, some υs ∈ V → ∀ υ ∈ υs, ∀ a ∈ υ.allTypeVars, σ.tyVars a = σ'.tyVars a) →
      V.map (Option.map (List.map (Ty.subst σ))) = V.map (Option.map (List.map (Ty.subst σ'))))
    (motive_4 := fun o => ∀ (σ σ' : Subst),
      (∀ υs, o = some υs → ∀ υ ∈ υs, ∀ α ∈ υ.fullLifetimes, σ.lftVars α = σ'.lftVars α) →
      (∀ υs, o = some υs → ∀ υ ∈ υs, ∀ a ∈ υ.allTypeVars, σ.tyVars a = σ'.tyVars a) →
      o.map (List.map (Ty.subst σ)) = o.map (List.map (Ty.subst σ')))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.subst]
  case var =>
    intro a σ σ' _ ht
    simp only [Ty.subst]
    exact ht a (by simp [Ty.allTypeVars])
  case tuple =>
    intro τs ih σ σ' hl ht
    simp only [Ty.subst, ih σ σ'
      (fun τ hτ α hα => hl α (by simpa [Ty.fullLifetimes] using
        Tys.mem_foldl_fullLifetimes (acc := ∅) hτ hα))
      (fun τ hτ a ha => ht a (by simpa [Ty.allTypeVars] using
        Tys.mem_foldl_typeVars_fws (acc := ∅) hτ ha))]
  case mutBorrow =>
    intro α p q ihp ihq σ σ' hl ht
    simp only [Ty.fullLifetimes, Ty.allTypeVars, Finset.mem_union] at hl ht
    simp only [Ty.subst, ihp σ σ' (fun β h => hl β (Or.inl (Or.inr h)))
        (fun a h => ht a (Or.inl h)),
      ihq σ σ' (fun β h => hl β (Or.inr h)) (fun a h => ht a (Or.inr h)),
      LftVar.subst_congr_fws (fun β h => hl β (Or.inl (Or.inl h)))]
  case shrBorrow | mutLoan | shrLoan =>
    intro α p ih σ σ' hl ht
    simp only [Ty.fullLifetimes, Ty.allTypeVars, Finset.mem_union] at hl ht
    simp only [Ty.subst, ih σ σ' (fun β h => hl β (Or.inr h)) ht,
      LftVar.subst_congr_fws (fun β h => hl β (Or.inl h))]
  case box | bot =>
    intro p ih σ σ' hl ht
    simp only [Ty.fullLifetimes, Ty.allTypeVars] at hl ht
    simp only [Ty.subst, ih σ σ' hl ht]
  case resBorrow =>
    intro α p β f ihp ihf σ σ' hl ht
    simp only [Ty.fullLifetimes, Ty.allTypeVars, Finset.mem_union] at hl ht
    simp only [Ty.subst, ihp σ σ' (fun γ h => hl γ (Or.inl (Or.inl (Or.inr h))))
        (fun a h => ht a (Or.inl h)),
      ihf σ σ' (fun γ h => hl γ (Or.inr h)) (fun a h => ht a (Or.inr h)),
      LftVar.subst_congr_fws (fun γ h => hl γ (Or.inl (Or.inl (Or.inl h)))),
      LftVar.subst_congr_fws (x := β) (fun γ h => hl γ (Or.inl (Or.inr h)))]
  case resLoan =>
    intro α p q β f ihp ihq ihf σ σ' hl ht
    simp only [Ty.fullLifetimes, Ty.allTypeVars, Finset.mem_union] at hl ht
    simp only [Ty.subst, ihp σ σ' (fun γ h => hl γ (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        (fun a h => ht a (Or.inl (Or.inl h))),
      ihq σ σ' (fun γ h => hl γ (Or.inl (Or.inl (Or.inr h))))
        (fun a h => ht a (Or.inl (Or.inr h))),
      ihf σ σ' (fun γ h => hl γ (Or.inr h)) (fun a h => ht a (Or.inr h)),
      LftVar.subst_congr_fws (fun γ h => hl γ (Or.inl (Or.inl (Or.inl (Or.inl h))))),
      LftVar.subst_congr_fws (x := β) (fun γ h => hl γ (Or.inl (Or.inr h)))]
  case adt =>
    intro T αs τs ih σ σ' hl ht
    simp only [Ty.fullLifetimes, Ty.allTypeVars, Finset.mem_union] at hl ht
    have hαs : αs.map (LftVar.subst σ) = αs.map (LftVar.subst σ') :=
      List.map_congr_left fun x hx => LftVar.subst_congr_fws fun γ h => hl γ (Or.inl (by
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨x, hx, by simpa [LftVar.freeLifetimes] using h⟩))
    simp only [Ty.subst, hαs, ih σ σ'
      (fun τ hτ γ h => hl γ (Or.inr (Tys.mem_foldl_fullLifetimes hτ h)))
      (fun τ hτ a h => ht a (Tys.mem_foldl_typeVars_fws hτ h))]
  case cons =>
    intro T n τs υs ih ihυ σ σ' hl ht
    simp only [Ty.fullLifetimes, Ty.allTypeVars, Finset.mem_union] at hl ht
    simp only [Ty.subst, ih σ σ'
        (fun τ hτ γ h => hl γ (Or.inl (Tys.mem_foldl_fullLifetimes hτ h)))
        (fun τ hτ a h => ht a (Or.inl (Tys.mem_foldl_typeVars_fws hτ h))),
      ihυ σ σ' (fun τ hτ γ h => hl γ (Or.inr (Tys.mem_foldl_fullLifetimes hτ h)))
        (fun τ hτ a h => ht a (Or.inr (Tys.mem_foldl_typeVars_fws hτ h)))]
  case fnPtr =>
    intro n C τs τ ihs ih σ σ' hl ht
    simp only [Ty.fullLifetimes, Ty.allTypeVars, Finset.mem_union] at hl ht
    have hsl : ∀ (τ : Ty), (∀ γ ∈ τ.fullLifetimes, σ.lftVars γ = σ'.lftVars γ) →
        ∀ γ ∈ τ.fullLifetimes, σ.shift.lftVars γ = σ'.shift.lftVars γ :=
      fun _ h γ hγ => h γ hγ
    have hst : ∀ (τ : Ty), (∀ a ∈ τ.allTypeVars, σ.tyVars a = σ'.tyVars a) →
        ∀ a ∈ τ.allTypeVars, σ.shift.tyVars a = σ'.shift.tyVars a := by
      intro _ h a ha
      simp only [Subst.shift, h a ha]
    have hC : C.map (fun c => (⟨LftVar.subst σ c.shorter, LftVar.subst σ c.longer⟩ :
          LftVarConstraint)) =
        C.map (fun c => ⟨LftVar.subst σ' c.shorter, LftVar.subst σ' c.longer⟩) := by
      refine List.map_congr_left fun c hc => ?_
      rw [LftVar.subst_congr_fws (x := c.shorter) fun γ h => hl γ (Or.inl (Or.inl
          (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl h⟩))),
        LftVar.subst_congr_fws (x := c.longer) fun γ h => hl γ (Or.inl (Or.inl
          (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr h⟩)))]
    simp only [Ty.subst, hC,
      ihs σ.shift σ'.shift
        (fun τ hτ => hsl τ fun γ h => hl γ (Or.inl (Or.inr (Tys.mem_foldl_fullLifetimes hτ h))))
        (fun τ hτ => hst τ fun a h => ht a (Or.inl (Tys.mem_foldl_typeVars_fws hτ h))),
      ih σ.shift σ'.shift (hsl τ fun γ h => hl γ (Or.inr h)) (hst τ fun a h => ht a (Or.inr h))]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ σ σ' hl ht
    simp only [Ty.fullLifetimes, Ty.allTypeVars, Finset.mem_union] at hl ht
    simp only [Ty.subst, ih₀ σ σ' (fun γ h => hl γ (Or.inl h)) (fun a h => ht a (Or.inl h)),
      ih₁ σ σ' (fun γ h => hl γ (Or.inr h)) (fun a h => ht a (Or.inr h))]
  case variants =>
    intro T τs V ih ihV σ σ' hl ht
    simp only [Ty.subst_variants,
      ih σ σ' (fun τ hτ γ h => hl γ (Ty.mem_fullLifetimes_variants.mpr
          (Or.inl (Tys.mem_foldl_fullLifetimes hτ h))))
        (fun τ hτ a h => ht a (Ty.mem_allTypeVars_variants.mpr
          (Or.inl (Tys.mem_foldl_typeVars_fws hτ h)))),
      ihV σ σ' (fun υs hυs υ hυ γ h => hl γ (Ty.mem_fullLifetimes_variants.mpr
          (Or.inr ⟨υs, hυs, υ, hυ, h⟩)))
        (fun υs hυs υ hυ a h => ht a (Ty.mem_allTypeVars_variants.mpr
          (Or.inr ⟨υs, hυs, υ, hυ, h⟩)))]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs σ σ' hl ht
    simp only [List.map_cons,
      ih σ σ' (hl τ List.mem_cons_self) (ht τ List.mem_cons_self),
      ihs σ σ' (fun v hv => hl v (List.mem_cons_of_mem _ hv))
        (fun v hv => ht v (List.mem_cons_of_mem _ hv))]
  case nil => intros; rfl
  case cons =>
    intro o V iho ihV σ σ' hl ht
    simp only [List.map_cons,
      iho σ σ' (fun υs hυs => hl υs (hυs ▸ List.mem_cons_self))
        (fun υs hυs => ht υs (hυs ▸ List.mem_cons_self)),
      ihV σ σ' (fun υs hυs => hl υs (List.mem_cons_of_mem _ hυs))
        (fun υs hυs => ht υs (List.mem_cons_of_mem _ hυs))]
  case none => intros; rfl
  case some =>
    intro val ih σ σ' hl ht
    simp only [Option.map_some,
      ih σ σ' (hl val rfl) (ht val rfl)]

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

private theorem findIdx?_nodup_fws {xs : List String} (hnd : xs.Nodup) {j : Nat}
    (hj : j < xs.length) : xs.findIdx? (fun b => decide (b = xs[j])) = some j := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hj, by simp, fun i hij => ?_⟩
  simp only [decide_eq_true_eq]
  intro h
  have := (hnd.getElem_inj_iff (hi := by omega) (hj := hj)).mp h
  omega

/-- The instantiation of a declaration maps its `j`-th type variable to the `j`-th argument. -/
theorem Subst.ofParams_tyVars_fws {ls : List Lifetime} {tvs : List String}
    {L : List (Option Lifetime)} {τs : List BC.Ty} (hnd : tvs.Nodup) {j : Nat}
    (hj : j < tvs.length) :
    (BC.Subst.ofParams ls tvs L τs).tyVars tvs[j] = (τs[j]?).getD (.var tvs[j]) := by
  simp only [BC.Subst.ofParams, findIdx?_nodup_fws hnd hj]

/-- `Subst.ofParams_tyVars_fws` at the instantiation of a constructor of a consistent
    declaration. -/
theorem substParamsExists_tyVars_fws {T_d : BC.TypeDecl} (hcon : T_d.Consistent) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List BC.Ty) (γs : List (Option Lifetime)) {j : Nat}
    (hj : j < T_d.typeVars.length) :
    (T_d.substParamsExists n αs τs γs).tyVars T_d.typeVars[j].name =
      (τs[j]?).getD (.var T_d.typeVars[j].name) := by
  have h := Subst.ofParams_tyVars_fws (ls := T_d.lifetimes.map BC.LftBinder.name ++
      T_d.ctorExists n) (L := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)
    (τs := τs) hcon.2.2.2.2.2.1 (j := j) (by simpa using hj)
  simpa only [BC.TypeDecl.substParamsExists, List.getElem_map] using h

/-- A field type of a constructor is an instantiated declared field, of an existing
    constructor. -/
theorem fieldTypesExists_getElem?_fws {T_d : BC.TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)} {τ : BC.Ty}
    (h : (T_d.fieldTypesExists n αs τs γs)[k]? = some τ) :
    n < T_d.constructors.length ∧ ∃ H, (T_d.ctor n).types[k]? = some H ∧
      τ = H.subst (T_d.substParamsExists n αs τs γs) := by
  simp only [BC.TypeDecl.fieldTypesExists, List.getElem?_map] at h
  obtain ⟨H, hH, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_, H, hH, rfl⟩
  by_contra hn
  have hempty : T_d.ctor n = ⟨none, [], []⟩ := by
    simp only [BC.TypeDecl.ctor,
      List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega), Option.getD_none]
  simp [hempty, BC.Constructor.types] at hH

/-- The declared fields of a well-formed declaration are covariantly well formed. -/
theorem wfVariance_field_fws (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n k : Nat} (hn : n < T_d.constructors.length) {H : BC.Ty}
    (hH : (T_d.ctor n).types[k]? = some H) : BC.WfVariance D .covariant T_d H := by
  have hc := hD.wfVarianceCond hd n hn
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hH
  cases hc with
  | cons he hall =>
      cases he
      exact hall k hk
  | _ => contradiction

private theorem Variance.ne_contra_of_le_fws {p v : BC.Variance} (hp : p ≠ .contravariant)
    (hle : p ≤ v) : v ≠ .contravariant := by
  intro hv
  subst hv
  cases p with
  | covariant => exact absurd hle (by simp [LE.le, BC.Variance.Le])
  | contravariant => exact hp rfl
  | invariant => exact absurd hle (by simp [LE.le, BC.Variance.Le])

private theorem Variance.compose_ne_contra_fws {p v : BC.Variance} (hp : p ≠ .contravariant)
    (hv : v ≠ .contravariant) : p.compose v ≠ .contravariant := by
  cases p with
  | covariant => exact hv
  | contravariant => exact absurd rfl hp
  | invariant => simp [BC.Variance.compose]

/-- Proof-only: `Value.BotTransfer` on paths of length at most `M`. -/
def Value.BotTransferLe (D : BC.DeclCtx) (M : Nat) (C P : BC.Ty) : Prop :=
  ∀ (w : Value) (S : PathElems) (A : BC.Ty), S.length ≤ M →
    Value.StructAtD D true w C S (.bot A) → w.WalkOk S → Value.BotOrSiteAt D w P S

theorem Value.BotTransferLe.mono {M M' : Nat} {C P : BC.Ty} (h : Value.BotTransferLe D M C P)
    (hM : M' ≤ M) : Value.BotTransferLe D M' C P :=
  fun w S A hS => h w S A (by omega)

/-- The statement of `Value.instTransfer_fws` at the path bound `M`. -/
def Value.InstTransferAt (D : BC.DeclCtx) (M : Nat) : Prop :=
  ∀ {p : BC.Variance} {V : BC.TypeDecl} {F : BC.Ty} {σ σ' : BC.Subst},
    p ≠ .contravariant → BC.WfVariance D p V F →
    (∀ i (hi : i < V.typeVars.length), V.typeVars[i].variance ≠ .contravariant →
      Value.BotTransferLe D M (σ.tyVars V.typeVars[i].name) (σ'.tyVars V.typeVars[i].name)) →
    Value.BotTransferLe D M (F.subst σ) (F.subst σ')

theorem LftVar.map_subst_ofOpt_fws (σ : BC.Subst) (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map (BC.LftVar.subst σ) =
      (αs.map (·.bind σ.lftVars)).map BC.LftVar.ofOpt := by
  simp only [List.map_map, Function.comp_def, BC.LftVar.subst_ofOpt_fws]

/-- Instantiating, then substituting: the lifetimes. -/
theorem Subst.ofParams_comp_lftVars_fws (ls : List Lifetime) (tvs : List String)
    (L : List (Option Lifetime)) (τs : List BC.Ty) (θ : BC.Subst) (α : Lifetime) :
    ((BC.Subst.ofParams ls tvs L τs).comp_fws θ).lftVars α =
      (BC.Subst.ofParams ls tvs (L.map (·.bind θ.lftVars)) (τs.map (BC.Ty.subst θ))).lftVars α := by
  simp only [BC.Subst.comp_fws, BC.Subst.ofParams]
  cases ls.findIdx? (fun β => decide (β = α)) with
  | none => rfl
  | some i =>
      simp only [List.getElem?_map]
      cases L[i]? with
      | none => rfl
      | some x => rfl

/-- Instantiating, then substituting: a bound type variable. -/
theorem Subst.ofParams_comp_tyVars_fws (ls : List Lifetime) {tvs : List String}
    (L : List (Option Lifetime)) {τs : List BC.Ty} (θ : BC.Subst) {a : String}
    (ha : a ∈ tvs) (hlen : τs.length = tvs.length) :
    ((BC.Subst.ofParams ls tvs L τs).comp_fws θ).tyVars a =
      (BC.Subst.ofParams ls tvs (L.map (·.bind θ.lftVars)) (τs.map (BC.Ty.subst θ))).tyVars a := by
  have hsome : (tvs.findIdx? (fun b => decide (b = a))).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨a, ha, by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  have hjlt : j < τs.length := hlen ▸ (List.findIdx?_eq_some_iff_getElem.mp hj).1
  simp only [BC.Subst.comp_fws, BC.Subst.ofParams, hj, List.getElem?_map,
    List.getElem?_eq_getElem hjlt, Option.map_some, Option.getD_some]

/-- **The declared field types of an instantiation, substituted**, are the field types of the
    substituted instantiation (no existential lifetime). -/
theorem fieldTypes_subst_fws (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl}
    (hd : D.HasTypeDecl T T_d) (n : Nat) (αs : List (Option Lifetime)) {τs : List BC.Ty}
    (hlen : τs.length = T_d.typeVars.length) (θ : BC.Subst) :
    (T_d.fieldTypes n αs τs).map (BC.Ty.subst θ) =
      T_d.fieldTypes n (αs.map (·.bind θ.lftVars)) (τs.map (BC.Ty.subst θ)) := by
  simp only [BC.TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left fun H hH => ?_
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨none, [], []⟩ := by
      simp only [BC.TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega), Option.getD_none]
    simp [hempty, BC.Constructor.types] at hH
  have hvars := ((hD.consistent hd).1 _ (BC.TypeDecl.ctor_mem hn) H hH).2
  simp only [Function.comp_apply, BC.Ty.subst_comp_fws]
  refine BC.Ty.subst_congr_fws H _ _ (fun α _ => ?_) (fun a ha => ?_)
  · exact Subst.ofParams_comp_lftVars_fws _ _ _ _ θ α
  · have ha' := hvars ha
    simp only [BC.TypeDecl.boundTypeVars, List.mem_toFinset] at ha'
    exact Subst.ofParams_comp_tyVars_fws _ _ θ ha' (by simpa using hlen)

/-- A child read at the head of a path. -/
private theorem read_child_fws {v c : Value} {e : PathElem} (h : v.childAt e = some c) :
    Read v [e] c :=
  Read.cons_iff.mpr ⟨c, h, .base rfl rfl⟩

/-- The induction step of `Value.instTransfer_fws`, by induction on the variance derivation of
    `F`, given the statement for shorter paths (`hout`, used at a nested ADT: its fields are
    instantiations of another declaration). -/
private theorem instTransfer_step_fws (hD : D.WellFormed) (M : Nat)
    (hout : ∀ M' < M, Value.InstTransferAt D M') {p : BC.Variance} {V : BC.TypeDecl}
    {F : BC.Ty} (hF : BC.WfVariance D p V F) {σ σ' : BC.Subst} :
    p ≠ .contravariant →
    (∀ i (hi : i < V.typeVars.length), V.typeVars[i].variance ≠ .contravariant →
      Value.BotTransferLe D M (σ.tyVars V.typeVars[i].name) (σ'.tyVars V.typeVars[i].name)) →
    Value.BotTransferLe D M (F.subst σ) (F.subst σ') := by
  induction hF with
  | lit he =>
      intro _ _ w S A _ hw _
      subst he
      obtain ⟨_, _, _, -, -, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh
      cases hh with
      | vField _ _ hty _ => cases hty
  | var hi he hn hle =>
      intro hp hargs
      subst he hn
      simp only [BC.Ty.subst]
      exact hargs _ hi (Variance.ne_contra_of_le_fws hp hle)
  | tuple he _ ih =>
      intro hp hargs w S A hS hw hok
      subst he
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨ws, i, c, τ, P, rfl, rfl, hwi, hτi, hP⟩ := hh.inv_tuple
      rw [List.getElem?_map] at hτi
      obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hτi
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hτ₀
      simp only [List.length_append, List.length_cons] at hS
      exact (ih i hi hp hargs c P A (by omega) hP
        (hok'.drop (read_child_fws (by simpa [Value.childAt] using hwi)))).descend
        (by simpa [Value.childAt] using hwi) fun _ _ hs => .tuple hwi (by simp [List.getElem?_map, List.getElem?_eq_getElem hi]) hs
  | mutBorrow he _ _ _ _ ihc =>
      intro hp hargs w S A hS hw hok
      subst he
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨_, _, _, _, _, c, P, rfl, rfl, hP⟩ := hh.inv_mutBorrow
      simp only [List.length_append, List.length_cons] at hS
      exact (ihc hp hargs c P A (by omega) hP
        (hok'.drop (read_child_fws rfl))).descend rfl
        fun _ _ hs => .mutBorrow hs
  | shrBorrow he _ _ _ =>
      intro _ _ w S A _ hw _
      subst he
      obtain ⟨_, _, _, -, -, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh
      cases hh with
      | vField _ _ hty _ => cases hty
  | mutLoan he _ _ ih =>
      intro hp hargs w S A hS hw hok
      subst he
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh ⊢
      simp only [List.length_append] at hS
      exact Value.BotOrSiteAt.chain hc ((ih hp hargs v' S' A (by omega) hh.inv_mutLoan
        (hok.drop hc.read)).mutLoan _)
  | resBorrow he _ _ _ _ ihp _ =>
      intro hp hargs w S A hS hw hok
      subst he
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨_, _, _, _, _, c, P, rfl, rfl, hP⟩ := hh.inv_resBorrow
      simp only [List.length_append, List.length_cons] at hS
      exact (ihp hp hargs c P A (by omega) hP
        (hok'.drop (read_child_fws rfl))).descend rfl
        fun _ _ hs => .resBorrow rfl hs
  | resLoan he _ _ _ _ _ _ _ ihf =>
      intro hp hargs w S A hS hw hok
      subst he
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      simp only [List.length_append] at hS
      rcases hh.inv_resLoan with ⟨hnh, hP⟩ | hl
      · exact (ihf hp hargs v' S' A (by omega) hP hok').tyResLoan hnh
      · exact absurd hl (hok'.notLive (S₀ := []) rfl (.base rfl rfl))
  | shrLoan he _ _ ih =>
      intro hp hargs w S A hS hw hok
      subst he
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh ⊢
      simp only [List.length_append] at hS
      exact Value.BotOrSiteAt.chain hc ((ih hp hargs v' S' A (by omega) hh.inv_shrLoan
        (hok.drop hc.read)).shrLoan _)
  | box he _ ih =>
      intro hp hargs w S A hS hw hok
      subst he
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨c, P, rfl, rfl, hP⟩ := hh.inv_box
      simp only [List.length_append, List.length_cons] at hS
      exact (ih hp hargs c P A (by omega) hP
        (hok'.drop (read_child_fws rfl))).descend rfl
        fun _ _ hs => .box hs
  | @adt p V v Υ U_d αs τs he hU _ hlenτ _ _ ih =>
      intro hp hargs w S A hS hw hok
      subst he
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst, LftVar.map_subst_ofOpt_fws] at hh ⊢
      obtain ⟨n, γs, U', αsT, k, c, τ, P, hαs, rfl, hU', hτk, hP, hck, hF⟩ :=
        hh.inv_adt
      cases hU.unique hU'
      have hαe := BC.LftVar.map_ofOpt_inj.mp hαs
      subst hαe
      obtain ⟨hn, H, hH, rfl⟩ := fieldTypesExists_getElem?_fws hτk
      simp only [List.length_append, List.length_cons] at hS
      have hcon := hD.consistent hU
      have hP' := hout P.length (by omega) (p := .covariant) (V := U_d) (F := H)
        (σ := U_d.substParamsExists n (αs.map (·.bind σ.lftVars)) (τs.map (BC.Ty.subst σ))
          γs)
        (σ' := U_d.substParamsExists n (αs.map (·.bind σ'.lftVars)) (τs.map (BC.Ty.subst σ'))
          γs)
        (by decide) (wfVariance_field_fws hD hU hn hH) (fun i hi hvar => by
          have hiτ : i < τs.length := hlenτ ▸ hi
          rw [substParamsExists_tyVars_fws hcon _ _ _ _ hi,
            substParamsExists_tyVars_fws hcon _ _ _ _ hi, List.getElem?_map, List.getElem?_map,
            List.getElem?_eq_getElem hiτ, Option.map_some, Option.map_some, Option.getD_some,
            Option.getD_some]
          have hvv : U_d.tyVarVariance i = U_d.typeVars[i].variance := by
            simp [BC.TypeDecl.tyVarVariance, List.getElem?_eq_getElem hi]
          exact (ih i hiτ (Variance.compose_ne_contra_fws hp (hvv ▸ hvar)) hargs).mono
            (by omega))
      refine (hP' c P A le_rfl hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs => hF _ _ _ _ (.adt hU ?_) hs
      simp only [BC.TypeDecl.fieldTypesExists, List.getElem?_map, hH, Option.map_some]
  | cons he _ ih =>
      intro hp hargs w S A hS hw hok
      subst he
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨γs, k, c, υ, P, rfl, hυk, hP, hck, hF⟩ := hh.inv_cons
      rw [List.getElem?_map] at hυk
      obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυk
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ₀
      simp only [List.length_append, List.length_cons] at hS
      exact (ih k hk hp hargs c P A (by omega) hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs => hF _ _ _ _ (.cons (by simp [List.getElem?_map, List.getElem?_eq_getElem hk])) hs
  | fnPtr he _ _ _ _ _ _ _ =>
      intro _ _ w S A _ hw _
      subst he
      obtain ⟨_, _, _, -, -, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh
      cases hh with
      | vField _ _ hty _ => cases hty
  | bot he =>
      intro _ _ w S A _ _ _
      subst he
      simp only [BC.Ty.subst]
      exact .of_bot _

/-- **The landing ⊥ transfers between two instantiations of a type** whose type arguments
    transfer it at the non-contravariant parameters (`WfVariance`: a landing walk only follows
    covariant positions). -/
theorem Value.instTransfer_fws (hD : D.WellFormed) (M : Nat) : Value.InstTransferAt D M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
      intro p V F σ σ' hp hF hargs
      exact instTransfer_step_fws hD M ih hF hp hargs

/-- The field types of a structure's only constructor, substituted. -/
private theorem fieldTypesExists_subst_nil_fws (hD : D.WellFormed) {T : String}
    {T_d : BC.TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat} (hex : T_d.ctorExists n = [])
    (αs : List (Option Lifetime)) {τs : List BC.Ty} (hlen : τs.length = T_d.typeVars.length)
    (θ : BC.Subst) (γs : List (Option Lifetime)) {k : Nat}
    (hk : k < (T_d.fieldTypes n αs τs).length) :
    (T_d.fieldTypesExists n (αs.map (·.bind θ.lftVars)) (τs.map (BC.Ty.subst θ)) γs)[k]? =
      some ((T_d.fieldTypes n αs τs)[k].subst θ) := by
  rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, ← fieldTypes_subst_fws hD hd n αs hlen θ,
    List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some]

/-- **A trans-free subtyping transfers the landing ⊥ under every instantiation**: `C ≤ P`
    gives `C.subst θ ⊳ P.subst θ` for every `θ`. By induction on the derivation, as
    `botPrefix_step`; a type variable is compared by Subtype-Refl only (no `SubstOk.var`);
    Subtype-Adt compares the instantiated fields by `Value.instTransfer_fws`; the Dead-Right
    rules are dead-borrow sites at the walk's start (m4: `Value.BotOrSiteAt.site`; the target's
    instance is still a borrow type). -/
theorem Value.botTransfer_subst_fws (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {C P : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α C P) (hwf : C.WellFormed D Δ) (θ : BC.Subst) :
    Value.BotTransfer D (C.subst θ) (P.subst θ) := by
  revert hwf
  induction h using BC.SubtypeTF.rec
    (motive_2 := fun _ v τ τ' _ => v ≠ .contravariant → τ.WellFormed D Δ →
      Value.BotTransfer D (τ.subst θ) (τ'.subst θ)) with
  | refl he =>
      intro hwf w S A hw _
      subst he
      exact .of_walk hw
  | literalValue hs _ | symbolicElim hs _ | symbolicSubtype hs _ _ _ | symbolicLeft hs _ _
  | shrBorrow hs _ _ _ | fnPtr hs _ _ =>
      intro hwf w S A hw _
      subst hs
      obtain ⟨_, _, _, -, -, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh
      cases hh with
      | vField _ _ hty _ => cases hty
  | @variants Γ Α v₀ v₁ T τs τs' V V' hs ho _ hsome hlen _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      rw [BC.Ty.subst_variants] at hh ⊢
      obtain ⟨n, γs, υs₁, k, c, υ, P, rfl, hn₁, hυk, hP, hck, hF⟩ :=
        hh.inv_variants
      obtain ⟨υs, hn, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hn₁
      obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp (hsome n (by simp [hn]))
      have hlenυ := hlen n υs υs' ⟨hn, hn'⟩
      rw [List.getElem?_map] at hυk
      obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυk
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ₀
      have hk' : k < υs'.length := hlenυ ▸ hk
      exact (ih n υs υs' ⟨hn, hn'⟩ k hk hk' ((BC.Ty.WellFormed.variants_inv hwf).2 n υs hn k hk)
        c P A hP (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs =>
          hF _ _ _ _ (.variants (BC.Variants.lookup_map_optMap_eq_some.mpr ⟨υs', hn', rfl⟩)
            (by simp [List.getElem?_map, List.getElem?_eq_getElem hk'])) hs
  | @variantsAdt Γ Α v₀ v₁ T T_d αs' τs τs' V hs ho hsub hd hex hlen _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      have hwt := BC.Subtype.wf_fwd hsub hD hwf
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      rw [BC.Ty.subst_variants] at hh
      simp only [BC.Ty.subst, LftVar.map_subst_ofOpt_fws]
      obtain ⟨n, γs, υs₁, k, c, υ, P, rfl, hn₁, hυk, hP, hck, hF⟩ :=
        hh.inv_variants
      obtain ⟨υs, hn, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hn₁
      rw [List.getElem?_map] at hυk
      obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυk
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ₀
      have hk' : k < (T_d.fieldTypes n αs' τs').length := hlen n υs hn ▸ hk
      obtain ⟨⟨T_dw, hdw, -, hlenw⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwt
      cases hd.unique hdw
      exact (ih n υs hn k hk hk' ((BC.Ty.WellFormed.variants_inv hwf).2 n υs hn k hk) c P A hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs =>
          hF _ _ _ _
            (.adt hd (fieldTypesExists_subst_nil_fws hD hd (hex n υs hn) αs' hlenw.symm θ _ hk'))
            hs
  | @variantsStruct Γ Α v₀ v₁ T T_d τs τs' υs' V hs ho _ hd hone _ hlen _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      rw [BC.Ty.subst_variants] at hh
      simp only [BC.Ty.subst]
      obtain ⟨n, γs, υs₁, k, c, υ, P, rfl, hn₁, hυk, hP, hck, hF⟩ :=
        hh.inv_variants
      obtain ⟨υs, hn, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hn₁
      have hn0 : n = 0 := by
        have := variants_lt_ctors_m637 hwf hd hn
        omega
      subst hn0
      rw [List.getElem?_map] at hυk
      obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυk
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ₀
      have hk' : k < υs'.length := hlen υs hn ▸ hk
      exact (ih υs hn k hk hk' ((BC.Ty.WellFormed.variants_inv hwf).2 0 υs hn k hk) c P A hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs =>
          hF _ _ _ _ (.cons (by simp [List.getElem?_map, List.getElem?_eq_getElem hk'])) hs
  | @variantsCons Γ Α v₀ v₁ T n₀ τs τs' υs' V hs ho _ hnone hlen _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      rw [BC.Ty.subst_variants] at hh
      simp only [BC.Ty.subst]
      obtain ⟨n, γs, υs₁, k, c, υ, P, rfl, hn₁, hυk, hP, hck, hF⟩ :=
        hh.inv_variants
      obtain ⟨υs, hn, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hn₁
      have hn0 : n = n₀ := by
        by_contra hne
        rw [hnone n hne] at hn
        cases hn
      subst hn0
      rw [List.getElem?_map] at hυk
      obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυk
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ₀
      have hk' : k < υs'.length := hlen υs hn ▸ hk
      exact (ih υs hn k hk hk' ((BC.Ty.WellFormed.variants_inv hwf).2 n υs hn k hk) c P A hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs =>
          hF _ _ _ _ (.cons (by simp [List.getElem?_map, List.getElem?_eq_getElem hk'])) hs
  | @consVariants Γ Α v₀ v₁ T n τs τs' υs υs' V' hs ho _ hn' hlenυ _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh
      rw [BC.Ty.subst_variants]
      obtain ⟨γs, k, c, υ, P, rfl, hυk, hP, hck, hF⟩ := hh.inv_cons
      rw [List.getElem?_map] at hυk
      obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυk
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ₀
      have hk' : k < υs'.length := hlenυ ▸ hk
      exact (ih k hk ((BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hk)) c P A hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs =>
          hF _ _ _ _ (.variants (BC.Variants.lookup_map_optMap_eq_some.mpr ⟨υs', hn', rfl⟩)
            (by simp [List.getElem?_map, List.getElem?_eq_getElem hk'])) hs
  | @adtVariants Γ Α v₀ v₁ T T_d αs τs τs' υs' V' hs ho _ hd hone hex hn' hlen _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst, LftVar.map_subst_ofOpt_fws] at hh
      rw [BC.Ty.subst_variants]
      obtain ⟨n, γs, T_d', αsT, k, c, τ, P, hαs, rfl, hd'', hτk, hP, hck, hF⟩ :=
        hh.inv_adt
      cases hd.unique hd''
      have hαe := BC.LftVar.map_ofOpt_inj.mp hαs
      subst hαe
      have hn : n = 0 := by have := (fieldTypesExists_getElem?_fws hτk).1; omega
      subst hn
      have hk : k < (T_d.fieldTypes 0 αs τs).length := by
        have := (List.getElem?_eq_some_iff.mp hτk).1
        simpa [BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.fieldTypes] using this
      obtain ⟨⟨T_dw, hdw, -, hlenw⟩, -, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwf
      cases hd.unique hdw
      rw [fieldTypesExists_subst_nil_fws hD hd hex αs hlenw.symm θ _ hk] at hτk
      cases hτk
      have hk' : k < υs'.length := hlen ▸ hk
      exact (ih k hk (BC.TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwf k hk) c P A hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs =>
          hF _ _ _ _ (.variants (BC.Variants.lookup_map_optMap_eq_some.mpr ⟨υs', hn', rfl⟩)
            (by simp [List.getElem?_map, List.getElem?_eq_getElem hk'])) hs
  | @ifThenElse Γ Α v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s hs ho _ _ ih₀ ih₁ =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨-, hwf₀, hwf₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hwf
      rcases hh.inv_ite with ⟨A₀, A₁, h₀, h₁⟩ | ⟨b, c, τi, τ', P, rfl, rfl, hP⟩
      · exact .tyIte (S₁ := []) .nil (.base rfl rfl) (ih₀ hwf₀ v' S' A₀ h₀ hok')
          (ih₁ hwf₁ v' S' A₁ h₁ hok')
      · have hokc := hok'.drop (read_child_fws (c := c) (e := .ifThenElse) rfl)
        have key : Value.BotOrSiteAt D c (if b then τ'₀.subst θ else τ'₁.subst θ) P := by
          cases b with
          | true => exact ih₀ hwf₀ c P A hP hokc
          | false => exact ih₁ hwf₁ c P A hP hokc
        exact key.descend rfl fun _ _ hs => .ite hs
  | mutBorrow hs ho _ _ _ _ _ ihc =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨_, _, _, _, _, c, P, rfl, rfl, hP⟩ := hh.inv_mutBorrow
      exact (ihc (BC.Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1 c P A hP (hok'.drop (read_child_fws rfl))).descend rfl
        fun _ _ hs => .mutBorrow hs
  | mutLoan hs ho _ _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh ⊢
      exact Value.BotOrSiteAt.chain hc ((ih (BC.Ty.WellFormed.mutLoan_iff.mp hwf).1 v' S' A hh.inv_mutLoan (hok.drop hc.read)).mutLoan _)
  | shrLoan hs ho _ _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh ⊢
      exact Value.BotOrSiteAt.chain hc ((ih (BC.Ty.WellFormed.shrLoan_iff.mp hwf).1 v' S' A hh.inv_shrLoan (hok.drop hc.read)).shrLoan _)
  | resLoan hs ho _ _ _ _ _ _ _ _ ihf =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      rcases hh.inv_resLoan with ⟨hnh, hP⟩ | hl
      · exact (ihf (BC.Ty.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1 v' S' A hP hok').tyResLoan hnh
      · exact absurd hl (hok'.notLive (S₀ := []) rfl (.base rfl rfl))
  | resBorrow hs ho _ _ _ _ _ ihp _ =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨_, _, _, _, _, c, P, rfl, rfl, hP⟩ := hh.inv_resBorrow
      exact (ihp (BC.Ty.WellFormed.resBorrow_iff.mp hwf).2.1 c P A hP (hok'.drop (read_child_fws rfl))).descend rfl
        fun _ _ hs => .resBorrow rfl hs
  | @resLoanLeft Γ Α v₀ v₁ α β τ_p τ_c τ_f e hs _ _ _ _ _ _ _ ih =>
      intro hwf w S A hw hok
      subst hs
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hwm : (BC.Ty.mutLoan (↑β) τ_f).WellFormed D Δ :=
        BC.Ty.WellFormed.mutLoan_iff.mpr ⟨(BC.Ty.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1,
          by simp⟩
      simp only [BC.Ty.subst] at hh
      rcases hh.inv_resLoan with ⟨-, hP⟩ | hl
      · exact ih hwm w _ A (by simp only [BC.Ty.subst]; exact hc.wrap (.tyMutLoan rfl hP)) hok
      · exact absurd hl (hok.notLive (S' := S') rfl hc.read)
  | @resBorrowLeft Γ Α v₀ v₁ α β τ_p τ_f hs _ _ ih =>
      intro hwf w S A hw hok
      subst hs
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      obtain ⟨hcp, hwp, hwf', -, hβ⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwf
      have hwm : (BC.Ty.mutBorrow (↑β) τ_f τ_p).WellFormed D Δ :=
        BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcp.symm, hwf', hwp, hβ⟩
      simp only [BC.Ty.subst] at hh
      obtain ⟨_, _, _, _, _, c, P, rfl, rfl, hP⟩ := hh.inv_resBorrow
      exact ih hwm w _ A (by simp only [BC.Ty.subst]; exact hc.wrap (.mutBorrow hP)) hok
  | resLoanRight ho _ _ _ _ _ _ ih =>
      intro hwf w S A hw hok
      subst ho
      have h' := ih hwf w S A hw hok
      simp only [BC.Ty.subst] at h' ⊢
      exact h'.resLoan hok
  | resBorrowRight ho _ _ ih =>
      intro hwf w S A hw hok
      subst ho
      have h' := ih hwf w S A hw hok
      simp only [BC.Ty.subst] at h' ⊢
      exact h'.resBorrow
  | shrLoanSubsumed hs ho _ _ _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh
      exact ih (BC.Ty.WellFormed.shrLoan_iff.mp hwf).1 w _ A (hc.wrap hh.inv_shrLoan) hok
  | box hs ho _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨c, P, rfl, rfl, hP⟩ := hh.inv_box
      exact (ih (BC.Ty.WellFormed.box_iff.mp hwf) c P A hP (hok'.drop (read_child_fws rfl))).descend
        rfl fun _ _ hs => .box hs
  | tuple hs ho hlen _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨ws, i, c, τ, P, rfl, rfl, hwi, hτi, hP⟩ := hh.inv_tuple
      rw [List.getElem?_map] at hτi
      obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hτi
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hτ₀
      have hi' : i < _ := hlen ▸ hi
      exact (ih i hi (BC.Ty.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hi)) c P A hP
        (hok'.drop (read_child_fws (by simpa [Value.childAt] using hwi)))).descend
        (by simpa [Value.childAt] using hwi) fun _ _ hs => .tuple hwi (by simp [List.getElem?_map, List.getElem?_eq_getElem hi']) hs
  | bot _ ho _ _ _ =>
      intro hwf w S A _ _
      subst ho
      simp only [BC.Ty.subst]
      exact .of_bot _
  | mutBorrowDeadRight ho _ _ _ _ =>
      intro hwf w S A _ _
      subst ho
      simp only [BC.Ty.subst]
      exact .of_site (.inl ⟨_, _, _, rfl⟩)
  | shrBorrowDeadRight ho _ _ _ =>
      intro hwf w S A _ _
      subst ho
      simp only [BC.Ty.subst]
      exact .of_site (.inr (.inl ⟨_, _, rfl⟩))
  | mutLoanDeadLeft hs ho _ _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh
      exact ih (BC.Ty.WellFormed.mutLoan_iff.mp hwf).1 w _ A (hc.wrap hh.inv_mutLoan) hok
  | shrLoanDeadLeft hs ho _ _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      simp only [BC.Ty.subst] at hh
      exact ih (BC.Ty.WellFormed.shrLoan_iff.mp hwf).1 w _ A (hc.wrap hh.inv_shrLoan) hok
  | mutLoanRightForget hs ho _ _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      have h' := ih hwf w S A hw hok
      simp only [BC.Ty.subst]
      exact h'.mutLoan _
  | mutLoanRight hs ho _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      have h' := ih hwf w S A hw hok
      simp only [BC.Ty.subst]
      exact h'.mutLoan _
  | shrLoanRight hs ho _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      have h' := ih hwf w S A hw hok
      simp only [BC.Ty.subst]
      exact h'.shrLoan _
  | @adt Γ Α v₀ v₁ T T_d αs αs' τs τs' hs ho hd _ _ hlenτ _ _ _ _ ihτ =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst, LftVar.map_subst_ofOpt_fws] at hh ⊢
      obtain ⟨n, γs, T_d', αsT, k, c, τ, P, hαs, rfl, hd'', hτk, hP, hck, hF⟩ :=
        hh.inv_adt
      cases hd.unique hd''
      have hαe := BC.LftVar.map_ofOpt_inj.mp hαs
      subst hαe
      obtain ⟨hn, H, hH, rfl⟩ := fieldTypesExists_getElem?_fws hτk
      have hcon := hD.consistent hd
      have hP' := Value.instTransfer_fws hD P.length (p := .covariant) (V := T_d) (F := H)
        (σ := T_d.substParamsExists n (αs.map (·.bind θ.lftVars)) (τs.map (BC.Ty.subst θ))
          γs)
        (σ' := T_d.substParamsExists n (αs'.map (·.bind θ.lftVars)) (τs'.map (BC.Ty.subst θ))
          γs)
        (by decide) (wfVariance_field_fws hD hd hn hH) (fun i hi hvar => by
          rw [substParamsExists_tyVars_fws hcon _ _ _ _ hi,
            substParamsExists_tyVars_fws hcon _ _ _ _ hi, List.getElem?_map, List.getElem?_map]
          by_cases hiτ : i < τs.length
          · have hiτ' : i < τs'.length := hlenτ ▸ hiτ
            rw [List.getElem?_eq_getElem hiτ, List.getElem?_eq_getElem hiτ', Option.map_some,
              Option.map_some, Option.getD_some, Option.getD_some]
            have hvv : T_d.tyVarVariance i = T_d.typeVars[i].variance := by
              simp [BC.TypeDecl.tyVarVariance, List.getElem?_eq_getElem hi]
            exact fun w S A _ hw hok => ihτ i hiτ (hvv ▸ hvar)
              ((BC.Ty.WellFormed.adt_iff.mp hwf).2.1 _ (List.getElem_mem hiτ)) w S A hw hok
          · have hiτ' : ¬ i < τs'.length := hlenτ ▸ hiτ
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
            exact fun w S A _ hw _ => .of_walk hw)
      refine (hP' c P A le_rfl hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs => hF _ _ _ _ (.adt hd ?_) hs
      simp only [BC.TypeDecl.fieldTypesExists, List.getElem?_map, hH, Option.map_some]
  | cons hs ho _ _ hlenυ _ _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst] at hh ⊢
      obtain ⟨γs, k, c, υ, P, rfl, hυk, hP, hck, hF⟩ := hh.inv_cons
      rw [List.getElem?_map] at hυk
      obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυk
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ₀
      have hk' : k < _ := hlenυ ▸ hk
      exact (ih k hk ((BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hk)) c P A hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs => hF _ _ _ _ (.cons (by simp [List.getElem?_map, List.getElem?_eq_getElem hk'])) hs
  | @consAdt Γ Α v₀ v₁ T T_d n αs' τs τs' υs τf hlen' hs ho hd _ _ _ _ _ hex hτf hlenυ _ ih =>
      intro hwf w S A hw hok
      subst hs ho hτf
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst, LftVar.map_subst_ofOpt_fws] at hh ⊢
      obtain ⟨γs, k, c, υ, P, rfl, hυk, hP, hck, hF⟩ := hh.inv_cons
      rw [List.getElem?_map] at hυk
      obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hυk
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ₀
      have hk' : k < _ := hlenυ ▸ hk
      exact (ih k hk ((BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hk)) c P A hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs => hF _ _ _ _ (.adt hd (fieldTypesExists_subst_nil_fws hD hd hex αs' hlen' θ _ hk')) hs
  | @adtStruct Γ Α v₀ v₁ T T_d αs τs τs' υs τf hlen' hs ho hd _ hone hex hlenτ _ hτf hlen _ _ _
      ih =>
      intro hwf w S A hw hok
      subst hs ho hτf
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst, LftVar.map_subst_ofOpt_fws] at hh ⊢
      obtain ⟨n, γs, T_d', αsT, k, c, τ, P, hαs, rfl, hd'', hτk, hP, hck, hF⟩ :=
        hh.inv_adt
      cases hd.unique hd''
      have hαe := BC.LftVar.map_ofOpt_inj.mp hαs
      subst hαe
      have hn : n = 0 := by have := (fieldTypesExists_getElem?_fws hτk).1; omega
      subst hn
      have hk : k < (T_d.fieldTypes 0 αs τs).length := by
        have := (List.getElem?_eq_some_iff.mp hτk).1
        simpa [BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.fieldTypes] using this
      rw [fieldTypesExists_subst_nil_fws hD hd hex αs (hlenτ.trans hlen') θ _ hk] at hτk
      cases hτk
      have hk' : k < υs.length := hlen ▸ hk
      exact (ih k hk (BC.TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwf k hk) c P A hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs => hF _ _ _ _ (.cons (by simp [List.getElem?_map, List.getElem?_eq_getElem hk'])) hs
  | @adtStructAdt Γ Α v₀ v₁ T T_d αs αs' τs τs' hlen' hs ho hd hone hex _ _ hlenτ _ _ _ _ ih =>
      intro hwf w S A hw hok
      subst hs ho
      obtain ⟨S₀, v', S', rfl, hc, hh⟩ := hw.peel
      have hok' := hok.drop hc.read
      refine Value.BotOrSiteAt.chain hc ?_
      simp only [BC.Ty.subst, LftVar.map_subst_ofOpt_fws] at hh ⊢
      obtain ⟨n, γs, T_d', αsT, k, c, τ, P, hαs, rfl, hd'', hτk, hP, hck, hF⟩ :=
        hh.inv_adt
      cases hd.unique hd''
      have hαe := BC.LftVar.map_ofOpt_inj.mp hαs
      subst hαe
      have hn : n = 0 := by have := (fieldTypesExists_getElem?_fws hτk).1; omega
      subst hn
      have hk : k < (T_d.fieldTypes 0 αs τs).length := by
        have := (List.getElem?_eq_some_iff.mp hτk).1
        simpa [BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.fieldTypes] using this
      have hk' : k < (T_d.fieldTypes 0 αs' τs').length := by
        simpa [BC.TypeDecl.fieldTypes] using hk
      rw [fieldTypesExists_subst_nil_fws hD hd hex αs (hlenτ.trans hlen') θ _ hk] at hτk
      cases hτk
      exact (ih k hk (BC.TypeDecl.fieldTypes_wellFormed (n := 0) hD hd hwf k hk) c P A hP
        (hok'.drop (read_child_fws hck))).descend
        hck fun _ _ hs => hF _ _ _ _ (.adt hd (fieldTypesExists_subst_nil_fws hD hd hex αs' hlen' θ _ hk')) hs
  | covariant _ ih => exact ih ‹_›
  | contravariant _ _ => exact absurd rfl ‹BC.Variance.contravariant ≠ _›
  | invariant _ _ ih _ => exact ih ‹_›

/-! ### The walk split -/

private theorem findIdx?_nodup_gen_fws {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {j : Nat} (hj : j < xs.length) : xs.findIdx? (fun b => decide (b = xs[j])) = some j := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hj, by simp, fun i hij => ?_⟩
  simp only [decide_eq_true_eq]
  intro h
  have := (hnd.getElem_inj_iff (hi := by omega) (hj := hj)).mp h
  omega

/-- Proof-only: `θ`, with the lifetimes `es` mapped to `γs` (positionally). -/
def Subst.extend_fws (θ : BC.Subst) (es : List Lifetime) (γs : List (Option Lifetime)) :
    BC.Subst where
  lftVars α :=
    match es.findIdx? (fun e => decide (e = α)) with
    | some l => (γs[l]?).getD none
    | none => θ.lftVars α
  tyVars := θ.tyVars

theorem Subst.extend_lftVars_of_not_mem_fws (θ : BC.Subst) {es : List Lifetime}
    (γs : List (Option Lifetime)) {α : Lifetime} (h : α ∉ es) :
    (Subst.extend_fws θ es γs).lftVars α = θ.lftVars α := by
  have hnone : es.findIdx? (fun e => decide (e = α)) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro e he
    simp only [decide_eq_false_iff_not]
    rintro rfl
    exact h he
  simp only [Subst.extend_fws, hnone]

theorem Subst.extend_lftVars_getElem_fws (θ : BC.Subst) {es : List Lifetime}
    (γs : List (Option Lifetime)) (hnd : es.Nodup) {l : Nat} (hl : l < es.length) :
    (Subst.extend_fws θ es γs).lftVars es[l] = (γs[l]?).getD none := by
  simp only [Subst.extend_fws, findIdx?_nodup_gen_fws hnd hl]

/-- **A field of a folded instance is a substitution of a declared-level field**: the field of
    `U` at the arguments `βs`/`Gs` (declared level) and the fresh existentials `es`, substituted by
    `θ` extended at `es ↦ γs`, is the field at the arguments `βs[θ]`/`Gs[θ]` and the existentials
    `γs`. -/
theorem adtField_subst_fws (hD : D.WellFormed) {U : String} {U_d : BC.TypeDecl}
    (hd : D.HasTypeDecl U U_d) {βs : List (Option BC.LftVar)} {Gs : List BC.Ty} {θ : BC.Subst}
    {αsT : List (Option Lifetime)} (hβ : βs.map (BC.LftVar.subst θ) = αsT.map BC.LftVar.ofOpt)
    (hlenG : U_d.typeVars.length = Gs.length) {es : List Lifetime}
    {γs : List (Option Lifetime)} {X : Finset Lifetime} (hfr : BC.Fresh γs.length es X)
    (hX : ∀ x ∈ βs, BC.LftVar.freeLifetimes x ⊆ X) (hXG : ∀ G ∈ Gs, G.fullLifetimes ⊆ X)
    {n k : Nat} {H : BC.Ty} (hH : (U_d.ctor n).types[k]? = some H) :
    (H.subst (U_d.substParamsExists n (βs.map BC.LftVar.toFree?) Gs (es.map some))).subst
        (Subst.extend_fws θ es γs) =
      H.subst (U_d.substParamsExists n αsT (Gs.map (BC.Ty.subst θ)) γs) := by
  obtain ⟨hlen, hnd, hdisj⟩ := hfr
  have hnotin : ∀ x ∈ X, x ∉ es := by
    intro x hx hes
    have : x ∈ es.toFinset ∩ X := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hes, hx⟩
    rw [hdisj] at this
    simp at this
  have hn : n < U_d.constructors.length := by
    by_contra hn
    have hempty : U_d.ctor n = ⟨none, [], []⟩ := by
      simp only [BC.TypeDecl.ctor,
        List.getElem?_eq_none (show U_d.constructors.length ≤ n by omega), Option.getD_none]
    simp [hempty, BC.Constructor.types] at hH
  have hvars := ((hD.consistent hd).1 _ (BC.TypeDecl.ctor_mem hn) H
    (List.mem_of_getElem? hH)).2
  rw [BC.Ty.subst_comp_fws]
  refine BC.Ty.subst_congr_fws H _ _ (fun α _ => ?_) (fun a ha => ?_)
  · simp only [BC.Subst.comp_fws, BC.TypeDecl.substParamsExists, BC.Subst.ofParams]
    cases (U_d.lifetimes.map BC.LftBinder.name ++ U_d.ctorExists n).findIdx?
        (fun β => decide (β = α)) with
    | none => rfl
    | some i =>
        dsimp only
        by_cases hi : i < U_d.lifetimes.length
        · rw [List.getElem?_append_left (by simpa using hi),
            List.getElem?_append_left (by simpa using hi), List.getElem?_mapIdx,
            List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Option.map_some,
            Option.map_some, Option.getD_some, Option.getD_some, List.getElem?_map]
          have hβi := congrArg (·[i]?) hβ
          simp only [List.getElem?_map] at hβi
          cases hb : βs[i]? with
          | none =>
              rw [hb, Option.map_none] at hβi
              rw [(Option.map_eq_none_iff.mp hβi.symm)]
              rfl
          | some b =>
              rw [hb, Option.map_some] at hβi
              obtain ⟨a', ha', hab⟩ := Option.map_eq_some_iff.mp hβi.symm
              rw [ha', Option.map_some, Option.getD_some, Option.getD_some]
              rcases b with _ | ⟨x⟩ | bb
              · cases a' with
                | none => rfl
                | some _ => cases hab
              · have hxX : x ∈ X := hX _ (List.mem_of_getElem? hb)
                  (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
                simp only [BC.LftVar.toFree?, Option.bind_some,
                  Subst.extend_lftVars_of_not_mem_fws θ γs (hnotin x hxX)]
                simp only [BC.LftVar.subst] at hab
                cases a' with
                | none => cases h : θ.lftVars x with
                  | none => rfl
                  | some _ => rw [h] at hab; cases hab
                | some a'' => cases h : θ.lftVars x with
                  | none => rw [h] at hab; cases hab
                  | some y =>
                      rw [h] at hab
                      simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.injEq,
                        BC.LftVar.free.injEq] at hab
                      rw [hab]
              · cases a' with
                | none => cases hab
                | some _ => cases hab
        · have hi' : U_d.lifetimes.length ≤ i := by omega
          rw [List.getElem?_append_right (by simpa using hi'),
            List.getElem?_append_right (by simpa using hi'), List.length_mapIdx,
            List.length_mapIdx, List.getElem?_map]
          by_cases hl : i - U_d.lifetimes.length < es.length
          · rw [List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some,
              Option.bind_some, Subst.extend_lftVars_getElem_fws θ γs hnd hl]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
            rfl
  · have ha' := hvars ha
    simp only [BC.TypeDecl.boundTypeVars, List.mem_toFinset] at ha'
    have hsome : ((U_d.typeVars.map BC.TyVarBinder.name).findIdx?
        (fun b => decide (b = a))).isSome := by
      rw [List.findIdx?_isSome, List.any_eq_true]
      exact ⟨a, ha', by simp⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
    have hjlt : j < Gs.length := by
      have := (List.findIdx?_eq_some_iff_getElem.mp hj).1
      simp only [List.length_map] at this
      omega
    simp only [BC.Subst.comp_fws, BC.TypeDecl.substParamsExists, BC.Subst.ofParams, hj,
      List.getElem?_map, List.getElem?_eq_getElem hjlt, Option.map_some, Option.getD_some]
    refine BC.Ty.subst_congr_fws _ _ _ (fun α hα => ?_) (fun _ _ => rfl)
    exact Subst.extend_lftVars_of_not_mem_fws θ γs
      (hnotin α (hXG _ (List.getElem_mem hjlt) hα))

namespace SubstInv_fws

variable {F : BC.Ty} {θ : BC.Subst}

theorem ite {s : BC.SymbolicId} {τ₀ τ₁ : BC.Ty} (h : F.subst θ = .ifThenElse s τ₀ τ₁) :
    (∃ a, F = .var a) ∨ ∃ F₀ F₁, F = .ifThenElse s F₀ F₁ ∧ F₀.subst θ = τ₀ ∧ F₁.subst θ = τ₁ := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | ifThenElse s' F₀ F₁ =>
      simp only [BC.Ty.subst, BC.Ty.ifThenElse.injEq] at h
      obtain ⟨rfl, h₀, h₁⟩ := h
      exact .inr ⟨F₀, F₁, rfl, h₀, h₁⟩
  | _ => simp [BC.Ty.subst] at h

theorem mutLoan {α : Option BC.LftVar} {τ : BC.Ty} (h : F.subst θ = .mutLoan α τ) :
    (∃ a, F = .var a) ∨ ∃ α' F', F = .mutLoan α' F' ∧ F'.subst θ = τ := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | mutLoan α' F' =>
      simp only [BC.Ty.subst, BC.Ty.mutLoan.injEq] at h
      exact .inr ⟨α', F', rfl, h.2⟩
  | _ => simp [BC.Ty.subst] at h

theorem shrLoan {α : Option BC.LftVar} {τ : BC.Ty} (h : F.subst θ = .shrLoan α τ) :
    (∃ a, F = .var a) ∨ ∃ α' F', F = .shrLoan α' F' ∧ F'.subst θ = τ := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | shrLoan α' F' =>
      simp only [BC.Ty.subst, BC.Ty.shrLoan.injEq] at h
      exact .inr ⟨α', F', rfl, h.2⟩
  | _ => simp [BC.Ty.subst] at h

theorem resLoan {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Ty}
    (h : F.subst θ = .resLoan α τ_p τ_c β τ_f) :
    (∃ a, F = .var a) ∨ ∃ α' p c β' f, F = .resLoan α' p c β' f ∧ p.subst θ = τ_p ∧
      c.subst θ = τ_c ∧ f.subst θ = τ_f := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | resLoan α' p c β' f =>
      simp only [BC.Ty.subst, BC.Ty.resLoan.injEq] at h
      exact .inr ⟨α', p, c, β', f, rfl, h.2.1, h.2.2.1, h.2.2.2.2⟩
  | _ => simp [BC.Ty.subst] at h

theorem box {τ : BC.Ty} (h : F.subst θ = .box τ) :
    (∃ a, F = .var a) ∨ ∃ F', F = .box F' ∧ F'.subst θ = τ := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | box F' =>
      simp only [BC.Ty.subst, BC.Ty.box.injEq] at h
      exact .inr ⟨F', rfl, h⟩
  | _ => simp [BC.Ty.subst] at h

theorem mutBorrow {β : Option BC.LftVar} {τ_p τ_c : BC.Ty} (h : F.subst θ = .mutBorrow β τ_p τ_c) :
    (∃ a, F = .var a) ∨ ∃ β' p c, F = .mutBorrow β' p c ∧ p.subst θ = τ_p ∧ c.subst θ = τ_c := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | mutBorrow β' p c =>
      simp only [BC.Ty.subst, BC.Ty.mutBorrow.injEq] at h
      exact .inr ⟨β', p, c, rfl, h.2.1, h.2.2⟩
  | _ => simp [BC.Ty.subst] at h

theorem resBorrow {α β : Option BC.LftVar} {τ_p τ_f : BC.Ty}
    (h : F.subst θ = .resBorrow α τ_p β τ_f) :
    (∃ a, F = .var a) ∨ ∃ α' p β' f, F = .resBorrow α' p β' f ∧ p.subst θ = τ_p ∧
      f.subst θ = τ_f := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | resBorrow α' p β' f =>
      simp only [BC.Ty.subst, BC.Ty.resBorrow.injEq] at h
      exact .inr ⟨α', p, β', f, rfl, h.2.1, h.2.2.2⟩
  | _ => simp [BC.Ty.subst] at h

theorem tuple {τs : List BC.Ty} (h : F.subst θ = .tuple τs) :
    (∃ a, F = .var a) ∨ ∃ Fs, F = .tuple Fs ∧ Fs.map (BC.Ty.subst θ) = τs := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | tuple Fs =>
      simp only [BC.Ty.subst, BC.Ty.tuple.injEq] at h
      exact .inr ⟨Fs, rfl, h⟩
  | _ => simp [BC.Ty.subst] at h

theorem cons {T : String} {n : Nat} {τs υs : List BC.Ty} (h : F.subst θ = .cons T n τs υs) :
    (∃ a, F = .var a) ∨ ∃ Gs Fs, F = .cons T n Gs Fs ∧ Fs.map (BC.Ty.subst θ) = υs := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | cons T' n' Gs Fs =>
      simp only [BC.Ty.subst, BC.Ty.cons.injEq] at h
      obtain ⟨rfl, rfl, -, h⟩ := h
      exact .inr ⟨Gs, Fs, rfl, h⟩
  | _ => simp [BC.Ty.subst] at h

theorem adt {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Ty}
    (h : F.subst θ = .adt T αs τs) :
    (∃ a, F = .var a) ∨ ∃ βs Gs, F = .adt T βs Gs ∧ βs.map (BC.LftVar.subst θ) = αs ∧
      Gs.map (BC.Ty.subst θ) = τs := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | adt T' βs Gs =>
      simp only [BC.Ty.subst, BC.Ty.adt.injEq] at h
      obtain ⟨rfl, h₁, h₂⟩ := h
      exact .inr ⟨βs, Gs, rfl, h₁, h₂⟩
  | _ => simp [BC.Ty.subst] at h

theorem variants {T : String} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (h : F.subst θ = .variants T τs V) :
    (∃ a, F = .var a) ∨ ∃ Gs W, F = .variants T Gs W ∧
      W.map (Option.map (List.map (BC.Ty.subst θ))) = V := by
  cases F with
  | var a => exact .inl ⟨a, rfl⟩
  | variants T' Gs W =>
      rw [BC.Ty.subst_variants, BC.Ty.variants.injEq] at h
      obtain ⟨rfl, -, h⟩ := h
      exact .inr ⟨Gs, W, rfl, h⟩
  | _ => simp [BC.Ty.subst] at h

end SubstInv_fws

/-- Proof-only: the walk from `v` at `x` along `R` to `T'` enters a forget-selected argument
    `τs[j]` of `T_d` at `R₀` and continues in it (the second disjunct of
    `Value.FieldWalkSplit`). -/
def Value.RootSplit_fws (D : BC.DeclCtx) (T_d : BC.TypeDecl) (τs : List BC.Ty) (v : Value)
    (x : BC.Ty) (R : PathElems) (T' : BC.Ty) : Prop :=
  ∃ (j : Nat) (σ : BC.Ty) (R₀ R₁ : PathElems) (v₀ : Value), τs[j]? = some σ ∧
    T_d.varIsForget j = true ∧ R = R₀ ++ R₁ ∧ Value.WalkReach D v x R₀ σ ∧
    Read v R₀ v₀ ∧ Value.WalkReach D v₀ σ R₁ T'

theorem Value.RootSplit_fws.lift {T_d : BC.TypeDecl} {τs : List BC.Ty} {v w : Value}
    {x y : BC.Ty} {R pre : PathElems} {T' : BC.Ty}
    (h : Value.RootSplit_fws D T_d τs w y R T')
    (hstep : ∀ R₀ σ, Value.WalkReach D w y R₀ σ → Value.WalkReach D v x (pre ++ R₀) σ)
    (hread : ∀ R₀ v₀, Read w R₀ v₀ → Read v (pre ++ R₀) v₀) :
    Value.RootSplit_fws D T_d τs v x (pre ++ R) T' := by
  obtain ⟨j, σ, R₀, R₁, v₀, h1, h2, rfl, h3, h4, h5⟩ := h
  exact ⟨j, σ, pre ++ R₀, R₁, v₀, h1, h2, by simp, hstep _ _ h3, hread _ _ h4, h5⟩

/-- A walk reaching a type variable of the declared structure enters a forget-selected
    argument (A-K11 E2: a forgettable declared type reaches a variable only at `TyVarForget`). -/
private theorem rootSplit_var_fws {T_d : BC.TypeDecl} {τs : List BC.Ty}
    (hlen : τs.length = T_d.typeVars.length) {θ : BC.Subst}
    (hroot : ∀ j (hj : j < T_d.typeVars.length),
      θ.tyVars T_d.typeVars[j].name = (τs[j]?).getD (.var T_d.typeVars[j].name))
    {a : String} (hf : BC.TyVarForget T_d.tyVarCtx a) {v : Value} {x : BC.Ty} {R : PathElems}
    {T' : BC.Ty} (hx : (BC.Ty.var a).subst θ = x) (hw : Value.WalkReach D v x R T') :
    Value.RootSplit_fws D T_d τs v x R T' := by
  simp only [BC.TyVarForget, BC.TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hf
  obtain ⟨i, hi, hvi, heq⟩ := hf
  injection heq with hname
  subst hname
  have hiτ : i < τs.length := hlen ▸ hi
  simp only [BC.Ty.subst, hroot i hi, List.getElem?_eq_getElem hiτ, Option.getD_some] at hx
  subst hx
  exact ⟨i, τs[i], [], R, v, List.getElem?_eq_getElem hiτ, hvi, rfl, .nil, .base rfl rfl, hw⟩

/-- **The walk split** (r57 step 3): a walk along `F.subst θ` — `F` a forgettable, well-formed
    type over the parameters of `T_r` (the declared structure, nested fields composed), `θ`
    instantiating the parameters of `T_r` by `τsR` — reaching a borrow type `&β mut (P | C)` (or
    the reserved form) either reaches it inside the declared structure, where the declared
    `C_F ≤ P_F` (ForgetHead, decl WF) transfers ⊥ under `θ` (`Value.botTransfer_subst_fws`), or
    first enters a forget-selected argument `τsR[j]`. A nested folded field is the declared-level
    composed field instantiated at fresh existentials, `θ` extended there
    (`adtField_subst_fws`). -/
theorem Value.walkSplit_fws (hD : D.WellFormed)
    {T_r : BC.TypeDecl} {τsR : List BC.Ty} (hlen : τsR.length = T_r.typeVars.length)
    {Γn : BC.LftCtx} {β : Option BC.LftVar} {P C : BC.Ty} {v : Value} {x : BC.Ty}
    {R : PathElems} {T' : BC.Ty} (hw : Value.WalkReach D v x R T') :
    (T' = .mutBorrow β P C ∨ ∃ α', T' = .resBorrow α' C β P) →
    ∀ {F : BC.Ty} {θ : BC.Subst} {Α : BC.LftSet} {i : Bool},
      (∀ j (hj : j < T_r.typeVars.length),
        θ.tyVars T_r.typeVars[j].name = (τsR[j]?).getD (.var T_r.typeVars[j].name)) →
      F.subst θ = x → F.WellFormed D T_r.tyVarCtx → BC.Forgettable D T_r.tyVarCtx Γn Α i F →
      Value.BotTransfer D C P ∨ Value.RootSplit_fws D T_r τsR v x R T' := by
  induction hw with
  | nil =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases hT with rfl | ⟨α', rfl⟩
      · rcases SubstInv_fws.mutBorrow hx with ⟨a, rfl⟩ | ⟨β', p, c, rfl, rfl, rfl⟩
        · simp only [BC.ForgetHead] at hh
          exact .inr (rootSplit_var_fws hlen hroot hh hx .nil)
        · simp only [BC.ForgetHead] at hh
          obtain ⟨-, -, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwf
          exact .inl (Value.botTransfer_subst_fws hD (BC.Subtype.toTransFree hD hwc hh.1)
            hwc θ)
      · rcases SubstInv_fws.resBorrow hx with ⟨a, rfl⟩ | ⟨α'', p, β', f, rfl, rfl, rfl⟩
        · simp only [BC.ForgetHead] at hh
          exact .inr (rootSplit_var_fws hlen hroot hh hx .nil)
        · simp only [BC.ForgetHead] at hh
          obtain ⟨-, hwp, -, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwf
          exact .inl (Value.botTransfer_subst_fws hD (BC.Subtype.toTransFree hD hwp hh.1)
            hwp θ)
  | tyIte b h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.ite hx with ⟨a, rfl⟩ | ⟨F₀, F₁, rfl, rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.tyIte b h))
      · simp only [BC.ForgetHead] at hh
        obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hwf
        cases b with
        | true =>
            exact (ih hT hroot rfl hw₀ hh.1).imp_right fun hr =>
              hr.lift (pre := []) (fun _ _ hw' => .tyIte true hw') (fun _ _ hr' => hr')
        | false =>
            exact (ih hT hroot rfl hw₁ hh.2).imp_right fun hr =>
              hr.lift (pre := []) (fun _ _ hw' => .tyIte false hw') (fun _ _ hr' => hr')
  | tyMutLoan h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.mutLoan hx with ⟨a, rfl⟩ | ⟨α', F', rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.tyMutLoan h))
      · simp only [BC.ForgetHead] at hh
        exact (ih hT hroot rfl (BC.Ty.WellFormed.mutLoan_iff.mp hwf).1 hh.2.1).imp_right
          fun hr => hr.lift (pre := []) (fun _ _ hw' => .tyMutLoan hw') (fun _ _ hr' => hr')
  | tyShrLoan h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.shrLoan hx with ⟨a, rfl⟩ | ⟨α', F', rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.tyShrLoan h))
      · simp only [BC.ForgetHead] at hh
        exact (ih hT hroot rfl (BC.Ty.WellFormed.shrLoan_iff.mp hwf).1 hh.2.1).imp_right
          fun hr => hr.lift (pre := []) (fun _ _ hw' => .tyShrLoan hw') (fun _ _ hr' => hr')
  | tyResLoan hnh h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.resLoan hx with ⟨a, rfl⟩ | ⟨α', p, c, β', f, rfl, rfl, rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.tyResLoan hnh h))
      · simp only [BC.ForgetHead] at hh
        exact (ih hT hroot rfl (BC.Ty.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1
          hh.2.2.1).imp_right fun hr =>
            hr.lift (pre := []) (fun _ _ hw' => .tyResLoan hnh hw') (fun _ _ hr' => hr')
  | resLoanCur h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.resLoan hx with ⟨a, rfl⟩ | ⟨α', p, c, β', f, rfl, rfl, rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.resLoanCur h))
      · simp only [BC.ForgetHead] at hh
        exact (ih hT hroot rfl (BC.Ty.WellFormed.resLoan_iff.mp hwf).2.2.2.1
          hh.1.2).imp_right fun hr =>
            hr.lift (pre := [.loan]) (fun _ _ hw' => .resLoanCur hw')
              (fun _ _ hr' => Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr'⟩)
  | @ite s b w τi τ' τ₀ τ₁ u P h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.ite hx with ⟨a, rfl⟩ | ⟨F₀, F₁, rfl, rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.ite h))
      · simp only [BC.ForgetHead] at hh
        obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hwf
        cases b with
        | true =>
            exact (ih hT hroot rfl hw₀ hh.1).imp_right fun hr =>
              hr.lift (pre := [.ifThenElse]) (fun _ _ hw' => .ite hw')
                (fun _ _ hr' => Read.cons_iff.mpr ⟨_, rfl, hr'⟩)
        | false =>
            exact (ih hT hroot rfl hw₁ hh.2).imp_right fun hr =>
              hr.lift (pre := [.ifThenElse]) (fun _ _ hw' => .ite hw')
                (fun _ _ hr' => Read.cons_iff.mpr ⟨_, rfl, hr'⟩)
  | vIte h ih =>
      intro hT F θ Α i hroot hx hwf hf
      exact (ih hT hroot hx hwf hf).imp_right fun hr =>
        hr.lift (pre := [.ifThenElse]) (fun _ _ hw' => .vIte hw')
          (fun _ _ hr' => Read.cons_iff.mpr ⟨_, rfl, hr'⟩)
  | vLoan hc hnl h ih =>
      intro hT F θ Α i hroot hx hwf hf
      exact (ih hT hroot hx hwf hf).imp_right fun hr =>
        hr.lift (pre := [.loan]) (fun _ _ hw' => .vLoan hc hnl hw')
          (fun _ _ hr' => Read.cons_iff.mpr ⟨_, hc, hr'⟩)
  | box h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.box hx with ⟨a, rfl⟩ | ⟨F', rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.box h))
      · simp only [BC.ForgetHead] at hh
        exact (ih hT hroot rfl (BC.Ty.WellFormed.box_iff.mp hwf) hh).imp_right fun hr =>
          hr.lift (pre := [.deref]) (fun _ _ hw' => .box hw')
            (fun _ _ hr' => Read.cons_iff.mpr ⟨_, rfl, hr'⟩)
  | mutBorrow h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.mutBorrow hx with ⟨a, rfl⟩ | ⟨β', p, c, rfl, rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.mutBorrow h))
      · simp only [BC.ForgetHead] at hh
        exact (ih hT hroot rfl (BC.Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1 hh.2).imp_right
          fun hr => hr.lift (pre := [.deref]) (fun _ _ hw' => .mutBorrow hw')
            (fun _ _ hr' => Read.cons_iff.mpr ⟨_, rfl, hr'⟩)
  | resBorrow h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.resBorrow hx with ⟨a, rfl⟩ | ⟨α', p, β', f, rfl, rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.resBorrow h))
      · simp only [BC.ForgetHead] at hh
        exact (ih hT hroot rfl (BC.Ty.WellFormed.resBorrow_iff.mp hwf).2.1 hh.2).imp_right
          fun hr => hr.lift (pre := [.deref]) (fun _ _ hw' => .resBorrow hw')
            (fun _ _ hr' => Read.cons_iff.mpr ⟨_, rfl, hr'⟩)
  | tuple hwi hτi h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.tuple hx with ⟨a, rfl⟩ | ⟨Fs, rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.tuple hwi hτi h))
      · simp only [BC.ForgetHead] at hh
        rw [List.getElem?_map] at hτi
        obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp hτi
        have hm := List.mem_of_getElem? hF'
        exact (ih hT hroot rfl (BC.Ty.WellFormed.tuple_iff.mp hwf _ hm) (hh _ hm)).imp_right
          fun hr => hr.lift (pre := [.field _])
            (fun _ _ hw' => .tuple hwi (by simp [List.getElem?_map, hF']) hw')
            (fun _ _ hr' => Read.cons_iff.mpr ⟨_, by simpa [Value.childAt] using hwi, hr'⟩)
  | cons hvk hυk h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.cons hx with ⟨a, rfl⟩ | ⟨Gs, Fs, rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.cons hvk hυk h))
      · simp only [BC.ForgetHead] at hh
        rw [List.getElem?_map] at hυk
        obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp hυk
        have hm := List.mem_of_getElem? hF'
        exact (ih hT hroot rfl ((BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ hm)
          (hh _ hm)).imp_right fun hr => hr.lift (pre := [.field _])
            (fun _ _ hw' => .cons hvk (by simp [List.getElem?_map, hF']) hw')
            (fun _ _ hr' => Read.cons_iff.mpr ⟨_, by simpa [Value.childAt] using hvk, hr'⟩)
  | @adt U n cb hdr' τs' vs ηs ζ φ U_d αsT τsT k w τ u P hd hvk hτk h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.adt hx with ⟨a, rfl⟩ | ⟨βs, Gs, rfl, hβ, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.adt hd hvk hτk h))
      · simp only [BC.ForgetHead] at hh
        obtain ⟨⟨U', hU', -, hlenG⟩, hargs, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwf
        cases hd.unique hU'
        obtain ⟨hn, H, hH, rfl⟩ := fieldTypesExists_getElem?_fws hτk
        obtain ⟨es, hfr⟩ := BC.Fresh.exists (BC.Ty.adt U βs Gs).fullLifetimes
          (if cb then [] else ηs.map some).length
        have hF' : (U_d.fieldTypesExists n (βs.map BC.LftVar.toFree?) Gs (es.map some))[k]? =
            some (H.subst (U_d.substParamsExists n (βs.map BC.LftVar.toFree?) Gs
              (es.map some))) := by
          simp only [BC.TypeDecl.fieldTypesExists, List.getElem?_map, hH, Option.map_some]
        obtain ⟨hk', hF'e⟩ := List.getElem?_eq_some_iff.mp hF'
        have hwF' := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hd hlenG hargs k hk'
        rw [hF'e] at hwF'
        have hfF' := hh U_d hd n (es.map some) _ (List.mem_of_getElem? hF')
        have hx' := adtField_subst_fws hD hd hβ hlenG hfr
          (fun x hx α hα => by
            simp only [BC.Ty.fullLifetimes, Finset.mem_union, List.mem_toFinset,
              List.mem_flatMap]
            exact .inl ⟨x, hx, by simpa [BC.LftVar.freeLifetimes] using hα⟩)
          (fun G hG α hα => by
            simp only [BC.Ty.fullLifetimes, Finset.mem_union]
            exact .inr (BC.Tys.mem_foldl_fullLifetimes hG hα)) hH
        exact (ih hT (θ := Subst.extend_fws θ es _) hroot hx' hwF' hfF').imp_right fun hr =>
          hr.lift (pre := [.field k]) (fun _ _ hw' => .adt hd hvk hτk hw')
            (fun _ _ hr' => Read.cons_iff.mpr ⟨_, by simpa [Value.childAt] using hvk, hr'⟩)
  | variants hn hvk hυk h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      rcases SubstInv_fws.variants hx with ⟨a, rfl⟩ | ⟨Gs, W, rfl, rfl⟩
      · simp only [BC.ForgetHead] at hh
        exact .inr (rootSplit_var_fws hlen hroot hh hx (.variants hn hvk hυk h))
      · simp only [BC.ForgetHead] at hh
        obtain ⟨υs₀, hn₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hn
        rw [List.getElem?_map] at hυk
        obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp hυk
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hF'
        exact (ih hT hroot rfl ((BC.Ty.WellFormed.variants_inv hwf).2 _ _ hn₀ _ hk)
          (hh _ (BC.Variants.lookup_mem hn₀) _ (List.getElem_mem hk))).imp_right fun hr =>
            hr.lift (pre := [.field _])
              (fun _ _ hw' => .variants hn hvk
                (by simp [List.getElem?_map, List.getElem?_eq_getElem hk]) hw')
              (fun _ _ hr' => Read.cons_iff.mpr ⟨_, by simpa [Value.childAt] using hvk, hr'⟩)
  | @vField U n τs₀ vs V₀ τ k w υ u P hvk hty h ih =>
      intro hT F θ Α i hroot hx hwf hf
      have hh := hf.forgetHead hD hwf
      have hW : Value.WalkReach D (.variants U n τs₀ vs V₀) τ (.field k :: P) u :=
        .vField hvk hty h
      have hck : (Value.variants U n τs₀ vs V₀).childAt (.field k) = some w := by
        simpa [Value.childAt] using hvk
      cases hty with
      | variants hn hυk =>
          rcases SubstInv_fws.variants hx with ⟨a, rfl⟩ | ⟨Gs, W, rfl, rfl⟩
          · simp only [BC.ForgetHead] at hh
            exact .inr (rootSplit_var_fws hlen hroot hh hx hW)
          · simp only [BC.ForgetHead] at hh
            obtain ⟨υs₀, hn₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hn
            rw [List.getElem?_map] at hυk
            obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp hυk
            obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hF'
            exact (ih hT hroot rfl ((BC.Ty.WellFormed.variants_inv hwf).2 _ _ hn₀ _ hk)
              (hh _ (BC.Variants.lookup_mem hn₀) _ (List.getElem_mem hk))).imp_right fun hr =>
                hr.lift (pre := [.field _])
                  (fun _ _ hw' => .vField hvk (.variants hn
                    (by simp [List.getElem?_map, List.getElem?_eq_getElem hk])) hw')
                  (fun _ _ hr' => Read.cons_iff.mpr ⟨_, hck, hr'⟩)
      | cons hυk =>
          rcases SubstInv_fws.cons hx with ⟨a, rfl⟩ | ⟨Gs, Fs, rfl, rfl⟩
          · simp only [BC.ForgetHead] at hh
            exact .inr (rootSplit_var_fws hlen hroot hh hx hW)
          · simp only [BC.ForgetHead] at hh
            rw [List.getElem?_map] at hυk
            obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp hυk
            have hm := List.mem_of_getElem? hF'
            exact (ih hT hroot rfl ((BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ hm)
              (hh _ hm)).imp_right fun hr => hr.lift (pre := [.field _])
                (fun _ _ hw' => .vField hvk (.cons (by simp [List.getElem?_map, hF'])) hw')
                (fun _ _ hr' => Read.cons_iff.mpr ⟨_, hck, hr'⟩)
      | @adt U_d αsT τsT _ hd hτk =>
          have hτk₀ : (U_d.fieldTypesExists n αsT τsT [])[k]? = some υ := by
            rw [show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
              BC.TypeDecl.fieldTypesExists_replicate_none]
            exact hτk
          rcases SubstInv_fws.adt hx with ⟨a, rfl⟩ | ⟨βs, Gs, rfl, hβ, rfl⟩
          · simp only [BC.ForgetHead] at hh
            exact .inr (rootSplit_var_fws hlen hroot hh hx hW)
          · simp only [BC.ForgetHead] at hh
            obtain ⟨⟨U', hU', -, hlenG⟩, hargs, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwf
            cases hd.unique hU'
            obtain ⟨hn, H, hH, rfl⟩ := fieldTypesExists_getElem?_fws hτk₀
            obtain ⟨es, hfr⟩ := BC.Fresh.exists (BC.Ty.adt U βs Gs).fullLifetimes
              ([] : List (Option Lifetime)).length
            have hF' : (U_d.fieldTypesExists n (βs.map BC.LftVar.toFree?) Gs (es.map some))[k]? =
                some (H.subst (U_d.substParamsExists n (βs.map BC.LftVar.toFree?) Gs
                  (es.map some))) := by
              simp only [BC.TypeDecl.fieldTypesExists, List.getElem?_map, hH, Option.map_some]
            obtain ⟨hk', hF'e⟩ := List.getElem?_eq_some_iff.mp hF'
            have hwF' := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hd hlenG hargs k hk'
            rw [hF'e] at hwF'
            have hfF' := hh U_d hd n (es.map some) _ (List.mem_of_getElem? hF')
            have hx' := adtField_subst_fws hD hd hβ hlenG hfr
              (fun x hx α hα => by
                simp only [BC.Ty.fullLifetimes, Finset.mem_union, List.mem_toFinset,
                  List.mem_flatMap]
                exact .inl ⟨x, hx, by simpa [BC.LftVar.freeLifetimes] using hα⟩)
              (fun G hG α hα => by
                simp only [BC.Ty.fullLifetimes, Finset.mem_union]
                exact .inr (BC.Tys.mem_foldl_fullLifetimes hG hα)) hH
            exact (ih hT (θ := Subst.extend_fws θ es _) hroot hx' hwF' hfF').imp_right fun hr =>
              hr.lift (pre := [.field k]) (fun _ _ hw' => .vField hvk (.adt hd hτk) hw')
                (fun _ _ hr' => Read.cons_iff.mpr ⟨_, hck, hr'⟩)

/-- **`Value.FieldWalkSplit`** (r57 hand-off, steps 1–3; m4: unconditional, the Dead-Right
    steps are dead-borrow sites of `Value.BotTransfer`): the
    declared field `H` of `T_d` is forgettable (decl WF, in the constructor's lifetime context)
    and well formed over the parameters of `T_d`; `Value.walkSplit_fws` at
    `θ = T_d.substParamsExists n αs τs γs`. The well-formedness of the arguments is not used. -/
theorem Value.fieldWalkSplit_of_fws {Δ : BC.TyVarCtx} : Value.FieldWalkSplit D Δ := by
  intro hD T T_d n αs τs γs k τ v R T' β P C hd hlen _ hτ hw hT
  obtain ⟨hn, H, hH, rfl⟩ := fieldTypesExists_getElem?_fws hτ
  have hcon := hD.consistent hd
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hH
  have hctor : T_d.ctor n ∈ T_d.constructors := BC.TypeDecl.ctor_mem hn
  exact Value.walkSplit_fws hD hlen hw hT
    (fun j hj => substParamsExists_tyVars_fws hcon n αs τs γs hj) rfl
    ((hD.wellFormedCtors hd).types hctor k hk)
    ((hD.typeDecl hd).2.2.2.2.2.1.types hn (List.getElem_mem hk))

/-- `Env.endEntryAnchorCle_of` with its walk-split premise discharged by
    `Value.fieldWalkSplit_of_fws`: `Env.EndEntryAnchorCle` rests on `Env.EndableArgCle` and
    `Env.EndEntryAnchorPromise`. -/
theorem Env.endEntryAnchorCle_of_fws {Δ : TyVarCtx} (hE : Env.EndableArgCle D Δ)
    (hP : Env.EndEntryAnchorPromise D Δ) : Env.EndEntryAnchorCle D Δ :=
  Env.endEntryAnchorCle_of Value.fieldWalkSplit_of_fws hE hP

/-! ### The walk from an endable type (towards `Env.EndableArgCle`) -/

namespace EndableInv_fws

variable {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

theorem ite {s : BC.SymbolicId} {τ₀ τ₁ : BC.Ty} (h : BC.Ty.Endable D Δ Γ (.ifThenElse s τ₀ τ₁)) :
    BC.Ty.Endable D Δ Γ τ₀ ∧ BC.Ty.Endable D Δ Γ τ₁ := by
  cases h with
  | ifThenElse he h₀ h₁ =>
      cases he
      exact ⟨h₀, h₁⟩
  | _ => contradiction

theorem mutLoan {α : Option BC.LftVar} {τ : BC.Ty} (h : BC.Ty.Endable D Δ Γ (.mutLoan α τ)) :
    BC.Ty.Endable D Δ Γ τ := by
  cases h with
  | mutLoan he h' =>
      simp only [BC.Ty.mutLoan.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact h'
  | _ => contradiction

theorem shrLoan {α : Option BC.LftVar} {τ : BC.Ty} (h : BC.Ty.Endable D Δ Γ (.shrLoan α τ)) :
    BC.Ty.Endable D Δ Γ τ := by
  cases h with
  | shrLoan he h' =>
      simp only [BC.Ty.shrLoan.injEq] at he
      obtain ⟨-, rfl⟩ := he
      exact h'
  | _ => contradiction

theorem resLoan {α β : Option BC.LftVar} {p c f : BC.Ty}
    (h : BC.Ty.Endable D Δ Γ (.resLoan α p c β f)) :
    BC.Ty.Endable D Δ Γ c ∧ BC.Ty.Endable D Δ Γ f := by
  cases h with
  | resLoan he hc hf _ =>
      simp only [BC.Ty.resLoan.injEq] at he
      obtain ⟨-, -, rfl, -, rfl⟩ := he
      exact ⟨hc, hf⟩
  | _ => contradiction

theorem box {τ : BC.Ty} (h : BC.Ty.Endable D Δ Γ (.box τ)) : BC.Ty.Endable D Δ Γ τ := by
  cases h with
  | box he h' =>
      cases he
      exact h'
  | _ => contradiction

theorem mutBorrow {β : Option BC.LftVar} {p c : BC.Ty}
    (h : BC.Ty.Endable D Δ Γ (.mutBorrow β p c)) :
    (BC.LftDead Γ (BC.LftVar.toFree? β) → BC.Subtype D Δ Γ ∅ c p) ∧ BC.Ty.Endable D Δ Γ c := by
  cases h with
  | mutBorrow he hcmp hc =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt]
      exact ⟨hcmp, hc⟩
  | _ => contradiction

theorem resBorrow {α β : Option BC.LftVar} {p f : BC.Ty}
    (h : BC.Ty.Endable D Δ Γ (.resBorrow α p β f)) :
    BC.Ty.Endable D Δ Γ p ∧ (BC.LftDead Γ (BC.LftVar.toFree? β) → BC.Subtype D Δ Γ ∅ p f) := by
  cases h with
  | resBorrow he hp hcmp =>
      simp only [BC.Ty.resBorrow.injEq] at he
      obtain ⟨-, rfl, rfl, rfl⟩ := he
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt]
      exact ⟨hp, hcmp⟩
  | _ => contradiction

theorem tuple {τs : List BC.Ty} (h : BC.Ty.Endable D Δ Γ (.tuple τs)) :
    ∀ i (hi : i < τs.length), BC.Ty.Endable D Δ Γ τs[i] := by
  cases h with
  | tuple he hall =>
      cases he
      exact hall
  | _ => contradiction

theorem cons {T : String} {n : Nat} {τs υs : List BC.Ty}
    (h : BC.Ty.Endable D Δ Γ (.cons T n τs υs)) :
    ∀ k (hk : k < υs.length), BC.Ty.Endable D Δ Γ υs[k] := by
  cases h with
  | cons he hall =>
      cases he
      exact hall
  | _ => contradiction

theorem variants {T : String} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (h : BC.Ty.Endable D Δ Γ (.variants T τs V)) :
    ∀ n υs, BC.Variants.lookup V n = some υs → ∀ k (hk : k < υs.length),
      BC.Ty.Endable D Δ Γ υs[k] := by
  cases h with
  | variants he hall =>
      cases he
      exact hall
  | _ => contradiction

theorem adt {T : String} {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (h : BC.Ty.Endable D Δ Γ (.adt T (αs.map BC.LftVar.ofOpt) τs)) :
    BC.Forgettable D Δ Γ ∅ false (.adt T (αs.map BC.LftVar.ofOpt) τs) ∨
      ∀ T_d, D.HasTypeDecl T T_d → ∀ j (hj : j < τs.length), T_d.varIsForget j = true →
        BC.Ty.Endable D Δ Γ τs[j] := by
  cases h with
  | adtPending he _ _ hforg =>
      rw [← he] at hforg
      exact .inl hforg
  | adt he hd _ hfa =>
      simp only [BC.Ty.adt.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      exact .inr fun T_d hd' => hd.unique hd' ▸ hfa
  | _ => contradiction

end EndableInv_fws

/-- The induction step of `Value.endableWalk_fws`, by induction on the walk, given the
    statement for shorter paths (`hout`, used after a split at a nested ADT). -/
private theorem endableWalk_step_fws (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {β : Option BC.LftVar} {P C : BC.Ty}
    (hdead : BC.LftDead Γ (BC.LftVar.toFree? β)) (N : Nat)
    (hout : ∀ {v : Value} {σ : BC.Ty} {R : PathElems} {T : BC.Ty}, R.length < N →
      Value.WalkReach D v σ R T → σ.WellFormed D Δ → BC.Ty.Endable D Δ Γ σ →
      (T = .mutBorrow β P C ∨ ∃ α', T = .resBorrow α' C β P) → Value.BotTransfer D C P)
    {v : Value} {σ : BC.Ty} {R : PathElems} {T : BC.Ty} (hw : Value.WalkReach D v σ R T) :
    R.length ≤ N → σ.WellFormed D Δ → BC.Ty.Endable D Δ Γ σ →
      (T = .mutBorrow β P C ∨ ∃ α', T = .resBorrow α' C β P) → Value.BotTransfer D C P := by
  induction hw with
  | nil =>
      intro _ hwf hE hT
      rcases hT with rfl | ⟨α', rfl⟩
      · obtain ⟨-, -, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwf
        exact .of_subtype hD (BC.Subtype.toTransFree hD hwc
          ((EndableInv_fws.mutBorrow hE).1 hdead)) hwc
      · obtain ⟨-, hwc, -, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwf
        exact .of_subtype hD (BC.Subtype.toTransFree hD hwc
          ((EndableInv_fws.resBorrow hE).2 hdead)) hwc
  | tyIte b _ ih =>
      intro hN hwf hE hT
      obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hwf
      obtain ⟨h₀, h₁⟩ := EndableInv_fws.ite hE
      cases b with
      | true => exact ih hN hw₀ h₀ hT
      | false => exact ih hN hw₁ h₁ hT
  | tyMutLoan _ ih =>
      intro hN hwf hE hT
      exact ih hN (BC.Ty.WellFormed.mutLoan_iff.mp hwf).1 (EndableInv_fws.mutLoan hE) hT
  | tyShrLoan _ ih =>
      intro hN hwf hE hT
      exact ih hN (BC.Ty.WellFormed.shrLoan_iff.mp hwf).1 (EndableInv_fws.shrLoan hE) hT
  | tyResLoan _ _ ih =>
      intro hN hwf hE hT
      exact ih hN (BC.Ty.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1
        (EndableInv_fws.resLoan hE).2 hT
  | resLoanCur _ ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      exact ih (by omega) (BC.Ty.WellFormed.resLoan_iff.mp hwf).2.2.2.1
        (EndableInv_fws.resLoan hE).1 hT
  | @ite s b w τi τ' τ₀ τ₁ u P' _ ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hwf
      obtain ⟨h₀, h₁⟩ := EndableInv_fws.ite hE
      cases b with
      | true => exact ih (by omega) hw₀ h₀ hT
      | false => exact ih (by omega) hw₁ h₁ hT
  | vIte _ ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      exact ih (by omega) hwf hE hT
  | vLoan _ _ _ ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      exact ih (by omega) hwf hE hT
  | box _ ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      exact ih (by omega) (BC.Ty.WellFormed.box_iff.mp hwf) (EndableInv_fws.box hE) hT
  | mutBorrow _ ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      exact ih (by omega) (BC.Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
        (EndableInv_fws.mutBorrow hE).2 hT
  | resBorrow _ ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      exact ih (by omega) (BC.Ty.WellFormed.resBorrow_iff.mp hwf).2.1
        (EndableInv_fws.resBorrow hE).1 hT
  | tuple _ hτi _ ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hτi
      exact ih (by omega) (BC.Ty.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hi))
        (EndableInv_fws.tuple hE _ hi) hT
  | cons _ hυk _ ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυk
      exact ih (by omega) ((BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hk))
        (EndableInv_fws.cons hE _ hk) hT
  | variants hn _ hυk _ ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυk
      exact ih (by omega) ((BC.Ty.WellFormed.variants_inv hwf).2 _ _ hn _ hk)
        (EndableInv_fws.variants hE _ _ hn _ hk) hT
  | @vField U n τs₀ vs V₀ τ k w υ u P' hvk hty h ih =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      have hfull : Value.WalkReach D (.variants U n τs₀ vs V₀) τ (.field k :: P') u :=
        .vField hvk hty h
      cases hty with
      | variants hn hυk =>
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυk
          exact ih (by omega) ((BC.Ty.WellFormed.variants_inv hwf).2 _ _ hn _ hk)
            (EndableInv_fws.variants hE _ _ hn _ hk) hT
      | cons hυk =>
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυk
          exact ih (by omega) ((BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hk))
            (EndableInv_fws.cons hE _ hk) hT
      | @adt U_d αsT τsT _ hd hτk =>
          obtain ⟨⟨U', hU', -, hlenτ⟩, hargs, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwf
          cases hd.unique hU'
          rcases EndableInv_fws.adt hE with hforg | hfa
          · exact hfull.cle_of_forgettable hD hwf hforg hT
          · have hτk₀ : (U_d.fieldTypesExists n αsT τsT [])[k]? = some υ := by
              rw [show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
                BC.TypeDecl.fieldTypesExists_replicate_none]
              exact hτk
            obtain ⟨hn, H, hH, rfl⟩ := fieldTypesExists_getElem?_fws hτk₀
            obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hH
            have hcon := hD.consistent hd
            rcases Value.walkSplit_fws hD hlenτ.symm h hT
                (fun j hj => substParamsExists_tyVars_fws hcon n _ _ _ hj) rfl
                ((hD.wellFormedCtors hd).types (BC.TypeDecl.ctor_mem hn) k hk)
                ((hD.typeDecl hd).2.2.2.2.2.1.types hn (List.getElem_mem hk)) with
              hbt | ⟨j, σ', R₀, R₁, v₀, hj, hvf, rfl, -, -, hR₁⟩
            · exact hbt
            · obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
              simp only [List.length_append] at hN
              exact hout (by omega) hR₁ (hargs _ (List.getElem_mem hjl)) (hfa U_d hd j hjl hvf)
                hT
  | @adt U n cb hdr' τs' vs ηs ζ φ U_d αsT τsT k w τ u P' hd hvk hτk h _ =>
      intro hN hwf hE hT
      simp only [List.length_cons] at hN
      obtain ⟨⟨U', hU', -, hlenτ⟩, hargs, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwf
      cases hd.unique hU'
      rcases EndableInv_fws.adt hE with hforg | hfa
      · have hfull : Value.WalkReach D (.adt U n cb hdr' τs' vs ηs ζ φ)
            (.adt U (αsT.map BC.LftVar.ofOpt) τsT) (.field k :: P') u := .adt hd hvk hτk h
        exact hfull.cle_of_forgettable hD hwf hforg hT
      · obtain ⟨hn, H, hH, rfl⟩ := fieldTypesExists_getElem?_fws hτk
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hH
        have hcon := hD.consistent hd
        rcases Value.walkSplit_fws hD hlenτ.symm h hT
            (fun j hj => substParamsExists_tyVars_fws hcon n _ _ _ hj) rfl
            ((hD.wellFormedCtors hd).types (BC.TypeDecl.ctor_mem hn) k hk)
            ((hD.typeDecl hd).2.2.2.2.2.1.types hn (List.getElem_mem hk)) with
          hbt | ⟨j, σ', R₀, R₁, v₀, hj, hvf, rfl, -, -, hR₁⟩
        · exact hbt
        · obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
          simp only [List.length_append] at hN
          exact hout (by omega) hR₁ (hargs _ (List.getElem_mem hjl)) (hfa U_d hd j hjl hvf) hT

/-- **A walk from an endable type to a borrow type with a dead header transfers ⊥ from the
    current to the promise** (the walk part of `Env.EndableArgCle`): `Endable` compares the
    current and the promise at a dead mutable (or reserved) borrow, and recurses into currents,
    loans, boxes, tuples, constructors and the forget-selected arguments of an ADT; a walk into a
    field of a nested ADT is split by `Value.walkSplit_fws` (declared part: decl WF; argument
    part: a forget-selected, endable argument); a pending ADT is forgettable
    (`Value.WalkReach.cle_of_forgettable`). -/
theorem Value.endableWalk_fws (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {β : Option BC.LftVar} {P C : BC.Ty}
    (hdead : BC.LftDead Γ (BC.LftVar.toFree? β)) {v : Value} {σ : BC.Ty} {R : PathElems}
    {T : BC.Ty} (hw : Value.WalkReach D v σ R T) (hwf : σ.WellFormed D Δ)
    (hE : BC.Ty.Endable D Δ Γ σ) (hT : T = .mutBorrow β P C ∨ ∃ α', T = .resBorrow α' C β P) :
    Value.BotTransfer D C P := by
  have key : ∀ N, ∀ {v : Value} {σ : BC.Ty} {R : PathElems} {T : BC.Ty}, R.length ≤ N →
      Value.WalkReach D v σ R T → σ.WellFormed D Δ → BC.Ty.Endable D Δ Γ σ →
      (T = .mutBorrow β P C ∨ ∃ α', T = .resBorrow α' C β P) → Value.BotTransfer D C P := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
        intro v σ R T hN hw' hwf' hE' hT'
        exact endableWalk_step_fws hD hdead N
          (fun {_ _ R' _} hlt hw'' => ih R'.length hlt le_rfl hw'') hw' hN hwf' hE' hT'
  exact key R.length le_rfl hw hwf hE hT

/-- Proof-only sub-residue of `Env.EndableArgCle` (m1): **the start of an `Endable`-covered
    walk**. Under the hypotheses of `Env.EndableArgCle`, the type `σ` where the walk starts (a
    forget-selected argument of the anchoring fold's header, or an activated anchor's stored type)
    is well formed, and either it is endable in `kill(Γ, Α)` and the header `β` of the reached
    borrow type is dead there (A-K11 E4), or it is forgettable. What is owed:
    - the `Endable` descent from the binding's BC type to the fold header along the folded spine,
      through `Endable.adt`'s forget-selected arguments; at a pending header (`Endable.adtPending`),
      the forgettable disjunct by `Value.WalkReach.forgettable` from the field;
    - transitivity through nested folds (`θ ≤ header`);
    - for activated anchors, the `Endable.resBorrow` / `Endable.resLoan` recursion;
    - E4: `β ≤ α₀`, hidden and killed, or an enclosing fold's existential.
    TRUE-argued (A-K11 E2–E4); not proved. -/
def Env.EndableArgStart (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env},
    Env.SimInvariant D Δ Γ [] Ω₀ → BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω₀.toBC →
    ∀ {i : Nat} {x : String} {root : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {Q : PathElems} {v : Value}
      {τ : BC.Ty} {R₀ R₁ : PathElems} {σ : BC.Ty} {v₀ : Value} {T : BC.Ty}
      {β : Option BC.LftVar} {P C : BC.Ty},
    Ω₀.bindings[i]? = some (.named x, root) → i < Ω₀.curFrame.bindings.length →
    Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Ω₀.hidden.toFinset \ Env.prot Γ Ω₀ ∨ (α = none ∧ α₀ ∈ Ω₀.hidden)) →
    root.ExposedMB D S → S = Q ++ (R₀ ++ R₁) → root.TypeAnchor D Q v τ →
    Value.CleStart D root Q v τ R₀ σ → Read v R₀ v₀ → Value.WalkReach D v₀ σ R₁ T →
    (T = .mutBorrow β P C ∨ ∃ α', T = .resBorrow α' C β P) →
    σ.WellFormed D Δ.toBC ∧
      ((BC.Ty.Endable D Δ.toBC (Γ.kill Alpha) σ ∧
          BC.LftDead (Γ.kill Alpha) (BC.LftVar.toFree? β)) ∨
        ∃ (Αf : BC.LftSet) (inside : Bool), BC.Forgettable D Δ.toBC (Γ.kill Alpha) Αf inside σ)

/-- **`Env.EndableArgCle` from its start** (m1): the walk from the start is covered by
    `Value.endableWalk_fws` (endable start, dead header) or by
    `Value.WalkReach.cle_of_forgettable` (forgettable start). -/
theorem Env.endableArgCle_of_fws {Δ : TyVarCtx}
    (hS : Env.EndableArgStart D Δ) : Env.EndableArgCle D Δ := by
  intro Γ Alpha Ω₀ hinv hend i x root S ℓ α₀ α τ_p_0 τ_p w Q v τ R₀ R₁ σ v₀ T β P C hget hi hM
    hsub hexp hS' hA hcs hrd hR₁ hT
  have hD := hinv.core.wellFormedAndLive.toWellFormed.declsWf
  obtain ⟨hwσ, ⟨hE, hdead⟩ | ⟨Αf, inside, hf⟩⟩ :=
    hS hinv hend hget hi hM hsub hexp hS' hA hcs hrd hR₁ hT
  · exact Value.endableWalk_fws hD hdead hR₁ hwσ hE hT
  · exact hR₁.cle_of_forgettable hD hwσ hf hT

end BorrowCheck.LLBCA

end
