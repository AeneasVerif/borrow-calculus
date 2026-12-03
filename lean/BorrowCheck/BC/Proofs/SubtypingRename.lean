/-
  BorrowCheck.BC.Proofs.SubtypingRename — renaming the lifetimes of a subtyping
  derivation along a permutation (`subtypeBlock_substLifetimes`).
-/
module

public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.SubtypingBase

@[expose] public section

namespace BorrowCheck.BC

/-- A renaming of lifetimes which is a permutation. Proof-only. -/
class LftRenaming (σ : Lifetime → Lifetime) : Prop where
  bijective : Function.Bijective σ

/-- The permutation underlying a renaming. Proof-only. -/
noncomputable def LftRenaming.perm (σ : Lifetime → Lifetime) [h : LftRenaming σ] :
    Equiv.Perm Lifetime :=
  Equiv.ofBijective σ h.bijective

instance (ρ : Equiv.Perm Lifetime) : LftRenaming ρ := ⟨ρ.bijective⟩

/-- Renaming a function pointer keeps a fresh choice of opening lifetimes fresh. -/
theorem Fresh.substLifetimes_fnPtr (ρ : Equiv.Perm Lifetime) {Γ : LftCtx} {n : Nat}
    {βs : List Lifetime} {τ : Ty}
    (h : Fresh n βs (Γ.lifetimes ∪ τ.lifetimes)) :
    Fresh n (βs.map ρ) ((Γ.substLifetimes ρ).lifetimes ∪ (τ.substLifetimes ρ).lifetimes) := by
  have := h.substLifetimes ρ
  rwa [Finset.image_union, ← LftCtx.lifetimes_substLifetimes,
    ← Ty.lifetimes_substLifetimes] at this

section
variable (σ : Lifetime → Lifetime) [LftRenaming σ]

theorem LftLive.substLifetimesR {Γ : LftCtx} {α : Lifetime} (h : LftLive Γ α) :
    LftLive (LftCtx.substLifetimes σ Γ) (σ α) :=
  (LftLive.substLifetimes_iff (LftRenaming.perm σ)).mpr h

theorem LftLe.substLifetimesR {Γ : LftCtx} {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftLe (LftCtx.substLifetimes σ Γ) (a.map σ) (b.map σ) :=
  LftLe.substLifetimes (LftRenaming.perm σ) h

theorem LftDead.substLifetimesR {Γ : LftCtx} {a : Option Lifetime} (h : LftDead Γ a) :
    LftDead (LftCtx.substLifetimes σ Γ) (a.map σ) :=
  LftDead.substLifetimes (LftRenaming.perm σ) h

theorem LftComp.substLifetimesR {Γ : LftCtx} {p : Variance} {α β : Option Lifetime}
    (h : LftComp Γ p α β) :
    LftComp (LftCtx.substLifetimes σ Γ) p (α.map σ) (β.map σ) := by
  cases p with
  | covariant => exact LftLe.substLifetimesR σ h
  | contravariant => exact LftLe.substLifetimesR σ h
  | invariant => exact ⟨LftLe.substLifetimesR σ h.1, LftLe.substLifetimesR σ h.2⟩

theorem LftCtx.kill_substLifetimesR (Γ : LftCtx) (a : Option Lifetime) :
    LftCtx.substLifetimes σ (Γ.killOpt a) =
      (LftCtx.substLifetimes σ Γ).killOpt (a.map σ) :=
  LftCtx.kill_substLifetimes (LftRenaming.perm σ) Γ a

theorem LftCtx.extend_substLifetimesR (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) :
    LftCtx.substLifetimes σ (Γ.extend βs C) =
      (LftCtx.substLifetimes σ Γ).extend (βs.map σ) (LftOptConstraint.substLifetimes σ C) :=
  LftCtx.extend_substLifetimes (LftRenaming.perm σ) Γ βs C

theorem Fresh.substLifetimesR {n : Nat} {βs : List Lifetime} {Γ : LftCtx} {a b : Ty}
    (h : Fresh n βs (Γ.lifetimes ∪ a.lifetimes ∪ b.lifetimes)) :
    Fresh n (βs.map σ) ((LftCtx.substLifetimes σ Γ).lifetimes ∪
      (a.substLifetimes σ).lifetimes ∪ (b.substLifetimes σ).lifetimes) := by
  have := Fresh.substLifetimes (LftRenaming.perm σ) h
  rw [Finset.image_union, Finset.image_union] at this
  rw [Ty.lifetimes_substLifetimes, Ty.lifetimes_substLifetimes,
    show LftCtx.substLifetimes σ Γ = LftCtx.substLifetimes (LftRenaming.perm σ) Γ from rfl,
    LftCtx.lifetimes_substLifetimes]
  exact this

/-- `Fresh.substLifetimesR` for the lifetimes including the layout annotations. -/
theorem Fresh.substLifetimesR_full {n : Nat} {βs : List Lifetime} {Γ : LftCtx} {a b : Ty}
    (h : Fresh n βs (Γ.lifetimes ∪ a.fullLifetimes ∪ b.fullLifetimes)) :
    Fresh n (βs.map σ) ((LftCtx.substLifetimes σ Γ).lifetimes ∪
      (a.substLifetimes σ).fullLifetimes ∪ (b.substLifetimes σ).fullLifetimes) := by
  have := Fresh.substLifetimes (LftRenaming.perm σ) h
  rw [Finset.image_union, Finset.image_union] at this
  rw [Ty.fullLifetimes_substLifetimes, Ty.fullLifetimes_substLifetimes,
    show LftCtx.substLifetimes σ Γ = LftCtx.substLifetimes (LftRenaming.perm σ) Γ from rfl,
    LftCtx.lifetimes_substLifetimes]
  exact this

theorem LftDead.substLifetimesR_iff {Γ : LftCtx} {a : Option Lifetime} :
    LftDead (LftCtx.substLifetimes σ Γ) (a.map σ) ↔ LftDead Γ a := by
  rcases a with _ | a
  · exact ⟨fun _ => (.emptyDead rfl), fun _ => (.emptyDead rfl)⟩
  · constructor
    · intro h
      exact .dead rfl fun hl => LftDead.not_live h (LftLive.substLifetimesR σ hl)
    · exact LftDead.substLifetimesR σ

/-- **R1** (renaming): `replace_dead(Γ, γ, ·)` commutes with a permutation of the lifetimes. -/
theorem LftCtx.substDead_substLifetimesR (Γ : LftCtx) (γ : Lifetime) (a : Option Lifetime) :
    (LftCtx.substLifetimes σ Γ).replaceDead (σ γ) (a.map σ) = (Γ.replaceDead γ a).map σ := by
  unfold LftCtx.replaceDead
  by_cases h : LftDead Γ a
  · rw [if_pos ((LftDead.substLifetimesR_iff σ).mpr h), if_pos h]
    rfl
  · rw [if_neg (fun h' => h ((LftDead.substLifetimesR_iff σ).mp h')), if_neg h]

/-- **R1** (renaming), on types. -/
theorem Ty.substLifetimes_mapOpt_substDead (Γ : LftCtx) (γ : Lifetime) (v : Ty) :
    (v.mapOptLifetimes (Γ.replaceDead γ)).substLifetimes σ =
      (v.substLifetimes σ).mapOptLifetimes ((LftCtx.substLifetimes σ Γ).replaceDead (σ γ)) := by
  rw [Ty.substLifetimes_eq_mapOpt, Ty.substLifetimes_eq_mapOpt,
    Ty.mapOptLifetimes_comp, Ty.mapOptLifetimes_comp]
  congr 1
  funext a
  exact (LftCtx.substDead_substLifetimesR σ Γ γ a).symm

omit [LftRenaming σ] in
/-- `Γ' = Γ.freshBelow γ` commutes with a lifetime renaming. -/
theorem LftCtx.freshBelow_substLifetimesR (Γ : LftCtx) (γ : Lifetime) :
    LftCtx.substLifetimes σ (Γ.freshBelow γ) =
      (LftCtx.substLifetimes σ Γ).freshBelow (σ γ) := by
  ext1
  · simp only [LftCtx.substLifetimes, LftCtx.freshBelow, Finset.image_insert]
  · rfl
  · simp only [LftCtx.substLifetimes, LftCtx.freshBelow, Finset.image_union, Finset.image_image,
      Function.comp_def, LftConstraint.substLifetimes]

/-- The fresh `γ` of a function-pointer rule stays fresh after renaming. -/
theorem Lifetime.not_mem_substLifetimesR {γ : Lifetime} {Γ : LftCtx} {a b : Ty}
    (h : γ ∉ Γ.lifetimes ∪ a.lifetimes ∪ b.lifetimes) :
    σ γ ∉ (LftCtx.substLifetimes σ Γ).lifetimes ∪
      (a.substLifetimes σ).lifetimes ∪ (b.substLifetimes σ).lifetimes := by
  have hf : Fresh 1 [γ] (Γ.lifetimes ∪ a.lifetimes ∪ b.lifetimes) := by
    refine ⟨rfl, List.nodup_singleton _, ?_⟩
    ext x
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_inter,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    exact h
  have := (Fresh.substLifetimesR σ hf).not_mem (List.mem_singleton_self _)
  simpa only [List.map_cons, List.map_nil] using this

/-- `Lifetime.not_mem_substLifetimesR` for the lifetimes including the layout annotations. -/
theorem Lifetime.not_mem_substLifetimesR_full {γ : Lifetime} {Γ : LftCtx} {a b : Ty}
    (h : γ ∉ Γ.lifetimes ∪ a.fullLifetimes ∪ b.fullLifetimes) :
    σ γ ∉ (LftCtx.substLifetimes σ Γ).lifetimes ∪
      (a.substLifetimes σ).fullLifetimes ∪ (b.substLifetimes σ).fullLifetimes := by
  have hf : Fresh 1 [γ] (Γ.lifetimes ∪ a.fullLifetimes ∪ b.fullLifetimes) := by
    refine ⟨rfl, List.nodup_singleton _, ?_⟩
    ext x
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_inter,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    exact h
  have := (Fresh.substLifetimesR_full σ hf).not_mem (List.mem_singleton_self _)
  simpa only [List.map_cons, List.map_nil] using this

end


/-- Renaming the free lifetimes commutes with instantiating a declared field type. -/
theorem TypeDecl.subst_field_substLifetimes {T_d : TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {σ : Lifetime → Lifetime}
    (hk : k < (T_d.ctor n).fields.length) :
    Ty.subst (T_d.substParams (αs.map (Option.map σ)) (τs.map (Ty.substLifetimes σ)))
        (T_d.ctor n).fields[k] =
      (Ty.subst (T_d.substParams αs τs) (T_d.ctor n).fields[k]).substLifetimes σ := by
  have h := congrArg (fun l => l[k]?) (TypeDecl.fieldTypes_substLifetimes (T_d := T_d)
    (n := n) (αs := αs) (τs := τs) (σ := σ) rfl)
  simpa [TypeDecl.fieldTypes, Constructor.types, List.getElem?_map,
    List.getElem?_eq_getElem hk] using h

/-- `TypeDecl.subst_field_substLifetimes` at the empty lifetime arguments. -/
theorem TypeDecl.subst_field_substLifetimes_empty {T_d : TypeDecl} {n k : Nat}
    {τs : List Ty} {σ : Lifetime → Lifetime} (hk : k < (T_d.ctor n).fields.length) :
    Ty.subst (T_d.substParams T_d.emptyLftArgs (τs.map (Ty.substLifetimes σ)))
        (T_d.ctor n).fields[k] =
      (Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[k]).substLifetimes σ := by
  have hemp : T_d.emptyLftArgs.map (Option.map σ) = T_d.emptyLftArgs := by
    simp [TypeDecl.emptyLftArgs]
  have h := TypeDecl.subst_field_substLifetimes (αs := T_d.emptyLftArgs) (τs := τs) (σ := σ) hk
  rwa [hemp] at h

theorem Compat.substLifetimes
    (σ : Lifetime → Lifetime) {τ τ' : Ty}
    (h : Compat D τ τ') :
    Compat D (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  induction h with
  | literalValue hs ht =>
      subst hs; subst ht
      simpa [Ty.substLifetimes, Literal.Val.toType] using
        (Compat.literalValue (D := D) rfl rfl)
  | symbolic hv hc ih =>
      subst hv
      simp only [Ty.substLifetimes] at ih ⊢
      exact .symbolic rfl ih
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      simpa only [Ty.substLifetimes] using Compat.ifThenElse rfl ih₀ ih₁
  | resLoan hv hpc hcf hc ihpc ihcf ih =>
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl ihpc ihcf ih
  | resBorrow hv hc ih =>
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrow rfl ih
  | refl h => subst h; exact .refl
  | symm _ ih => exact .symm ih
  | trans _ _ ih₀ ih₁ => exact .trans ih₀ ih₁
  | tuple h₀ h₁ hlen hcomponents ih =>
      subst_vars
      simp only [Ty.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  | @fnPtr _ _ _ _ _ _ _ _ _ _ γs γs' h₀ h₁ hγ hγ' hlen hC hC' hcomps hτ ihs ih =>
      subst_vars
      rw [Ty.substLifetimes_fnPtr, Ty.substLifetimes_fnPtr]
      refine .fnPtr rfl rfl (γs := γs.map σ) (γs' := γs'.map σ) (by simp) (by simp) (by simpa)
        ?_ ?_ (fun i hi => ?_) ?_
      · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
        exact hC
      · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
        exact hC'
      · have hcomponent := ihs i (by simpa using hi)
        simpa only [List.getElem_map, Ty.substLifetimes_openBody] using hcomponent
      · simpa only [Ty.substLifetimes_openBody] using ih
  | mutBorrow h₀ h₁ _ _ ih₀ ih₁ =>
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl ih₀ ih₁
  | shrBorrow h₀ h₁ _ ih =>
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl ih
  | box h₀ h₁ _ ih =>
      subst_vars
      simp only [Ty.substLifetimes]
      exact .box rfl rfl ih
  | mutLoan h₀ _ ih =>
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl ih
  | shrLoan h₀ _ ih =>
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl ih
  | bot h₀ _ ih =>
      subst_vars
      simp only [Ty.substLifetimes]
      exact .bot rfl ih
  | adt h₀ h₁ hlenα hlen hargs ih =>
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adt rfl rfl (by simpa) (by simpa) (fun j hj => by
        have harg := ih j (by simpa using hj)
        simpa only [List.getElem_map] using harg)
  | consAdt h₀ h₁ hd hα hlenτ hargs hn hτf hlenυ hfields ihargs ihfields harity =>
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .consAdtOld rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (fun j hj => ?_) hn
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl)
        (by simpa) (fun k hk => ?_) (by simpa using harity)
      · simpa only [List.getElem_map] using ihargs j (by simpa using hj)
      · have hfield := ihfields k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  | variantsAdt h₀ h₁ hd hα hlenτ harity hargs hV hne hσ hlen hfields ihargs ihfields =>
      subst_vars
      rw [Ty.substLifetimes_variants]
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (by simpa using harity) (fun j hj => ?_) (by simpa using hV)
        (Variants.exists_ne_none_map_optMap hne) rfl (fun n υs h => ?_)
        (fun n υs h k hk hk' => ?_)
      · simpa only [List.getElem_map] using ihargs j (by simpa using hj)
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [TypeDecl.subst_field_substLifetimes hk']
        simpa only [List.getElem_map] using ihfields n υs₀ h₀ k (by simpa using hk) hk'


/-- Renaming the free lifetimes of the empty lifetime context. -/
theorem LftCtx.substLifetimes_empty (σ : Lifetime → Lifetime) :
    LftCtx.substLifetimes σ LftCtx.empty = LftCtx.empty := by
  simp [LftCtx.substLifetimes, LftCtx.empty]

/-- Renaming the free lifetimes preserves well-formed layouts. -/
theorem Ty.WellFormedLayout.substLifetimes (σ : Lifetime → Lifetime) {Δ : TyVarCtx}
    {τ : Ty} (h : τ.WellFormedLayout D Δ) : (τ.substLifetimes σ).WellFormedLayout D Δ := by
  induction h with
  | lit heq => subst heq; simp only [Ty.substLifetimes]; exact .lit rfl
  | var heq hv => subst heq; simp only [Ty.substLifetimes]; exact .var rfl hv
  | symbolic heq => subst heq; simp only [Ty.substLifetimes]; exact .symbolic rfl
  | tuple heq _ ih =>
      subst heq
      simp only [Ty.substLifetimes]
      refine .tuple rfl (fun τ hτ => ?_)
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact ih τ₀ hτ₀
  | adt heq hd hα hτ _ ih =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl hd (by simpa using hα) (by simpa using hτ) (fun τ hτ' => ?_)
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ₀ hτ₀
  | @cons v T n τs υs T_d heq _ hd hτ hn hυ hcomp _ ihτ ihυ =>
      subst heq
      simp only [Ty.substLifetimes]
      have hft := TypeDecl.fieldTypes_substLifetimes (σ := σ)
        (rfl : T_d.fieldTypes n T_d.emptyLftArgs τs = _)
      have hemp : T_d.emptyLftArgs.map (Option.map σ) = T_d.emptyLftArgs := by
        simp [TypeDecl.emptyLftArgs]
      rw [hemp] at hft
      refine .cons rfl (fun τ hτ' => ?_) hd (by simpa using hτ) hn (by simpa using hυ)
        (fun k hk hk' => ?_) (fun υ hυ' => ?_)
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
        exact ihτ τ₀ hτ₀
      · simp only [hft, List.getElem_map]
        exact Compat.substLifetimes σ (hcomp k (by simpa [hft] using hk) (by simpa using hk'))
      · obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ'
        exact ihυ υ₀ hυ₀
  | box heq _ ih => subst heq; simp only [Ty.substLifetimes]; exact .box rfl ih
  | mutBorrow heq hc _ _ ihp ihc =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl (Compat.substLifetimes σ hc) ihp ihc
  | shrBorrow heq _ ih =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl ih
  | mutLoan heq _ ih =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl ih
  | shrLoan heq _ ih =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl ih
  | resBorrow heq hc _ _ ihp ihf =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl (Compat.substLifetimes σ hc) ihp ihf
  | resLoan heq hpc hpf _ _ _ ihp ihc ihf =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hpf) ihp ihc ihf
  | bot heq _ ih => subst heq; simp only [Ty.substLifetimes]; exact .bot rfl ih
  | ifThenElse heq hc _ _ ih₀ ih₁ =>
      subst heq
      simp only [Ty.substLifetimes]
      exact .ifThenElse rfl (Compat.substLifetimes σ hc) ih₀ ih₁
  | @fnPtr v n C τs τ βs heq hlen hC _ _ ihs ih =>
      subst heq
      rw [Ty.substLifetimes_fnPtr]
      refine .fnPtr (βs := βs.map σ) rfl (by simpa using hlen) ?_ (fun τ_k hk => ?_) ?_
      · rw [← LftVarConstraint.substLifetimes_openBody]
        exact LftVarConstraint.closed_substLifetimes_iff.mpr hC
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hk
        rw [← Ty.substLifetimes_openBody]
        exact ihs τ₀ hτ₀
      · rw [← Ty.substLifetimes_openBody]
        exact ih
  | variants heq _ hd hτ hV hne hlen hcomp _ ihτ ihυ =>
      subst heq
      rw [Ty.substLifetimes_variants]
      refine .variants rfl (fun τ hτ' => ?_) hd (by simpa using hτ) (by simpa using hV)
        (Variants.exists_ne_none_map_optMap hne)
        (fun n υs h => ?_) (fun n υs h k hk hk' => ?_) (fun υs hυs υ hυ => ?_)
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
        exact ihτ τ₀ hτ₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [TypeDecl.subst_field_substLifetimes_empty hk']
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hcomp n υs₀ h₀ k (by simpa using hk) hk')
      · obtain ⟨υs₀, hυs₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
        obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
        exact ihυ υs₀ hυs₀ υ₀ hυ₀

section
variable (σ : Lifetime → Lifetime) [LftRenaming σ]

omit [LftRenaming σ] in
/-- Renaming the free lifetimes preserves well-formedness. -/
theorem Ty.WellFormed.substLifetimesR {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormed D Δ) : (τ.substLifetimes σ).WellFormed D Δ := by
  induction h with
  | lit heq => subst heq; simp only [Ty.substLifetimes]; exact .lit rfl
  | var heq hv => subst heq; simp only [Ty.substLifetimes]; exact .var rfl hv
  | symbolic heq => subst heq; simp only [Ty.substLifetimes]; exact .symbolic rfl
  | tuple heq _ ih =>
      subst heq
      simp only [Ty.substLifetimes]
      refine .tupleOld rfl (fun τ hτ => ?_)
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact ih τ₀ hτ₀
  | adt heq hd hα hτ _ ih =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtOld rfl hd (by simpa using hα) (by simpa using hτ) (fun τ hτ' => ?_)
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ₀ hτ₀
  | @cons v T n τs υs T_d heq _ hd hτ hn hυ hcomp _ ihτs ihυ =>
      subst heq
      simp only [Ty.substLifetimes]
      have hft := TypeDecl.fieldTypes_substLifetimes (σ := σ)
        (rfl : T_d.fieldTypes n T_d.emptyLftArgs τs = _)
      have hemp : T_d.emptyLftArgs.map (Option.map σ) = T_d.emptyLftArgs := by
        simp [TypeDecl.emptyLftArgs]
      rw [hemp] at hft
      refine .consOld rfl (fun τ hτ' => ?_) hd (by simpa using hτ) hn (by simpa using hυ)
        (fun k hk hk' => ?_) (fun υ hυ' => ?_)
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
        exact ihτs τ₀ hτ₀
      · simp only [hft, List.getElem_map]
        exact Compat.substLifetimes σ (hcomp k (by simpa [hft] using hk) (by simpa using hk'))
      · obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ'
        exact ihυ υ₀ hυ₀
  | box heq _ ih => subst heq; simp only [Ty.substLifetimes]; exact .box rfl ih
  | mutBorrow heq hc _ _ ihp ihc =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl (Compat.substLifetimes σ hc) ihp ihc
  | shrBorrow heq _ ih =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl ih
  | mutLoan heq _ ih =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl ih
  | shrLoan heq _ ih =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl ih
  | resBorrow heq hc _ _ ihp ihf =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl (Compat.substLifetimes σ hc) ihp ihf
  | resLoan heq hpc hpf _ _ _ ihp ihc ihf =>
      subst heq
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hpf) ihp ihc ihf
  | bot heq _ ih => subst heq; simp only [Ty.substLifetimes]; exact .bot rfl ih
  | ifThenElse heq hc _ _ ih₀ ih₁ =>
      subst heq
      simp only [Ty.substLifetimes]
      exact .ifThenElse rfl (Compat.substLifetimes σ hc) ih₀ ih₁
  | @fnPtr v n C τs τ βs heq hlen hC _ _ ihs ih =>
      subst heq
      rw [Ty.substLifetimes_fnPtr]
      refine .fnPtrOld (βs := βs.map σ) rfl (by simpa using hlen) ?_ (fun τ_k hk => ?_) ?_
      · rw [← LftVarConstraint.substLifetimes_openBody]
        exact LftVarConstraint.closed_substLifetimes_iff.mpr hC
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hk
        rw [← Ty.substLifetimes_openBody]
        exact ihs τ₀ hτ₀
      · rw [← Ty.substLifetimes_openBody]
        exact ih
  | variants heq _ hd hτ hV hne hσ hlen hcomp _ ihτs ihυs =>
      subst heq hσ
      rw [Ty.substLifetimes_variants]
      refine .variants rfl (fun j hj => ?_) hd (by simpa using hτ) (by simpa using hV)
        (Variants.exists_ne_none_map_optMap hne) rfl
        (fun n υs h => ?_) (fun n υs h k hk hk' => ?_) (fun n υs h k hk => ?_)
      · simpa only [List.getElem_map] using ihτs j (by simpa using hj)
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [TypeDecl.subst_field_substLifetimes_empty hk']
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hcomp n υs₀ h₀ k (by simpa using hk) hk')
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa only [List.getElem_map] using ihυs n υs₀ h₀ k (by simpa using hk)

end

/-- `Subtype`, `SubtypeV` and `Forgettable` are mutually inductive, so this is a
    *structural* induction on the derivation. A `sizeOf`-based measure would not
    do: `Subtype-Cons-Adt` and `Subtype-Adt-Struct` compare the field values
    against the instantiated declared field types, whose size comes from `𝒟` and
    is unrelated to either compared value.

    The recursor is applied positionally (rather than through `induction … with`)
    because `Subtype` and `Forgettable` share constructor names, which `with`
    rejects as duplicate alternatives. -/
theorem AdtLftForgettable.substLifetimes
    (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {T : String} {αs : List (Option Lifetime)}
    [hσ : LftRenaming σ]
    (h : AdtLftForgettable D Γ T αs) :
    AdtLftForgettable D (LftCtx.substLifetimes σ Γ) T
      (αs.map (Option.map σ)) := by
  obtain ⟨T_d, hd, hcons⟩ := h
  refine ⟨T_d, hd, fun c hc => ?_⟩
  have h := LftLe.substLifetimesR σ (hcons c hc)
  simp only [TypeDecl.substParams_lft] at h ⊢
  simpa only [← TypeDecl.lftArg_map (f := Option.map σ) rfl] using h

theorem LftSet.filterLe_image_subst (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [hσ : LftRenaming σ] {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (Option.map σ),
      β ∈ LftSet.filterLe (LftCtx.substLifetimes σ Γ)
        (μ.map σ) (Α.image (Option.map σ)) ∨
      LftDead (LftCtx.substLifetimes σ Γ) β := by
  intro β hβ
  obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ₀
  have hv' : LftLiveOpt (LftCtx.substLifetimes σ Γ)
      (β₀.map σ) := by
    rcases β₀ with _ | b
    · exact hv.elim
    · exact LftLive.substLifetimesR σ hv
  exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv', LftLe.substLifetimesR σ hle,
    γ.map σ, Finset.mem_image_of_mem _ hγ,
    LftLe.substLifetimesR σ hβγ⟩)

theorem LftSet.filterLe_image_subset (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [hσ : LftRenaming σ] {μ : Option Lifetime} {Α : LftSet} :
    (LftSet.filterLe Γ μ Α).image (Option.map σ) ⊆
      LftSet.filterLe (LftCtx.substLifetimes σ Γ) (μ.map σ) (Α.image (Option.map σ)) := by
  intro β hβ
  obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ₀
  have hv' : LftLiveOpt (LftCtx.substLifetimes σ Γ) (β₀.map σ) := by
    rcases β₀ with _ | b
    · exact hv.elim
    · exact LftLive.substLifetimesR σ hv
  exact LftSet.mem_filterLe.mpr ⟨hv', LftLe.substLifetimesR σ hle,
    γ.map σ, Finset.mem_image_of_mem _ hγ, LftLe.substLifetimesR σ hβγ⟩

theorem LftSet.filterLe_image_subst_retarget (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [hσ : LftRenaming σ] {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (Option.map σ),
      LftDead (LftCtx.substLifetimes σ Γ) β ∨
      ∃ γ ∈ LftSet.filterLe (LftCtx.substLifetimes σ Γ) (μ.map σ)
        (Α.image (Option.map σ)),
        LftLe (LftCtx.substLifetimes σ Γ) β γ := by
  intro β hβ
  rcases LftSet.filterLe_image_subst σ β hβ with hmem | hdead
  · exact Or.inr ⟨β, hmem, LftLe.refl⟩
  · exact Or.inl hdead


/-- Lifetime renaming transports subtyping (in both modes) and forgettability;
    proven together since the judgements are mutually defined. -/
theorem subtypeMBlock_substLifetimes {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
      (h : SubtypeM D Δ Γ Α m τ τ'), (fun Γ Α m τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [LftRenaming σ],
      SubtypeM D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) m
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ Α m τ τ' h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty}
      (h : Forgettable D Δ Γ Α inside τ), (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [LftRenaming σ],
      Forgettable D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ)) Γ Α inside τ h) := by
  refine ⟨@SubtypeM.recAll D Δ
      (fun Γ Α m τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SubtypeM D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) m
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ m p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SubtypeMV D Δ (LftCtx.substLifetimes σ Γ) m p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      Forgettable D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
          ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fsubtype ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse ?fvariants,
    @Forgettable.recAll D Δ
      (fun Γ Α m τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SubtypeM D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) m
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ m p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SubtypeMV D Δ (LftCtx.substLifetimes σ Γ) m p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      Forgettable D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
          ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fsubtype ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse ?fvariants⟩
  case literalValue =>
      intro Γ Α _ v₀ v₁ lit hs ht σ hσ
      subst hs; subst ht
      simpa [Ty.substLifetimes, Literal.Val.toType] using
        (SubtypeM.literalValue (D := D) (Δ := Δ)
          (Γ := LftCtx.substLifetimes σ Γ) (Α := Α.image (Option.map σ)) rfl rfl)
  case symbolicElim =>
      intros
      rename_i hs ht hne σ hσ
      subst hs; subst ht
      simp only [Ty.substLifetimes]
      exact .symbolicElim rfl rfl hne
  case symbolicSubtype =>
      intros
      rename_i hs ht hne hsub ih σ hσ
      subst hs; subst ht
      simp only [Ty.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl hne ih
  case ifThenElse =>
      intros
      rename_i hs ht h₀ h₁ ih₀ ih₁ σ hσ
      subst hs; subst ht
      simp only [Ty.substLifetimes]
      exact .ifThenElse rfl rfl ih₀ ih₁
  case fsymbolic =>
      intros
      rename_i hs σ hσ
      subst hs
      simp only [Ty.substLifetimes]
      exact .symbolic rfl
  case fifThenElse =>
      intros
      rename_i hs h₀ h₁ ih₀ ih₁ σ hσ
      subst hs
      simp only [Ty.substLifetimes]
      exact .ifThenElse rfl ih₀ ih₁
  case resLoan =>
      intro Γ Α _ v₀ v₁ α α' β β' p p' c c' f f' hv hw ha hb hp hc hf ihp ihc ihf σ hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (LftLe.substLifetimesR σ ha) (LftLe.substLifetimesR σ hb)
        (by simpa using ihp)
        ((ihc (hσ := hσ)).mono_alpha (LftSet.filterLe_image_subset σ)) ihf
  case resBorrow =>
      intro Γ Α _ v₀ v₁ α α' β β' p p' f f' hv hw ha hb hp hf ihp ihf σ hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (LftLe.substLifetimesR σ ha) (LftLe.substLifetimesR σ hb)
        ((ihp (hσ := hσ)).mono_alpha (LftSet.filterLe_image_subset σ))
        (by simpa using ihf)
  case resLoanActivate =>
      intro Γ Α _ v₀ v₁ α β p c f hv hw hne hd hcf hfg ihfg σ hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanActivate rfl rfl hne (LftDead.substLifetimesR σ hd)
        (Compat.substLifetimes σ hcf)
        (by simpa only [Ty.substLifetimes, LftVar.map_rename_bind, Finset.image_empty] using ihfg)
  case resBorrowActivate =>
      intro Γ Α _ v₀ v₁ α β p f hv hw hne hd σ hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowActivate rfl rfl hne (LftDead.substLifetimesR σ hd)
  case resLoanDeadRight =>
      intro Γ Α _ v₀ v₁ α β p c f hv hw hne hd hpc hcf σ hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanDeadRight rfl rfl hne (LftDead.substLifetimesR σ hd)
        (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)
  case resBorrowRight =>
      intro Γ Α _ v₀ v₁ α β p f hv hw σ hσ
      subst hv; subst hw
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowRight rfl rfl
  case fresLoan =>
      intro Γ Α inside v α β p c f hv hc hf ihc ihf σ hσ
      subst hv
      have hfuture := ihf (σ := σ) (hσ := inferInstance)
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at hfuture ihc ⊢
      exact .resLoan rfl ihc hfuture
  case fresBorrow =>
      intro Γ Α inside v α β p f hv hf ih σ hσ
      subst hv
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrow rfl ih
  case refl =>
      intros
      rename_i h₀ σ hσ
      subst h₀
      exact .refl
  case transRule =>
      intros
      rename_i ih₀ ih₁ σ hσ
      exact SubtypeM.trans ih₀ ih₁
  case mutBorrow =>
      intros
      rename_i h₀ h₁ hle _ _ ihp ihc σ hσ
      subst h₀
      subst h₁
      simp only [Finset.image_empty] at ihp
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl
        (LftLe.substLifetimesR σ hle) ihp
        ((ihc (hσ := hσ)).mono_alpha (LftSet.filterLe_image_subset σ))
  case shrBorrow =>
      intros
      rename_i h₀ h₁ hle hshared ihs σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl
        (LftLe.substLifetimesR σ hle)
        (ihs (hσ := hσ))
  case mutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl
        (LftLe.substLifetimesR σ hle) ih
  case shrLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanOld rfl rfl
        (LftLe.substLifetimesR σ hle) ih
  case shrLoanSubsumed =>
      /- Subtype-SharedLoan-Subsumed: the witness `β ∈ Α` travels into the
         renamed index by `Finset.mem_image_of_mem`. -/
      intros
      rename_i h₀ h₁ hne hmem hle _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanSubsumedOld rfl rfl hne
        (Finset.mem_image_of_mem (Option.map σ) hmem)
        (LftLe.substLifetimesR σ hle) ih
  case box =>
      intros
      rename_i h₀ h₁ _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes]
      exact .box rfl rfl ih
  case tuple =>
      intros
      rename_i τs τs' h₀ h₁ hlen _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ)
        simpa only [List.getElem_map] using hcomponent)
  case bot =>
      intros
      rename_i h₀ h₁ _ hc hbot ih σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes]
      refine .botOld rfl rfl ih (Compat.substLifetimes σ hc) fun hm => ?_
      obtain ⟨τ'', rfl⟩ := hbot hm
      exact ⟨τ''.substLifetimes σ, by simp only [Ty.substLifetimes]⟩
  case mutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hne hdead _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeftOld rfl rfl hne
        (LftDead.substLifetimesR σ hdead) ih
  case shrLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hne hdead _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanDeadLeftOld rfl rfl hne
        (LftDead.substLifetimesR σ hdead) ih
  case mutLoanRightForget =>
      intros
      rename_i h₀ h₁ hne _ _ ihinner ihforget σ hσ
      subst h₀
      subst h₁
      have ihinner := ihinner (σ := σ) (hσ := inferInstance)
      rw [LftCtx.kill_substLifetimesR σ] at ihinner
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRightForgetOld rfl rfl hne ihinner ihforget
  case mutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRightOld rfl rfl ih
  case shrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRightOld rfl rfl ih
  case mutBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hne hdead _ hpc hc ih σ hσ
      subst h₀
      subst h₁
      have hc' := Compat.substLifetimes σ hc
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at hc' ⊢
      exact .mutBorrowDeadRightOld rfl rfl hne (LftDead.substLifetimesR σ hdead) ih
        (Compat.substLifetimes σ hpc) hc'
  case shrBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hne hdead _ hc ih σ hσ
      subst h₀
      subst h₁
      have hc' := Compat.substLifetimes σ hc
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at hc' ⊢
      exact .shrBorrowDeadRightOld rfl rfl hne (LftDead.substLifetimesR σ hdead) ih hc'
  case adt =>
      intros
      rename_i h₀ h₁ hd hlenα hlfts hlenτ _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtOld rfl rfl hd (by simpa)
        (fun i hi => ?_) (by simpa) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa using hi)
        simpa only [List.getElem_map] using
          LftComp.substLifetimesR σ hlft
      · have harg := ih (σ := σ) j (by simpa using hj)
        simpa only [List.getElem_map] using harg
  case cons =>
      intros
      rename_i h₀ h₁ hlenτ hargs hlenυ hsubs ihυ σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case consAdt =>
      intros
      rename_i h₀ h₁ hd hα hlenτ hargs hn hfields hlenυ hsubs ihυ harity σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .consAdtOld rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_ hn
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_) (by simpa using harity)
      · intro j hj
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case adtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hlenτ hargs hfields hlenυ hsubs ihυ harity σ hσ
      subst h₀
      subst h₁
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStructOld rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_) (by simpa using harity)
      · intro j hj
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case covariant =>
      intros
      rename_i ih σ hσ
      exact .covariant ih
  case contravariant =>
      intros
      rename_i ih σ hσ
      exact .contravariant ih
  case invariant =>
      intros
      rename_i ih ih' σ hσ
      exact .invariant ih ih'
  case fsubtype =>
      intros
      rename_i ihs ihf σ hσ
      exact .subtype ihs ihf
  case fvar =>
      intros
      rename_i hτ hconstraint σ hσ
      subst hτ
      simp only [Ty.substLifetimes]
      exact .var rfl hconstraint
  case fbox =>
      intros
      rename_i hτ _ ih σ hσ
      subst hτ
      simp only [Ty.substLifetimes]
      exact .box rfl ih
  case ftuple =>
      intros
      rename_i hτ _ ih σ hσ
      subst hτ
      simp only [Ty.substLifetimes]
      exact .tuple rfl (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ)
        simpa only [List.getElem_map] using hcomponent)
  case flit =>
      intros
      rename_i hτ σ hσ
      subst hτ
      simp only [Ty.substLifetimes]
      exact .lit rfl
  case fmutBorrow =>
      intros
      rename_i hτ _ _ ihsub ihinner σ hσ
      subst hτ
      have ihsub := ihsub (σ := σ) (hσ := inferInstance)
      rw [LftCtx.kill_substLifetimesR σ] at ihsub
      simp only [Finset.image_empty] at ihsub
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl ihsub
        ((ihinner (σ := σ) (hσ := inferInstance)).mono_alpha
          (LftSet.filterLe_image_subset σ))
  case fshrBorrow =>
      intros
      rename_i hτ σ hσ
      subst hτ
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih σ hσ
      subst hτ
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl ih
        (hallow.imp_right (LftDead.substLifetimesR σ))
  case fshrLoan =>
      /- Forgettable-SharedLoan's third disjunct travels with the index: the
         subsuming lifetime `γ ∈ Α` becomes `γ.map σ ∈ Α.image (Option.map σ)`. -/
      intros
      rename_i hτ _ hallow ih σ hσ
      subst hτ
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      have ih := ih (σ := σ) (hσ := inferInstance)
      simp only [Finset.image_insert] at ih
      refine .shrLoanOld rfl ih ?_
      rcases hallow with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (LftDead.substLifetimesR σ hdead))
      · exact Or.inr (Or.inr
          ⟨γ.map σ,
            Finset.mem_image_of_mem (Option.map σ) hγ,
            LftLe.substLifetimesR σ hle⟩)
  case fadt =>
      intros
      rename_i hτ hd hlenα hlenτ hlft _ ih σ hσ
      subst hτ
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ)
        (AdtLftForgettable.substLifetimes σ hlft)
        (fun j hj hC => ?_)
      have harg := ih (σ := σ) j (by simpa using hj) hC
      simp only [Finset.image_empty] at harg
      simpa only [List.getElem_map] using harg
  case fstruct =>
      intros
      rename_i hτ hd hlenα hlenτ hone hτf _ ih σ hσ
      subst hτ
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .structOld rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
      have hfield := ih (σ := σ) k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fcons =>
      intros
      rename_i hτ hd hlenτ hn hlenυ hfields ih σ hσ
      subst hτ
      simp only [Ty.substLifetimes]
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      have hfield := ih (σ := σ) k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fbot =>
      intros
      rename_i hτ σ hσ
      subst hτ
      simp only [Ty.substLifetimes]
      exact .bot rfl

  case fnPtr =>
      /- The opened premises are renamed along `σ`, the fresh lifetimes `β⃗`, `δ`
         becoming the fresh lifetimes `σ(β⃗)`, `σ(δ)` and the instantiations `ι⃗`
         the live lifetimes `σ(ι⃗)`. -/
      intro Γ Γ_fb Γ' Γ₃ Α _ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hγ hΓ_fb hv₀ hv₁ hlen hfr
        hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret σ hσ
      subst hΓ_fb hΓ' hΓ₃
      unfold Ty.replaceDead at hv₀ hv₁
      have hv₀' := Ty.substLifetimes_mapOpt_substDead σ Γ γ v₀
      have hv₁' := Ty.substLifetimes_mapOpt_substDead σ Γ γ v₁
      rw [hv₀, Ty.substLifetimes_fnPtr] at hv₀'
      rw [hv₁, Ty.substLifetimes_fnPtr] at hv₁'
      have hfr' := Fresh.substLifetimesR σ hfr
      rw [LftCtx.freshBelow_substLifetimesR] at hfr'
      have hext := LftCtx.extend_substLifetimesR σ (Γ.freshBelow γ) βs
        (LftVarConstraint.openFree (βs.map some) C')
      rw [LftVarConstraint.substLifetimes_openFree, LftCtx.freshBelow_substLifetimesR] at hext
      have hext₃ := LftCtx.freshBelow_substLifetimesR σ
        ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some) C')) δ
      rw [hext] at hext₃
      have hδ' := Lifetime.not_mem_substLifetimesR σ hδ
      rw [hext] at hδ'
      refine .fnPtrOld (ιs := ιs.map σ)
        (Lifetime.not_mem_substLifetimesR σ hγ) rfl hv₀'.symm hv₁'.symm
        (by simpa only [List.length_map] using hlen) hfr' ?_ rfl hδ' rfl
        (by simpa only [List.length_map] using hιlen) ?_ ?_ ?_ ?_ ?_
      · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
        exact hC'
      · intro ι hι
        obtain ⟨ι₀, hι₀, rfl⟩ := List.mem_map.mp hι
        rw [← hext₃]
        exact LftLive.substLifetimesR σ (hιlive ι₀ hι₀)
      · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
        exact hC
      · intro c hc
        rw [← LftVarConstraint.substLifetimes_openFree] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
        rw [← hext₃]
        exact LftLe.substLifetimesR σ (hsat c₀ hc₀)
      · intro k hk
        have hk' : k < τs.length := by simpa only [List.length_map] using hk
        have ih := ihargs k hk' (σ := σ) (hσ := hσ)
        rw [hext₃, Ty.substLifetimes_openBody, Ty.substLifetimes_openBody,
          Finset.image_empty] at ih
        simpa only [List.getElem_map] using ih
      · have ih := ihret (σ := σ) (hσ := hσ)
        rw [hext₃, Ty.substLifetimes_openBody, Ty.substLifetimes_openBody,
          Finset.image_empty] at ih
        exact ih
  case ffnPtr =>
      intros
      rename_i hv σ hσ
      subst hv
      simp only [Ty.substLifetimes]
      exact .fnPtr rfl
  case sharedResLoan =>
      intros
      rename_i hv hw ha hb hp hc hf ihc ihf σ hσ
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .sharedResLoan rfl rfl rfl (LftLe.substLifetimesR σ ha) (LftLe.substLifetimesR σ hb)
        (Compat.substLifetimes σ hp)
        ((ihc (hσ := hσ)).mono_alpha (LftSet.filterLe_image_subset σ)) ihf
  case sharedResLoanActivate =>
      intros
      rename_i hv hw hd hpc hcf σ _
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .sharedResLoanActivate rfl rfl rfl (LftDead.substLifetimesR σ hd)
        (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)
  case sharedBot =>
      intros
      rename_i h₀ h₁ hc σ _
      subst_vars
      simp only [Ty.substLifetimes]
      exact .sharedBotOld rfl rfl rfl (Compat.substLifetimes σ hc)
  case sharedMutBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hdead hc σ _
      subst_vars
      have hc' := Compat.substLifetimes σ hc
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at hc' ⊢
      exact .sharedMutBorrowDeadRightOld rfl rfl rfl (LftDead.substLifetimesR σ hdead) hc'
  case sharedShrBorrowDeadRight =>
      intros
      rename_i h₀ h₁ hdead hc σ _
      subst_vars
      have hc' := Compat.substLifetimes σ hc
      simp only [Ty.substLifetimes, LftVar.map_rename_bind] at hc' ⊢
      exact .sharedShrBorrowDeadRightOld rfl rfl rfl (LftDead.substLifetimesR σ hdead) hc'
  case sharedShrLoanLeft =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .sharedShrLoanLeftOld rfl rfl rfl ih
  case sharedMutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      have ih := ih (σ := σ) (hσ := inferInstance)
      rw [LftCtx.kill_substLifetimesR σ] at ih
      simp only [Ty.substLifetimes, LftVar.map_rename_bind]
      exact .sharedMutLoanRightOld rfl rfl rfl ih
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hlenτ harity hargs hV hV' hne hnone hlenυ _ hσd hlen'
        hcomp ih σ hσ
      subst h₀ h₁ hσd
      rw [Ty.substLifetimes_variants, Ty.substLifetimes_variants]
      refine .variants rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
        (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
        (Variants.exists_ne_none_map_optMap hne) (fun n hn => ?_)
        (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
        (fun n υs' h k hk hk' => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
        exact hnone n hn
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlenυ n υs₀ υs₀' ⟨h₀, h₀'⟩
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa only [List.getElem_map] using
          ih n υs₀ υs₀' ⟨h₀, h₀'⟩ k (by simpa using hk) (by simpa using hk') (σ := σ)
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀', h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        rw [TypeDecl.subst_field_substLifetimes_empty hk']
        simpa only [List.getElem_map] using Compat.substLifetimes σ
          (hcomp n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₀'⟩ k (by simpa using hk) hk')
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hV hn hnone σ hσ
      subst h₀ h₁
      rw [Ty.substLifetimes_variants]
      simp only [Ty.substLifetimes]
      refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
      · rw [Variants.lookup_map_optMap, hn]
        rfl
      · rw [Variants.lookup_map_optMap, hnone n' hn']
        rfl
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ υs _ _ h₀ h₁ hd hV hlenτ hargs hn hnone hlenυ _ ih σ hσ
      subst h₀ h₁
      rw [Ty.substLifetimes_variants]
      simp only [Ty.substLifetimes]
      refine .variantsCons (υs := υs.map (·.substLifetimes σ)) rfl rfl hd
        (by simpa using hV) (by simpa using hlenτ) (fun j hj => ?_) ?_ (fun n' hn' => ?_)
            (by simpa using hlenυ) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · rw [Variants.lookup_map_optMap, hn]
        rfl
      · rw [Variants.lookup_map_optMap, hnone n' hn']
        rfl
      · simpa only [List.getElem_map] using ih k (by simpa using hk) (σ := σ)
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd hα hlenτ harity hargs hV hne hσd hlen _ ih σ hσ
      subst h₀ h₁ hσd
      rw [Ty.substLifetimes_variants]
      simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (by simpa using harity) (fun j hj => ?_) (by simpa using hV)
        (Variants.exists_ne_none_map_optMap hne) rfl (fun n υs h => ?_)
        (fun n υs h k hk hk' => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [TypeDecl.subst_field_substLifetimes hk']
        simpa only [List.getElem_map] using ih n υs₀ h₀ k (by simpa using hk) hk' (σ := σ)
  case fvariants =>
      intro _ _ _ _ _ _ _ _ he hd hτ hV hlen _ ih σ hσ
      subst he
      rw [Ty.substLifetimes_variants]
      refine .variants rfl hd (by simpa using hτ) (by simpa using hV) (fun n υs h => ?_)
        (fun n υs h k hk => ?_)
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀
      · obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa only [List.getElem_map] using ih n υs₀ h₀ k (by simpa using hk) (σ := σ)


/-! ### Choosing other fresh lifetimes for a function-pointer premise -/

/-- Lifetime renaming transports shared subtyping, subtyping and
    forgettability. -/
theorem subtypeBlock_substLifetimes {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {τ τ' : Ty} (h : SharedSubtype D Δ Γ τ τ'),
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [LftRenaming σ],
      SharedSubtype D Δ (LftCtx.substLifetimes σ Γ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ τ τ' h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty}
      (h : Subtype D Δ Γ Α τ τ'), (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [LftRenaming σ],
      Subtype D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ Α τ τ' h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty}
      (h : Forgettable D Δ Γ Α inside τ), (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [LftRenaming σ],
      Forgettable D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ)) Γ Α inside τ h) := by
  refine ⟨fun h σ _ => ?_, fun h σ _ => subtypeMBlock_substLifetimes.1 h,
    fun h σ _ => subtypeMBlock_substLifetimes.2 h⟩
  have h' := subtypeMBlock_substLifetimes.1 h (σ := σ)
  simpa only [Finset.image_empty] using h'


/-- Weakening is invariant under renaming along a permutation. -/
theorem Ctx.Le.substLifetimes (ρ : Equiv.Perm Lifetime) {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ') :
    Ctx.Le (Γ.substLifetimes ρ) (Γ'.substLifetimes ρ) := by
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · rw [LftCtx.substLifetimes_constraints', Finset.mem_image] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact LftLe.substLifetimes ρ (a := some c₀.shorter) (b := some c₀.longer)
      (h.1 c₀ hc₀)
  · have hx' : ¬ LftLive Γ (ρ.symm x) := fun hl =>
      hx (by simpa using (LftLive.substLifetimes_iff ρ).mpr hl)
    have := (h.2 _ hx').substLifetimes ρ
    simpa [LftVar.rename] using this

/-- The lifetimes of the components of a function pointer are lifetimes of the
    pointer. -/
theorem Ty.lifetimes_fnPtr_components {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} :
    (∀ x ∈ LftVarConstraint.lifetimes C, x ∈ (Ty.fnPtr n C τs τ).lifetimes) ∧
      (∀ τ' ∈ τs, ∀ x ∈ τ'.lifetimes, x ∈ (Ty.fnPtr n C τs τ).lifetimes) ∧
      (∀ x ∈ τ.lifetimes, x ∈ (Ty.fnPtr n C τs τ).lifetimes) := by
  simp only [Ty.lifetimes, Finset.mem_union]
  exact ⟨fun x hx => Or.inl (Or.inl hx),
    fun τ' hτ' x hx => Or.inl (Or.inr (Tys.mem_foldl_lifetimes hτ' hx)),
    fun x hx => Or.inr hx⟩

/-- A permutation fixing the lifetimes of constraints leaves them unchanged. -/
theorem LftVarConstraint.substLifetimes_eq_self {f : Lifetime → Lifetime}
    {C : List LftVarConstraint} (h : ∀ x ∈ LftVarConstraint.lifetimes C, f x = x) :
    LftVarConstraint.substLifetimes f C = C := by
  simp only [LftVarConstraint.substLifetimes]
  rw [LftVarConstraint.map_rename_congr (g := id) C h]
  simp [LftVar.rename_id_fun]

/-- The data of a fresh renaming of the binder of two function pointers: the
    lifetimes `β⃗` (fresh for `Γ` and the pointers) can be exchanged with lifetimes
    `β⃗'` fresh for another context `Γ''` too, along a permutation fixing the
    context `Γ` and the pointers. -/
theorem fnPtr_swap_fresh {Γ Γ'' : LftCtx} {n : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Ty} {τ τ' : Ty} {βs : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes ∪
      (Ty.fnPtr n C' τs' τ').lifetimes)) :
    ∃ (βs' : List Lifetime) (ρ : Equiv.Perm Lifetime),
      Fresh n βs' (Γ''.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes ∪
        (Ty.fnPtr n C' τs' τ').lifetimes) ∧
      βs.map ρ = βs' ∧
      (∀ x ∈ Γ.lifetimes, ρ x = x) ∧
      (∀ x ∈ (Ty.fnPtr n C τs τ).lifetimes, ρ x = x) ∧
      (∀ x ∈ (Ty.fnPtr n C' τs' τ').lifetimes, ρ x = x) ∧
      (∀ β ∈ βs', β ∉ Γ''.lifetimes) := by
  obtain ⟨hlenβ, hndβ, hdisjβ⟩ := hfr
  have hβ : ∀ β ∈ βs, β ∉ Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes ∪
      (Ty.fnPtr n C' τs' τ').lifetimes := by
    intro β hβ hX
    have : β ∈ βs.toFinset ∩ _ := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, hX⟩
    rw [hdisjβ] at this
    exact Finset.notMem_empty _ this
  obtain ⟨βs', hlen', hnd', hfr'⟩ := Lifetime.exists_fresh_list
    (Γ''.lifetimes ∪ Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes ∪
      (Ty.fnPtr n C' τs' τ').lifetimes ∪ βs.toFinset) n
  have hdisj : ∀ β ∈ βs, β ∉ βs' := fun β hβ hβ' =>
    hfr' β hβ' (Finset.mem_union_right _ (List.mem_toFinset.mpr hβ))
  have hfix : ∀ x, (x ∈ Γ.lifetimes ∨ x ∈ (Ty.fnPtr n C τs τ).lifetimes ∨
      x ∈ (Ty.fnPtr n C' τs' τ').lifetimes) → Lifetime.swapList βs βs' x = x := by
    intro x hx
    apply Lifetime.swapList_fix
    · intro hxβ
      apply hβ x hxβ
      rcases hx with hx | hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      · exact Finset.mem_union_right _ hx
    · intro hxβ'
      apply hfr' x hxβ'
      rcases hx with hx | hx | hx
      · simp [hx]
      · simp [hx]
      · simp [hx]
  refine ⟨βs', Lifetime.swapList βs βs', ⟨hlen', hnd', ?_⟩,
    Lifetime.swapList_map hndβ hnd' hdisj (by omega),
    fun x hx => hfix x (Or.inl hx), fun x hx => hfix x (Or.inr (Or.inl hx)),
    fun x hx => hfix x (Or.inr (Or.inr hx)),
    fun β hβ hΓ => hfr' β hβ (by simp [hΓ])⟩
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_union, Finset.notMem_empty,
    iff_false, not_and]
  intro hx hX
  apply hfr' x hx
  rcases hX with (hX | hX) | hX
  · simp [hX]
  · simp [hX]
  · simp [hX]

/-- Shared subtyping is invariant under renaming along a permutation. -/
theorem SharedSubtype.substLifetimesR {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Ty} (σ : Lifetime → Lifetime) [LftRenaming σ]
    (h : SharedSubtype D Δ Γ τ τ') :
    SharedSubtype D Δ (LftCtx.substLifetimes σ Γ) (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).1 h

/-- Forgettability is invariant under renaming along a permutation. -/
theorem Forgettable.substLifetimesR {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Ty} (σ : Lifetime → Lifetime) [LftRenaming σ]
    (h : Forgettable D Δ Γ Α inside τ) :
    Forgettable D Δ (LftCtx.substLifetimes σ Γ) (Α.image (Option.map σ)) inside
      (τ.substLifetimes σ) :=
  (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.2 h

end BorrowCheck.BC

end
