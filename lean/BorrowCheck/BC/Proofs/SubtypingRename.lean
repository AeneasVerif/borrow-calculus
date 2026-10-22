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
    {βs : List Lifetime} {τ : Value}
    (h : Fresh n βs (Γ.lifetimes ∪ τ.allLifetimes)) :
    Fresh n (βs.map ρ) ((Γ.substLifetimes ρ).lifetimes ∪ (τ.substLifetimes ρ).allLifetimes) := by
  have := h.substLifetimes ρ
  rwa [Finset.image_union, ← LftCtx.lifetimes_substLifetimes,
    ← Value.allLifetimes_substLifetimes] at this

section perm
variable (ρ : Equiv.Perm Lifetime)

/-! ### `callable` -/

/-- Callability is invariant under renaming along a permutation. -/
theorem Value.Callable.substLifetimes {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (τ : Value), τ.Callable D Δ → (τ.substLifetimes ρ).Callable D Δ := by
  intro τ h
  induction h with
  | lit heq => subst heq; simp only [Value.substLifetimes]; exact .lit rfl
  | var heq hv => subst heq; simp only [Value.substLifetimes]; exact .var rfl hv
  | tuple heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      simpa only [List.getElem_map] using ih i (by simpa using hi))
  | mutBorrow heq _ _ ihp ihc =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl ihp ihc
  | shrBorrow heq _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl ih
  | box heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .box rfl ih
  | adt heq hd hc _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    exact .adt rfl hd hc
      (fun j hj => by
        simpa only [List.getElem_map] using ih j (by simpa using hj))
  | cons heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .cons rfl (fun k hk => by
      simpa only [List.getElem_map] using ih k (by simpa using hk))
  | @fnPtr v n C τs τ βs heq hfr _ _ ihs ih =>
    subst heq
    rw [Value.substLifetimes_fnPtr]
    refine .fnPtr (βs := βs.map ρ) rfl ?_ (fun i hi => ?_) ?_
    · rw [← Value.substLifetimes_fnPtr, Value.allLifetimes_substLifetimes]
      exact hfr.substLifetimes ρ
    · have hi' : i < τs.length := by simpa using hi
      rw [List.getElem_map, ← Value.substLifetimes_openBody]
      exact ihs i hi'
    · rw [← Value.substLifetimes_openBody]
      exact ih

end perm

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

/-- `callable` is invariant under renaming. -/
theorem Value.Callable.substLifetimesR {D : DeclCtx} {Δ : TyVarCtx}
    {τ : Value} (h : τ.Callable D Δ) :
    (τ.substLifetimes σ).Callable D Δ :=
  Value.Callable.substLifetimes (LftRenaming.perm σ) τ h

theorem LftComp.substLifetimesR {Γ : LftCtx} {p : Variance} {α β : Option Lifetime}
    (h : LftComp Γ p α β) :
    LftComp (LftCtx.substLifetimes σ Γ) p (α.map σ) (β.map σ) := by
  cases p with
  | covariant => exact LftLe.substLifetimesR σ h
  | contravariant => exact LftLe.substLifetimesR σ h
  | invariant => exact ⟨LftLe.substLifetimesR σ h.1, LftLe.substLifetimesR σ h.2⟩

theorem LftCtx.kill_substLifetimesR (Γ : LftCtx) (a : Option Lifetime) :
    LftCtx.substLifetimes σ (Γ.kill a) =
      (LftCtx.substLifetimes σ Γ).kill (a.map σ) :=
  LftCtx.kill_substLifetimes (LftRenaming.perm σ) Γ a

theorem LftCtx.extend_substLifetimesR (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) :
    LftCtx.substLifetimes σ (Γ.extend βs C) =
      (LftCtx.substLifetimes σ Γ).extend (βs.map σ) (LftOptConstraint.substLifetimes σ C) :=
  LftCtx.extend_substLifetimes (LftRenaming.perm σ) Γ βs C

theorem Fresh.substLifetimesR {n : Nat} {βs : List Lifetime} {Γ : LftCtx} {a b : Value}
    (h : Fresh n βs (Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes)) :
    Fresh n (βs.map σ) ((LftCtx.substLifetimes σ Γ).lifetimes ∪
      (a.substLifetimes σ).allLifetimes ∪ (b.substLifetimes σ).allLifetimes) := by
  have := Fresh.substLifetimes (LftRenaming.perm σ) h
  rw [Finset.image_union, Finset.image_union] at this
  rw [Value.allLifetimes_substLifetimes, Value.allLifetimes_substLifetimes,
    show LftCtx.substLifetimes σ Γ = LftCtx.substLifetimes (LftRenaming.perm σ) Γ from rfl,
    LftCtx.lifetimes_substLifetimes]
  exact this

theorem LftDead.substLifetimesR_iff {Γ : LftCtx} {a : Option Lifetime} :
    LftDead (LftCtx.substLifetimes σ Γ) (a.map σ) ↔ LftDead Γ a := by
  rcases a with _ | a
  · exact ⟨fun _ => .empty, fun _ => .empty⟩
  · constructor
    · rintro ⟨h⟩
      exact .mem fun hl => h (LftLive.substLifetimesR σ hl)
    · exact LftDead.substLifetimesR σ

/-- **R1** (renaming): `replace_dead(Γ, γ, ·)` commutes with a permutation of the lifetimes. -/
theorem LftCtx.substDead_substLifetimesR (Γ : LftCtx) (γ : Lifetime) (a : Option Lifetime) :
    (LftCtx.substLifetimes σ Γ).substDead (σ γ) (a.map σ) = (Γ.substDead γ a).map σ := by
  unfold LftCtx.substDead
  by_cases h : LftDead Γ a
  · rw [if_pos ((LftDead.substLifetimesR_iff σ).mpr h), if_pos h]
    rfl
  · rw [if_neg (fun h' => h ((LftDead.substLifetimesR_iff σ).mp h')), if_neg h]

/-- **R1** (renaming), on types. -/
theorem Value.substLifetimes_mapOpt_substDead (Γ : LftCtx) (γ : Lifetime) (v : Value) :
    (v.mapOptLifetimes (Γ.substDead γ)).substLifetimes σ =
      (v.substLifetimes σ).mapOptLifetimes ((LftCtx.substLifetimes σ Γ).substDead (σ γ)) := by
  rw [Value.substLifetimes_eq_mapOpt, Value.substLifetimes_eq_mapOpt,
    Value.mapOptLifetimes_comp, Value.mapOptLifetimes_comp]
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
theorem Lifetime.not_mem_substLifetimesR {γ : Lifetime} {Γ : LftCtx} {a b : Value}
    (h : γ ∉ Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) :
    σ γ ∉ (LftCtx.substLifetimes σ Γ).lifetimes ∪
      (a.substLifetimes σ).allLifetimes ∪ (b.substLifetimes σ).allLifetimes := by
  have hf : Fresh 1 [γ] (Γ.lifetimes ∪ a.allLifetimes ∪ b.allLifetimes) := by
    refine ⟨rfl, List.nodup_singleton _, ?_⟩
    ext x
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_inter,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    exact h
  have := (Fresh.substLifetimesR σ hf).not_mem (List.mem_singleton_self _)
  simpa only [List.map_cons, List.map_nil] using this

end


theorem Compat.substLifetimes
    (σ : Lifetime → Lifetime) {τ τ' : Value}
    (h : Compat D τ τ') :
    Compat D (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  induction h with
  | literalValue hs ht =>
      subst hs; subst ht
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (Compat.literalValue (D := D) rfl rfl)
  | symbolic hv hc ih =>
      subst hv
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolic rfl ih
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      simpa only [Value.substLifetimes] using Compat.ifThenElse rfl ih₀ ih₁
  | resLoan hv hpc hcf hc ihpc ihcf ih =>
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl ihpc ihcf ih
  | resBorrow hv hc ih =>
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrow rfl ih
  | refl h => subst h; exact .refl rfl
  | symm _ ih => exact .symm ih
  | trans _ _ ih₀ ih₁ => exact .trans ih₀ ih₁
  | tuple h₀ h₁ hlen hcomponents ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi)
        simpa only [List.getElem_map] using hcomponent)
  | @fnPtr _ _ _ _ _ _ _ _ _ _ γs γs' h₀ h₁ hγ hγ' hlen hC hC' hcomps hτ ihs ih =>
      subst_vars
      rw [Value.substLifetimes_fnPtr, Value.substLifetimes_fnPtr]
      refine .fnPtr rfl rfl (γs := γs.map σ) (γs' := γs'.map σ) (by simp) (by simp) (by simpa)
        ?_ ?_ (fun i hi => ?_) ?_
      · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
        exact hC
      · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
        exact hC'
      · have hcomponent := ihs i (by simpa using hi)
        simpa only [List.getElem_map, Value.substLifetimes_openBody] using hcomponent
      · simpa only [Value.substLifetimes_openBody] using ih
  | mutBorrow h₀ h₁ _ _ ih₀ ih₁ =>
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl ih₀ ih₁
  | shrBorrow h₀ h₁ _ ih =>
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl ih
  | box h₀ h₁ _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .box rfl rfl ih
  | mutLoan h₀ _ ih =>
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl ih
  | shrLoan h₀ _ ih =>
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl ih
  | bot h₀ _ ih =>
      subst_vars
      simp only [Value.substLifetimes]
      exact .bot rfl ih
  | adt h₀ h₁ hlenα hlen hargs ih =>
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      exact .adt rfl rfl (by simpa) (by simpa) (fun j hj => by
        have harg := ih j (by simpa using hj)
        simpa only [List.getElem_map] using harg)
  | consAdt h₀ h₁ hd hα hlenτ hargs hn hτf hlenυ hfields ihargs ihfields =>
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (fun j hj => ?_) hn
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) rfl)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using ihargs j (by simpa using hj)
      · have hfield := ihfields k (by simpa using hk)
        simpa only [List.getElem_map] using hfield


/-- Renaming the free lifetimes of the empty lifetime context. -/
theorem LftCtx.substLifetimes_empty (σ : Lifetime → Lifetime) :
    LftCtx.substLifetimes σ LftCtx.empty = LftCtx.empty := by
  simp [LftCtx.substLifetimes, LftCtx.empty]

/-- Renaming the free lifetimes preserves well-formed layouts. -/
theorem Value.WellFormedLayout.substLifetimes (σ : Lifetime → Lifetime) {Δ : TyVarCtx}
    {τ : Value} (h : τ.WellFormedLayout D Δ) : (τ.substLifetimes σ).WellFormedLayout D Δ := by
  induction h with
  | lit heq => subst heq; simp only [Value.substLifetimes]; exact .lit rfl
  | var heq hv => subst heq; simp only [Value.substLifetimes]; exact .var rfl hv
  | symbolic heq => subst heq; simp only [Value.substLifetimes]; exact .symbolic rfl
  | tuple heq _ ih =>
      subst heq
      simp only [Value.substLifetimes]
      refine .tuple rfl (fun τ hτ => ?_)
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact ih τ₀ hτ₀
  | adt heq hd hα hτ _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl hd (by simpa using hα) (by simpa using hτ) (fun τ hτ' => ?_)
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ₀ hτ₀
  | @cons v T n τs υs T_d heq _ hd hτ hn hυ hcomp _ ihτ ihυ =>
      subst heq
      simp only [Value.substLifetimes]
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
  | box heq _ ih => subst heq; simp only [Value.substLifetimes]; exact .box rfl ih
  | mutBorrow heq hc _ _ ihp ihc =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl (Compat.substLifetimes σ hc) ihp ihc
  | shrBorrow heq _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl ih
  | mutLoan heq _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl ih
  | shrLoan heq _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl ih
  | resBorrow heq hc _ _ ihp ihf =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl (Compat.substLifetimes σ hc) ihp ihf
  | resLoan heq hpc hpf _ _ _ ihp ihc ihf =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hpf) ihp ihc ihf
  | bot heq _ ih => subst heq; simp only [Value.substLifetimes]; exact .bot rfl ih
  | ifThenElse heq hc _ _ ih₀ ih₁ =>
      subst heq
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl (Compat.substLifetimes σ hc) ih₀ ih₁
  | @fnPtr v n C τs τ βs heq hlen hC _ _ ihs ih =>
      subst heq
      rw [Value.substLifetimes_fnPtr]
      refine .fnPtr (βs := βs.map σ) rfl (by simpa using hlen) ?_ (fun τ_k hk => ?_) ?_
      · rw [← LftVarConstraint.substLifetimes_openBody]
        exact LftVarConstraint.closed_substLifetimes_iff.mpr hC
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hk
        rw [← Value.substLifetimes_openBody]
        exact ihs τ₀ hτ₀
      · rw [← Value.substLifetimes_openBody]
        exact ih

section
variable (σ : Lifetime → Lifetime) [LftRenaming σ]

/-- Renaming the free lifetimes along a permutation preserves well-formedness. -/
theorem Value.WellFormed.substLifetimesR {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormed D Δ) : (τ.substLifetimes σ).WellFormed D Δ := by
  have hcsR : ∀ x : Value, x.Callable D Δ →
      (x.substLifetimes σ).Callable D Δ :=
    fun _ hx => Value.Callable.substLifetimesR σ hx
  induction h with
  | lit heq => subst heq; simp only [Value.substLifetimes]; exact .lit rfl
  | var heq hv => subst heq; simp only [Value.substLifetimes]; exact .var rfl hv
  | symbolic heq => subst heq; simp only [Value.substLifetimes]; exact .symbolic rfl
  | tuple heq _ ih =>
      subst heq
      simp only [Value.substLifetimes]
      refine .tuple rfl (fun τ hτ => ?_)
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
      exact ih τ₀ hτ₀
  | adt heq hd hα hτ _ hcs ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl hd (by simpa using hα) (by simpa using hτ) (fun τ hτ' => ?_)
        (fun j hj hcj => ?_)
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
        exact ih τ₀ hτ₀
      · simp only [List.getElem_map]
        exact hcsR _ (hcs j (by simpa using hj) hcj)
  | @cons v T n τs υs T_d heq _ hd hτ hn hυ hcomp _ ihτs ihυ =>
      subst heq
      simp only [Value.substLifetimes]
      have hft := TypeDecl.fieldTypes_substLifetimes (σ := σ)
        (rfl : T_d.fieldTypes n T_d.emptyLftArgs τs = _)
      have hemp : T_d.emptyLftArgs.map (Option.map σ) = T_d.emptyLftArgs := by
        simp [TypeDecl.emptyLftArgs]
      rw [hemp] at hft
      refine .cons rfl (fun τ hτ' => ?_) hd (by simpa using hτ) hn (by simpa using hυ)
        (fun k hk hk' => ?_) (fun υ hυ' => ?_)
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
        exact ihτs τ₀ hτ₀
      · simp only [hft, List.getElem_map]
        exact Compat.substLifetimes σ (hcomp k (by simpa [hft] using hk) (by simpa using hk'))
      · obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ'
        exact ihυ υ₀ hυ₀
  | box heq _ ih => subst heq; simp only [Value.substLifetimes]; exact .box rfl ih
  | mutBorrow heq hc _ _ ihp ihc =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl (Compat.substLifetimes σ hc) ihp ihc
  | shrBorrow heq _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl ih
  | mutLoan heq _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl ih
  | shrLoan heq _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl ih
  | resBorrow heq hc _ _ ihp ihf =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl (Compat.substLifetimes σ hc) ihp ihf
  | resLoan heq hpc hpf _ _ _ ihp ihc ihf =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hpf) ihp ihc ihf
  | bot heq _ ih => subst heq; simp only [Value.substLifetimes]; exact .bot rfl ih
  | ifThenElse heq hc _ _ ih₀ ih₁ =>
      subst heq
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl (Compat.substLifetimes σ hc) ih₀ ih₁
  | @fnPtr v n C τs τ βs heq hcs hlen hC _ _ ihs ih =>
      subst heq
      have hcs' := hcsR _ hcs
      rw [Value.substLifetimes_fnPtr] at hcs' ⊢
      refine .fnPtr (βs := βs.map σ) rfl hcs' (by simpa using hlen) ?_ (fun τ_k hk => ?_) ?_
      · rw [← LftVarConstraint.substLifetimes_openBody]
        exact LftVarConstraint.closed_substLifetimes_iff.mpr hC
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hk
        rw [← Value.substLifetimes_openBody]
        exact ihs τ₀ hτ₀
      · rw [← Value.substLifetimes_openBody]
        exact ih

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
  obtain ⟨T_d, hd, αs', hlen, hcomp, hcons⟩ := h
  refine ⟨T_d, hd, αs'.map (Option.map σ), by simpa only [List.length_map],
    fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using
      LftComp.substLifetimesR σ (hcomp i hi)
  · simpa only [← TypeDecl.lftArg_map (f := Option.map σ) rfl] using
      LftLe.substLifetimesR σ (hcons c hc)

theorem LftSet.filterLe_image_subst (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [hσ : LftRenaming σ] {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (Option.map σ),
      β ∈ LftSet.filterLe (LftCtx.substLifetimes σ Γ)
        (μ.map σ) (Α.image (Option.map σ)) ∨
      LftDead (LftCtx.substLifetimes σ Γ) β := by
  intro β hβ
  obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ₀
  have hv' : LftLiveNonempty (LftCtx.substLifetimes σ Γ)
      (β₀.map σ) := by
    rcases β₀ with _ | b
    · exact hv.elim
    · exact LftLive.substLifetimesR σ hv
  exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv', LftLe.substLifetimesR σ hle,
    γ.map σ, Finset.mem_image_of_mem _ hγ,
    LftLe.substLifetimesR σ hβγ⟩)

theorem LftSet.filterLe_image_subst_retarget (σ : Lifetime → Lifetime)
    {Γ : LftCtx} [hσ : LftRenaming σ] {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (Option.map σ),
      LftDead (LftCtx.substLifetimes σ Γ) β ∨
      ∃ γ ∈ LftSet.filterLe (LftCtx.substLifetimes σ Γ) (μ.map σ)
        (Α.image (Option.map σ)),
        LftLe (LftCtx.substLifetimes σ Γ) β γ := by
  intro β hβ
  rcases LftSet.filterLe_image_subst σ β hβ with hmem | hdead
  · exact Or.inr ⟨β, hmem, LftLe.refl rfl⟩
  · exact Or.inl hdead


/-- Lifetime renaming transports shared subtyping, subtyping and
    forgettability; proven together since the judgements are mutually
    defined (`Subtype-SharedBorrow` has a shared subtyping premise). -/
theorem subtypeBlock_substLifetimes {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ'),
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [LftRenaming σ],
      SharedSubtype D Δ (LftCtx.substLifetimes σ Γ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ τ τ' h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {τ τ' : Value}
      (h : Subtype D Δ Γ Α τ τ'), (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [LftRenaming σ],
      Subtype D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ)) Γ Α τ τ' h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Value}
      (h : Forgettable D Δ Γ Α inside τ), (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [LftRenaming σ],
      Forgettable D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ)) Γ Α inside τ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SharedSubtype D Δ (LftCtx.substLifetimes σ Γ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SharedSubtypeV D Δ (LftCtx.substLifetimes σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      Subtype D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SubtypeV D Δ (LftCtx.substLifetimes σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      Forgettable D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse,
    @Subtype.rec D Δ
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SharedSubtype D Δ (LftCtx.substLifetimes σ Γ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SharedSubtypeV D Δ (LftCtx.substLifetimes σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      Subtype D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SubtypeV D Δ (LftCtx.substLifetimes σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      Forgettable D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse,
    @Forgettable.rec D Δ
      (fun Γ τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SharedSubtype D Δ (LftCtx.substLifetimes σ Γ)
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SharedSubtypeV D Δ (LftCtx.substLifetimes σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      Subtype D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ))
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ p τ τ' _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      SubtypeV D Δ (LftCtx.substLifetimes σ Γ) p
        (τ.substLifetimes σ) (τ'.substLifetimes σ))
      (fun Γ Α inside τ _ =>
      ∀ {σ : Lifetime → Lifetime} [hσ : LftRenaming σ],
      Forgettable D Δ (LftCtx.substLifetimes σ Γ)
        (Α.image (Option.map σ)) inside (τ.substLifetimes σ))
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse⟩
  case sLiteralValue =>
      intros
      rename_i hs ht σ _
      subst hs; subst ht
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (SharedSubtype.literalValue (D := D) (Δ := Δ)
          (Γ := LftCtx.substLifetimes σ _) rfl rfl)
  case sSymbolicElim =>
      intros
      rename_i hs ht σ _
      subst hs; subst ht
      simp only [Value.substLifetimes]
      exact .symbolicElim rfl rfl
  case sSymbolicSubtype =>
      intros
      rename_i hs ht hsub ih σ _
      subst hs; subst ht
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  case sIfThenElse =>
      intros
      rename_i hs ht h₀ h₁ ih₀ ih₁ σ _
      subst hs; subst ht
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl rfl ih₀ ih₁
  case sResLoan =>
      intros
      rename_i hv hw ha hb hp hwp hc hf ihc ihf σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (LftLe.substLifetimesR σ ha) (LftLe.substLifetimesR σ hb)
        (Compat.substLifetimes σ hp) (hwp.substLifetimesR σ) ihc ihf
  case sResBorrow =>
      intros
      rename_i hv hw ha hb _ _ hwf ihp ihf σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (LftLe.substLifetimesR σ ha) (LftLe.substLifetimesR σ hb)
        ihp ihf (hwf.substLifetimesR σ)
  case sResLoanActivate =>
      intros
      rename_i hv hw hd hpc hcf σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanActivate rfl rfl (LftDead.substLifetimesR σ hd)
        (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)
  case sResBorrowActivate =>
      intros
      rename_i hv hw hd σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowActivate rfl rfl (LftDead.substLifetimesR σ hd)
  case sResLoanDeadRight =>
      intros
      rename_i hv hw hd hpc hcf hwp hwc σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanDeadRight rfl rfl (LftDead.substLifetimesR σ hd)
        (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)
        (hwp.substLifetimesR σ) (hwc.substLifetimesR σ)
  case sResBorrowRight =>
      intros
      rename_i hv hw σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowRight rfl rfl
  case sRefl =>
      intros
      rename_i heq σ _
      subst_vars
      exact .refl rfl
  case sTransRule =>
      intros
      rename_i h₀ h₁ ih₀ ih₁ σ _
      exact .transRule ih₀ ih₁
  case sMutBorrow =>
      intros
      rename_i h₀ h₁ hle _ hwf _ ihp ih σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl
        (LftLe.substLifetimesR σ hle) ihp (hwf.substLifetimesR σ) ih
  case sShrBorrow =>
      intros
      rename_i h₀ h₁ hle _ ih σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl
        (LftLe.substLifetimesR σ hle) ih
  case sMutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl
        (LftLe.substLifetimesR σ hle) ih
  case sShrLoan =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl rfl ih
  case sBox =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [Value.substLifetimes]
      exact .box rfl rfl ih
  case sTuple =>
      intros
      rename_i h₀ h₁ hlen hcomponents ih σ _
      subst_vars
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ)
        simpa only [List.getElem_map] using hcomponent)
  case sBot =>
      intros
      rename_i h₀ h₁ hc hwf σ _
      subst_vars
      simp only [Value.substLifetimes]
      exact .bot rfl rfl (Compat.substLifetimes σ hc) (hwf.substLifetimesR σ)
  case sMutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeft rfl rfl
        (LftDead.substLifetimesR σ hdead) ih
  case sShrLoanLeft =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanLeft rfl rfl ih
  case sMutLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      have ih := ih (σ := σ) (hσ := inferInstance)
      rw [LftCtx.kill_substLifetimesR σ] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRight rfl rfl ih
  case sShrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRight rfl rfl ih
  case sAdt =>
      intros
      rename_i h₀ h₁ hd hlenα hlfts hlenτ _ hcontra hcall ih σ _
      subst_vars
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl rfl hd (by simpa)
        (fun i hi => ?_) (by simpa) (fun j hj => ?_)
        (fun j hj => by
          simpa only [List.getElem_map] using
            (hcontra j (by simpa using hj)).substLifetimesR σ)
        (fun j hj hcj => ?_)
      · have hlft := hlfts i (by simpa using hi)
        simpa only [List.getElem_map] using
          LftComp.substLifetimesR σ hlft
      · have harg := ih (σ := σ) j (by simpa using hj)
        simpa only [List.getElem_map] using harg
      · obtain ⟨hc, hc'⟩ := hcall j (by simpa using hj) hcj
        simp only [List.getElem_map]
        exact ⟨hc.substLifetimesR σ, hc'.substLifetimesR σ⟩
  case sCons =>
      intros
      rename_i h₀ h₁ hlenτ hargs hwf hlenυ _ ihυ σ _
      subst_vars
      simp only [Value.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf j (by simpa using hj)).substLifetimesR σ)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case sConsAdt =>
      intros
      rename_i h₀ h₁ hd hα hlenτ hargs hcall hwf' hn hfields hlenυ hsubs ihυ σ _
      subst h₀; subst h₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            Value.Callable.substLifetimesR σ (hcall j (by simpa using hj) hcj))
        (fun j hj => by
          simpa only [List.getElem_map] using
            (hwf' j (by simpa using hj)).substLifetimesR σ) hn
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case sAdtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hlenτ hargs hcall hwf hwf' hfields hlenυ hsubs ihυ σ _
      subst h₀; subst h₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            Value.Callable.substLifetimesR σ (hcall j (by simpa using hj) hcj))
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf j (by simpa using hj)).substLifetimesR σ)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf' j (by simpa using hj)).substLifetimesR σ)
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case sCovariant =>
      intros
      rename_i _ ih σ _
      exact .covariant ih
  case sContravariant =>
      intros
      rename_i _ ih σ _
      exact .contravariant ih
  case sInvariant =>
      intros
      rename_i _ _ ih ih' σ _
      exact .invariant ih ih'
  case literalValue =>
      intro Γ Α v₀ v₁ lit hs ht σ hσ
      subst hs; subst ht
      simpa [Value.substLifetimes, Literal.Val.toType] using
        (Subtype.literalValue (D := D) (Δ := Δ)
          (Γ := LftCtx.substLifetimes σ Γ) (Α := Α.image (Option.map σ)) rfl rfl)
  case symbolicElim =>
      intros
      rename_i hs ht σ hσ
      subst hs; subst ht
      simp only [Value.substLifetimes]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      intros
      rename_i hs ht hsub ih σ hσ
      subst hs; subst ht
      simp only [Value.substLifetimes] at ih ⊢
      exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
      intros
      rename_i hs ht h₀ h₁ ih₀ ih₁ σ hσ
      subst hs; subst ht
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl rfl ih₀ ih₁
  case fsymbolic =>
      intros
      rename_i hs σ hσ
      subst hs
      simp only [Value.substLifetimes]
      exact .symbolic rfl
  case fifThenElse =>
      intros
      rename_i hs h₀ h₁ ih₀ ih₁ σ hσ
      subst hs
      simp only [Value.substLifetimes]
      exact .ifThenElse rfl ih₀ ih₁
  case resLoan =>
      intro Γ Α v₀ v₁ α α' β β' p p' c c' f f' hv hw ha hb hp hwp hc hf ihp ihc ihf σ hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl rfl (LftLe.substLifetimesR σ ha) (LftLe.substLifetimesR σ hb)
        (by simpa using ihp) (hwp.substLifetimesR σ)
        ((ihc (hσ := hσ)).change_alpha (LftSet.filterLe_image_subst σ)) ihf
  case resBorrow =>
      intro Γ Α v₀ v₁ α α' β β' p p' f f' hv hw ha hb hp hf hwf ihp ihf σ hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl rfl (LftLe.substLifetimesR σ ha) (LftLe.substLifetimesR σ hb)
        ((ihp (hσ := hσ)).change_alpha (LftSet.filterLe_image_subst σ))
        (by simpa using ihf) (hwf.substLifetimesR σ)
  case resLoanActivate =>
      intro Γ Α v₀ v₁ α β p c f hv hw hd hcf hfg ihfg σ hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanActivate rfl rfl (LftDead.substLifetimesR σ hd)
        (Compat.substLifetimes σ hcf)
        (by simpa only [Value.substLifetimes, LftVar.map_rename_bind, Finset.image_empty] using ihfg)
  case resBorrowActivate =>
      intro Γ Α v₀ v₁ α β p f hv hw hd σ hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowActivate rfl rfl (LftDead.substLifetimesR σ hd)
  case resLoanDeadRight =>
      intro Γ Α v₀ v₁ α β p c f hv hw hd hpc hcf hwp hwc σ hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoanDeadRight rfl rfl (LftDead.substLifetimesR σ hd)
        (Compat.substLifetimes σ hpc) (Compat.substLifetimes σ hcf)
        (hwp.substLifetimesR σ) (hwc.substLifetimesR σ)
  case resBorrowRight =>
      intro Γ Α v₀ v₁ α β p f hv hw σ hσ
      subst hv; subst hw
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrowRight rfl rfl
  case fresLoan =>
      intro Γ Α inside v α β p c f hv hc hf ihc ihf σ hσ
      subst hv
      have hfuture := ihf (σ := σ) (hσ := inferInstance)
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at hfuture ihc ⊢
      exact .resLoan rfl ihc hfuture
  case fresBorrow =>
      intro Γ Α inside v α β p f hv hf ih σ hσ
      subst hv
      simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
      exact .resBorrow rfl ih
  case refl =>
      intros
      rename_i h₀ σ hσ
      subst h₀
      exact .refl rfl
  case transRule =>
      intros
      rename_i ih₀ ih₁ σ hσ
      exact .transRule ih₀ ih₁
  case mutBorrow =>
      intros
      rename_i h₀ h₁ hle _ hwf _ ihp ihc σ hσ
      subst h₀
      subst h₁
      simp only [Finset.image_empty] at ihp
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl rfl
        (LftLe.substLifetimesR σ hle) ihp (hwf.substLifetimesR σ)
        ((ihc (hσ := hσ)).change_alpha (LftSet.filterLe_image_subst σ))
  case shrBorrow =>
      intros
      rename_i h₀ h₁ hle hshared ihs σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl rfl
        (LftLe.substLifetimesR σ hle)
        (ihs (hσ := hσ))
  case mutLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl rfl
        (LftLe.substLifetimesR σ hle) ih
  case shrLoan =>
      intros
      rename_i h₀ h₁ hle _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl rfl
        (LftLe.substLifetimesR σ hle) ih
  case shrLoanSubsumed =>
      /- Subtype-SharedLoan-Subsumed: the witness `β ∈ Α` travels into the
         renamed index by `Finset.mem_image_of_mem`. -/
      intros
      rename_i h₀ h₁ hmem hle _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanSubsumed rfl rfl
        (Finset.mem_image_of_mem (Option.map σ) hmem)
        (LftLe.substLifetimesR σ hle) ih
  case box =>
      intros
      rename_i h₀ h₁ _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes]
      exact .box rfl rfl ih
  case tuple =>
      intros
      rename_i τs τs' h₀ h₁ hlen _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ)
        simpa only [List.getElem_map] using hcomponent)
  case bot =>
      intros
      rename_i h₀ h₁ _ hc hwf ih σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes]
      exact .bot rfl rfl ih (Compat.substLifetimes σ hc) (hwf.substLifetimesR σ)
  case mutLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanDeadLeft rfl rfl
        (LftDead.substLifetimesR σ hdead) ih
  case shrLoanDeadLeft =>
      intros
      rename_i h₀ h₁ hdead _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanDeadLeft rfl rfl
        (LftDead.substLifetimesR σ hdead) ih
  case mutLoanRight =>
      intros
      rename_i h₀ h₁ _ _ ihinner ihforget σ hσ
      subst h₀
      subst h₁
      have ihinner := ihinner (σ := σ) (hσ := inferInstance)
      rw [LftCtx.kill_substLifetimesR σ] at ihinner
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanRight rfl rfl ihinner ihforget
  case mutLoanSame =>
      intros
      rename_i h₀ h₁ _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoanSame rfl rfl ih
  case shrLoanRight =>
      intros
      rename_i h₀ h₁ _ ih σ hσ
      subst h₀
      subst h₁
      simp only [Finset.image_insert] at ih
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoanRight rfl rfl ih
  case adt =>
      intros
      rename_i h₀ h₁ hd hlenα hlfts hlenτ _ hcontra hcall ih σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl rfl hd (by simpa)
        (fun i hi => ?_) (by simpa) (fun j hj => ?_)
        (fun j hj => by
          simpa only [List.getElem_map] using
            (hcontra j (by simpa using hj)).substLifetimesR σ)
        (fun j hj hcj => ?_)
      · have hlft := hlfts i (by simpa using hi)
        simpa only [List.getElem_map] using
          LftComp.substLifetimesR σ hlft
      · have harg := ih (σ := σ) j (by simpa using hj)
        simpa only [List.getElem_map] using harg
      · obtain ⟨hc, hc'⟩ := hcall j (by simpa using hj) hcj
        simp only [List.getElem_map]
        exact ⟨hc.substLifetimesR σ, hc'.substLifetimesR σ⟩
  case cons =>
      intros
      rename_i h₀ h₁ hlenτ hargs hwf hlenυ hsubs ihυ σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes]
      refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf j (by simpa using hj)).substLifetimesR σ)
        (by simpa) (fun k hk => ?_)
      · simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case consAdt =>
      intros
      rename_i h₀ h₁ hd hα hlenτ hargs hcall hwf' hn hfields hlenυ hsubs ihυ σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .consAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ) ?_
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            Value.Callable.substLifetimesR σ (hcall j (by simpa using hj) hcj))
        (fun j hj => by
          simpa only [List.getElem_map] using
            (hwf' j (by simpa using hj)).substLifetimesR σ) hn
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
      · intro j hj
        simpa only [List.getElem_map] using
          Compat.substLifetimes σ (hargs j (by simpa using hj))
      · have hfield := ihυ (σ := σ) k (by simpa using hk)
        simpa only [List.getElem_map] using hfield
  case adtStruct =>
      intros
      rename_i h₀ h₁ hd hα hone hlenτ hargs hcall hwf hwf' hfields hlenυ hsubs ihυ σ hσ
      subst h₀
      subst h₁
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adtStruct rfl rfl hd (by simpa using hα) hone (by simpa using hlenτ) ?_
        (fun j hj hcj => by
          simpa only [List.getElem_map] using
            Value.Callable.substLifetimesR σ (hcall j (by simpa using hj) hcj))
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf j (by simpa using hj)).substLifetimesR σ)
        (fun j hj => by
          simpa only [List.getElem_map] using (hwf' j (by simpa using hj)).substLifetimesR σ)
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hfields)
        (by simpa) (fun k hk => ?_)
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
  case fvar =>
      intros
      rename_i hτ hconstraint σ hσ
      subst hτ
      simp only [Value.substLifetimes]
      exact .var rfl hconstraint
  case fbox =>
      intros
      rename_i hτ _ ih σ hσ
      subst hτ
      simp only [Value.substLifetimes]
      exact .box rfl ih
  case ftuple =>
      intros
      rename_i hτ _ ih σ hσ
      subst hτ
      simp only [Value.substLifetimes]
      exact .tuple rfl (fun i hi => by
        have hcomponent := ih i (by simpa using hi) (σ := σ)
        simpa only [List.getElem_map] using hcomponent)
  case flit =>
      intros
      rename_i hτ σ hσ
      subst hτ
      simp only [Value.substLifetimes]
      exact .lit rfl
  case fmutBorrow =>
      intros
      rename_i hτ _ _ ihsub ihinner σ hσ
      subst hτ
      have ihsub := ihsub (σ := σ) (hσ := inferInstance)
      rw [LftCtx.kill_substLifetimesR σ] at ihsub
      simp only [Finset.image_empty] at ihsub ihinner
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl ihsub ihinner
  case fshrBorrow =>
      intros
      rename_i hτ σ hσ
      subst hτ
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl
  case fmutLoan =>
      intros
      rename_i hτ _ hallow ih σ hσ
      subst hτ
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl ih
        (hallow.imp_right (LftDead.substLifetimesR σ))
  case fshrLoan =>
      /- Forgettable-SharedLoan's third disjunct travels with the index: the
         subsuming lifetime `γ ∈ Α` becomes `γ.map σ ∈ Α.image (Option.map σ)`. -/
      intros
      rename_i hτ _ hallow ih σ hσ
      subst hτ
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      refine .shrLoan rfl ih ?_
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
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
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
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (TypeDecl.fieldTypes_substLifetimes (σ := σ) hτf) (fun k hk => ?_)
      have hfield := ih (σ := σ) k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fcons =>
      intros
      rename_i hτ hd hlenτ hn hlenυ hfields ih σ hσ
      subst hτ
      simp only [Value.substLifetimes]
      refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      have hfield := ih (σ := σ) k (by simpa using hk)
      simpa only [List.getElem_map] using hfield
  case fbot =>
      intros
      rename_i hτ σ hσ
      subst hτ
      simp only [Value.substLifetimes]
      exact .bot rfl

  case sFnPtr =>
      /- The opened premises are renamed along `σ`, the fresh lifetimes `β⃗`, `δ`
         becoming the fresh lifetimes `σ(β⃗)`, `σ(δ)` and the instantiations `ι⃗`
         the live lifetimes `σ(ι⃗)`. -/
      intro Γ Γ_fb Γ' Γ₃ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hcs hcs' hwf' hγ hΓ_fb hv₀ hv₁ hlen hfr
        hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret σ hσ
      subst hΓ_fb hΓ' hΓ₃
      unfold Value.replaceDead at hv₀ hv₁
      have hv₀' := Value.substLifetimes_mapOpt_substDead σ Γ γ v₀
      have hv₁' := Value.substLifetimes_mapOpt_substDead σ Γ γ v₁
      rw [hv₀, Value.substLifetimes_fnPtr] at hv₀'
      rw [hv₁, Value.substLifetimes_fnPtr] at hv₁'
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
      refine .fnPtr (ιs := ιs.map σ) (hcs.substLifetimesR σ) (hcs'.substLifetimesR σ)
        (hwf'.substLifetimesR σ)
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
        rw [hext₃, Value.substLifetimes_openBody, Value.substLifetimes_openBody] at ih
        simpa only [List.getElem_map] using ih
      · have ih := ihret (σ := σ) (hσ := hσ)
        rw [hext₃, Value.substLifetimes_openBody, Value.substLifetimes_openBody] at ih
        exact ih
  case fnPtr =>
      /- The opened premises are renamed along `σ`, the fresh lifetimes `β⃗`, `δ`
         becoming the fresh lifetimes `σ(β⃗)`, `σ(δ)` and the instantiations `ι⃗`
         the live lifetimes `σ(ι⃗)`. -/
      intro Γ Γ_fb Γ' Γ₃ Α v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs hcs hcs' hwf' hγ hΓ_fb hv₀ hv₁ hlen hfr
        hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret σ hσ
      subst hΓ_fb hΓ' hΓ₃
      unfold Value.replaceDead at hv₀ hv₁
      have hv₀' := Value.substLifetimes_mapOpt_substDead σ Γ γ v₀
      have hv₁' := Value.substLifetimes_mapOpt_substDead σ Γ γ v₁
      rw [hv₀, Value.substLifetimes_fnPtr] at hv₀'
      rw [hv₁, Value.substLifetimes_fnPtr] at hv₁'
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
      refine .fnPtr (ιs := ιs.map σ) (hcs.substLifetimesR σ) (hcs'.substLifetimesR σ)
        (hwf'.substLifetimesR σ)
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
        rw [hext₃, Value.substLifetimes_openBody, Value.substLifetimes_openBody,
          Finset.image_empty] at ih
        simpa only [List.getElem_map] using ih
      · have ih := ihret (σ := σ) (hσ := hσ)
        rw [hext₃, Value.substLifetimes_openBody, Value.substLifetimes_openBody,
          Finset.image_empty] at ih
        exact ih
  case ffnPtr =>
      intros
      rename_i hv σ hσ
      subst hv
      simp only [Value.substLifetimes]
      exact .fnPtr rfl



/-! ### Choosing other fresh lifetimes for a function-pointer premise -/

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
theorem Value.allLifetimes_fnPtr_components {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ : Value} :
    (∀ x ∈ LftVarConstraint.lifetimes C, x ∈ (Value.fnPtr n C τs τ).allLifetimes) ∧
      (∀ τ' ∈ τs, ∀ x ∈ τ'.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) ∧
      (∀ x ∈ τ.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) := by
  simp only [Value.allLifetimes, Finset.mem_union]
  exact ⟨fun x hx => Or.inl (Or.inl hx),
    fun τ' hτ' x hx => Or.inl (Or.inr (Values.mem_foldl_allLifetimes hτ' hx)),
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
    {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes)) :
    ∃ (βs' : List Lifetime) (ρ : Equiv.Perm Lifetime),
      Fresh n βs' (Γ''.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n C' τs' τ').allLifetimes) ∧
      βs.map ρ = βs' ∧
      (∀ x ∈ Γ.lifetimes, ρ x = x) ∧
      (∀ x ∈ (Value.fnPtr n C τs τ).allLifetimes, ρ x = x) ∧
      (∀ x ∈ (Value.fnPtr n C' τs' τ').allLifetimes, ρ x = x) ∧
      (∀ β ∈ βs', β ∉ Γ''.lifetimes) := by
  obtain ⟨hlenβ, hndβ, hdisjβ⟩ := hfr
  have hβ : ∀ β ∈ βs, β ∉ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes := by
    intro β hβ hX
    have : β ∈ βs.toFinset ∩ _ := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, hX⟩
    rw [hdisjβ] at this
    exact Finset.notMem_empty _ this
  obtain ⟨βs', hlen', hnd', hfr'⟩ := Lifetime.exists_fresh_list
    (Γ''.lifetimes ∪ Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes ∪ βs.toFinset) n
  have hdisj : ∀ β ∈ βs, β ∉ βs' := fun β hβ hβ' =>
    hfr' β hβ' (Finset.mem_union_right _ (List.mem_toFinset.mpr hβ))
  have hfix : ∀ x, (x ∈ Γ.lifetimes ∨ x ∈ (Value.fnPtr n C τs τ).allLifetimes ∨
      x ∈ (Value.fnPtr n C' τs' τ').allLifetimes) → Lifetime.swapList βs βs' x = x := by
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
    {τ τ' : Value} (σ : Lifetime → Lifetime) [LftRenaming σ]
    (h : SharedSubtype D Δ Γ τ τ') :
    SharedSubtype D Δ (LftCtx.substLifetimes σ Γ) (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).1 h

/-- Forgettability is invariant under renaming along a permutation. -/
theorem Forgettable.substLifetimesR {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value} (σ : Lifetime → Lifetime) [LftRenaming σ]
    (h : Forgettable D Δ Γ Α inside τ) :
    Forgettable D Δ (LftCtx.substLifetimes σ Γ) (Α.image (Option.map σ)) inside
      (τ.substLifetimes σ) :=
  (subtypeBlock_substLifetimes (D := D) (Δ := Δ)).2.2 h

end BorrowCheck.BC

end
