/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodySubst — the lifetime
  predicates of the callee (validity, liveness) under the call
  instantiation `σ`, with function-pointer binders opened at fresh lifetimes.

  `τ.subst σ` first renames the lifetimes of `τ` along `σ.lft`, then instantiates
  its type variables with the (closed) types `σ.ty` (`Ty.subst_eq_substLifetimes_ty`).
  The renaming step is `Ty.ValidLifetimes.mapOpt`-style (the binder of a
  function pointer is re-opened at lifetimes fresh for both sides,
  `fnPtr_forall`); the instantiation step commutes with opening
  (`Ty.subst_openLft`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyTypeContext
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.BC

/-! ### Liveness under a lifetime map -/

theorem LftLiveOpt.mapFreeV {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveOpt Γ' (g a))
    {α : Option LftVar} (h : LftLiveOptV Γ α) :
    LftLiveOptV Γ' (LftVar.mapFree g α) := by
  rcases α with _ | (a | b)
  · exact (LftLiveOptV_none h).elim
  · simp only [LftVar.mapFree, LftLiveOptV_ofOpt]
    exact hg (some a) (LftLiveOptV_free.mp h)
  · exact h

theorem LftLiveOpt.addLives {Γ : LftCtx} {βs : List Lifetime} {α : Option Lifetime}
    (h : LftLiveOpt Γ α) : LftLiveOpt (Γ.addLives βs) α := by
  rcases α with _ | a
  · exact h.elim
  · exact LftLive.addLives_iff.mpr (Or.inl h)

theorem LftLiveOpt.fixOn_addLives {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveOpt Γ' (g a))
    (βs : List Lifetime) :
    ∀ a : Option Lifetime, LftLiveOpt (Γ.addLives βs) a →
      LftLiveOpt (Γ'.addLives βs) (Lifetime.fixOn βs g a) := by
  intro a ha
  rcases a with _ | b
  · exact ha.elim
  · by_cases hb : b ∈ βs
    · simp only [Lifetime.fixOn, hb, if_true, LftLiveOpt]
      exact LftLive.addLives_iff.mpr (Or.inr hb)
    · rw [Lifetime.fixOn_of_not_mem g hb]
      have ha' : LftLive Γ b := (LftLive.addLives_iff.mp ha).resolve_right hb
      exact (hg (some b) ha').addLives

theorem LftVarConstraint.AllLive.mapFree {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveOpt Γ' (g a))
    {C : List LftVarConstraint} (h : LftVarConstraint.AllLive Γ C) :
    LftVarConstraint.AllLive Γ' (LftVarConstraint.mapFree g C) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨α, β, rfl, hα, hβ⟩ := h c₀ hc₀
  refine ⟨g α, g β, ?_, hg α hα, hg β hβ⟩
  simp only [LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]

/-- Live lifetimes survive a lifetime map that sends live lifetimes to live
    lifetimes (the analogue of `Ty.ValidLifetimes.mapOpt`). -/
theorem Ty.LiveLifetimes.mapOpt {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveOpt Γ' (g a)) :
    ∀ (τ : Ty), τ.LiveLifetimes Γ →
      (τ.mapOptLifetimes g).LiveLifetimes Γ' := by
  suffices h : ∀ (τ : Ty) (Γ Γ' : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveOpt Γ' (g a)) →
      τ.LiveLifetimes Γ → (τ.mapOptLifetimes g).LiveLifetimes Γ' from
    fun τ => h τ Γ Γ' g hg
  refine Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case variants =>
    intro T τs V _ ihV Γ Γ' g hg h
    rw [Ty.LiveLifetimes_variants] at h
    rw [Ty.mapOptLifetimes_variants, Ty.LiveLifetimes_variants]
    intro υs hυs υ hυ
    obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
    obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
    exact ihV υs₀ h₀ υ₀ hυ₀ Γ Γ' g hg (h υs₀ h₀ υ₀ hυ₀)
  case lit => intros; simp only [Ty.mapOptLifetimes]; exact .lit rfl
  case var => intros; simp only [Ty.mapOptLifetimes]; exact .var rfl
  case symbolic => intros; simp only [Ty.mapOptLifetimes]; exact .symbolic rfl
  case bot => intros; simp only [Ty.mapOptLifetimes]; exact .bot rfl
  case tuple =>
    intro τs ih Γ Γ' g hg h
    rw [Ty.LiveLifetimes_tuple] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_tuple]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ Γ Γ' g hg (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' g hg h
    rw [Ty.LiveLifetimes_mutBorrow] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_mutBorrow]
    exact ⟨LftLiveOpt.mapFreeV hg h.1, ihp Γ Γ' g hg h.2.1, ihc Γ Γ' g hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ Γ' g hg h
    rw [Ty.LiveLifetimes_shrBorrow] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_shrBorrow]
    exact ⟨LftLiveOpt.mapFreeV hg h.1, ih Γ Γ' g hg h.2⟩
  case mutLoan =>
    intro α τ ih Γ Γ' g hg h
    rw [Ty.LiveLifetimes_mutLoan] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_mutLoan]
    exact ⟨LftLiveOpt.mapFreeV hg h.1, ih Γ Γ' g hg h.2⟩
  case shrLoan =>
    intro α τ ih Γ Γ' g hg h
    rw [Ty.LiveLifetimes_shrLoan] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_shrLoan]
    exact ⟨LftLiveOpt.mapFreeV hg h.1, ih Γ Γ' g hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ Γ' g hg h
    rw [Ty.LiveLifetimes_resLoan] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_resLoan]
    exact ⟨LftLiveOpt.mapFreeV hg h.1, LftLiveOpt.mapFreeV hg h.2.1,
      ihp Γ Γ' g hg h.2.2.1, ihc Γ Γ' g hg h.2.2.2.1, ihf Γ Γ' g hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ Γ' g hg h
    rw [Ty.LiveLifetimes_resBorrow] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_resBorrow]
    exact ⟨LftLiveOpt.mapFreeV hg h.1, LftLiveOpt.mapFreeV hg h.2.1,
      ihp Γ Γ' g hg h.2.2.1, ihf Γ Γ' g hg h.2.2.2⟩
  case box =>
    intro τ ih Γ Γ' g hg h
    rw [Ty.LiveLifetimes_box] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_box]
    exact ih Γ Γ' g hg h
  case adt =>
    intro T αs τs ih Γ Γ' g hg h
    rw [Ty.LiveLifetimes_adt] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_adt]
    simp only [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      exact LftLiveOpt.mapFreeV hg (h.1 α hα)
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ Γ Γ' g hg (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' g hg h
    rw [Ty.LiveLifetimes_cons] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_cons]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ Γ Γ' g hg (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' g hg h
    rw [Ty.LiveLifetimes_ifThenElse] at h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_ifThenElse]
    exact ⟨ih₀ Γ Γ' g hg h.1, ih₁ Γ Γ' g hg h.2⟩
  case fnPtr =>
    intro n C τs τ ihτs ihτ _ Γ Γ' g hg h
    obtain ⟨hC, hτs, hτ⟩ := Ty.LiveLifetimes_fnPtr.mp h
    rw [Ty.mapOptLifetimes, Ty.LiveLifetimes_fnPtr]
    refine ⟨fun c hc => ?_, fun x hx => ?_, ihτ Γ Γ' g hg hτ⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ⟨LftLiveOpt.mapFreeV hg (hC c₀ hc₀).1, LftLiveOpt.mapFreeV hg (hC c₀ hc₀).2⟩
    · obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact ihτs τ' hτ' Γ Γ' g hg (hτs τ' hτ')

/-- Live lifetimes are kept when more lifetimes are live. -/
theorem Ty.LiveLifetimes.mono {Γ Γ' : LftCtx}
    (hlive : ∀ α, LftLive Γ α → LftLive Γ' α) {τ : Ty} (h : τ.LiveLifetimes Γ) :
    τ.LiveLifetimes Γ' := by
  have := Ty.LiveLifetimes.mapOpt (g := fun α => α) (Γ' := Γ')
    (fun a ha => by rcases a with _ | a; exact ha.elim; exact hlive a ha) τ h
  rwa [Ty.mapOptLifetimes_id] at this

/-! ### Instantiating the type variables -/

/-- The instantiation of type variables (lifetimes unchanged) by closed valid types
    keeps lifetimes valid. -/
theorem Ty.ValidLifetimes.subst_ty {ty : String → Ty}
    (hcl : ∀ a, (ty a).ClosedIn []) :
    ∀ (τ : Ty) {Γ : LftCtx}, (∀ a, (ty a).ValidLifetimes Γ) →
      τ.ValidLifetimes Γ → (τ.subst (⟨id, ty⟩ : RenSubst)).ValidLifetimes Γ := by
  have hsh : (⟨id, ty⟩ : RenSubst).shift = ⟨id, ty⟩ := RenSubst.shift_eq_of_LC hcl
  have hfun : LftVar.subst ((⟨id, ty⟩ : RenSubst) : Subst) = id :=
    funext fun α => by
      rw [RenSubst.lftVar_subst]
      show Option.map (LftVar.rename id) α = α
      simp [LftVar.rename_id_fun]
  have hopen : ∀ (v : Ty) (βs : List Lifetime),
      (v.subst (⟨id, ty⟩ : RenSubst)).open (βs.map some) = (v.open (βs.map some)).subst (⟨id, ty⟩ : RenSubst) := by
    intro v βs
    rw [Ty.subst_openLft hcl]
    simp [Function.comp_def]
  refine Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case variants =>
    intro T τs V _ ihV Γ hty h
    rw [Ty.ValidLifetimes_variants] at h
    rw [Ty.subst_variants, Ty.ValidLifetimes_variants]
    intro υs hυs υ hυ
    obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
    obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
    exact ihV υs₀ h₀ υ₀ hυ₀ hty (h υs₀ h₀ υ₀ hυ₀)
  case lit => intros; simp only [Ty.subst]; exact .lit rfl
  case var => intro a Γ hty _; simpa only [Ty.subst, RenSubst.toSubst_ty, RenSubst.applyTy] using hty a
  case symbolic => intros; simp only [Ty.subst]; exact .symbolic rfl
  case bot => intros; simp only [Ty.subst]; exact .bot rfl
  case tuple =>
    intro τs ih Γ hty h
    rw [Ty.ValidLifetimes_tuple] at h
    rw [Ty.subst, Ty.ValidLifetimes_tuple]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ hty (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ hty h
    rw [Ty.ValidLifetimes_mutBorrow] at h
    rw [Ty.subst, Ty.ValidLifetimes_mutBorrow, hfun, id_eq]
    exact ⟨h.1, ihp hty h.2.1, ihc hty h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ hty h
    rw [Ty.ValidLifetimes_shrBorrow] at h
    rw [Ty.subst, Ty.ValidLifetimes_shrBorrow, hfun, id_eq]
    exact ⟨h.1, ih hty h.2⟩
  case mutLoan =>
    intro α τ ih Γ hty h
    rw [Ty.ValidLifetimes_mutLoan] at h
    rw [Ty.subst, Ty.ValidLifetimes_mutLoan, hfun, id_eq]
    exact ⟨h.1, ih hty h.2⟩
  case shrLoan =>
    intro α τ ih Γ hty h
    rw [Ty.ValidLifetimes_shrLoan] at h
    rw [Ty.subst, Ty.ValidLifetimes_shrLoan, hfun, id_eq]
    exact ⟨h.1, ih hty h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ hty h
    rw [Ty.ValidLifetimes_resLoan] at h
    rw [Ty.subst, Ty.ValidLifetimes_resLoan, hfun, id_eq]
    exact ⟨h.1, h.2.1, ihp hty h.2.2.1, ihc hty h.2.2.2.1, ihf hty h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ hty h
    rw [Ty.ValidLifetimes_resBorrow] at h
    rw [Ty.subst, Ty.ValidLifetimes_resBorrow, hfun, id_eq]
    exact ⟨h.1, h.2.1, ihp hty h.2.2.1, ihf hty h.2.2.2⟩
  case box =>
    intro τ ih Γ hty h
    rw [Ty.ValidLifetimes_box] at h
    rw [Ty.subst, Ty.ValidLifetimes_box]
    exact ih hty h
  case adt =>
    intro T αs τs ih Γ hty h
    rw [Ty.ValidLifetimes_adt] at h
    rw [Ty.subst, Ty.ValidLifetimes_adt, hfun, List.map_id]
    refine ⟨h.1, ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ hty (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ hty h
    rw [Ty.ValidLifetimes_cons] at h
    rw [Ty.subst, Ty.ValidLifetimes_cons]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ hty (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ hty h
    rw [Ty.ValidLifetimes_ifThenElse] at h
    rw [Ty.subst, Ty.ValidLifetimes_ifThenElse]
    exact ⟨ih₀ hty h.1, ih₁ hty h.2⟩
  case fnPtr =>
    intro n C τs τ ihτs ihτ _ Γ hty h
    obtain ⟨hC, hτs, hτ⟩ := Ty.ValidLifetimes_fnPtr.mp h
    rw [Ty.subst, RenSubst.coe_shift, hsh, Ty.ValidLifetimes_fnPtr, hfun]
    refine ⟨fun c hc => ?_, fun x hx => ?_, ihτ hty hτ⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact hC c₀ hc₀
    · obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact ihτs τ' hτ' hty (hτs τ' hτ')

/-- The instantiation of type variables (lifetimes unchanged) by closed live types
    keeps lifetimes live. -/
theorem Ty.LiveLifetimes.subst_ty {ty : String → Ty}
    (hcl : ∀ a, (ty a).ClosedIn []) :
    ∀ (τ : Ty) {Γ : LftCtx}, (∀ a, (ty a).LiveLifetimes Γ) →
      τ.LiveLifetimes Γ → (τ.subst (⟨id, ty⟩ : RenSubst)).LiveLifetimes Γ := by
  have hsh : (⟨id, ty⟩ : RenSubst).shift = ⟨id, ty⟩ := RenSubst.shift_eq_of_LC hcl
  have hfun : LftVar.subst ((⟨id, ty⟩ : RenSubst) : Subst) = id :=
    funext fun α => by
      rw [RenSubst.lftVar_subst]
      show Option.map (LftVar.rename id) α = α
      simp [LftVar.rename_id_fun]
  have hopen : ∀ (v : Ty) (βs : List Lifetime),
      (v.subst (⟨id, ty⟩ : RenSubst)).open (βs.map some) = (v.open (βs.map some)).subst (⟨id, ty⟩ : RenSubst) := by
    intro v βs
    rw [Ty.subst_openLft hcl]
    simp [Function.comp_def]
  refine Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case variants =>
    intro T τs V _ ihV Γ hty h
    rw [Ty.LiveLifetimes_variants] at h
    rw [Ty.subst_variants, Ty.LiveLifetimes_variants]
    intro υs hυs υ hυ
    obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
    obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
    exact ihV υs₀ h₀ υ₀ hυ₀ hty (h υs₀ h₀ υ₀ hυ₀)
  case lit => intros; simp only [Ty.subst]; exact .lit rfl
  case var => intro a Γ hty _; simpa only [Ty.subst, RenSubst.toSubst_ty, RenSubst.applyTy] using hty a
  case symbolic => intros; simp only [Ty.subst]; exact .symbolic rfl
  case bot => intros; simp only [Ty.subst]; exact .bot rfl
  case tuple =>
    intro τs ih Γ hty h
    rw [Ty.LiveLifetimes_tuple] at h
    rw [Ty.subst, Ty.LiveLifetimes_tuple]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ hty (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ hty h
    rw [Ty.LiveLifetimes_mutBorrow] at h
    rw [Ty.subst, Ty.LiveLifetimes_mutBorrow, hfun, id_eq]
    exact ⟨h.1, ihp hty h.2.1, ihc hty h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ hty h
    rw [Ty.LiveLifetimes_shrBorrow] at h
    rw [Ty.subst, Ty.LiveLifetimes_shrBorrow, hfun, id_eq]
    exact ⟨h.1, ih hty h.2⟩
  case mutLoan =>
    intro α τ ih Γ hty h
    rw [Ty.LiveLifetimes_mutLoan] at h
    rw [Ty.subst, Ty.LiveLifetimes_mutLoan, hfun, id_eq]
    exact ⟨h.1, ih hty h.2⟩
  case shrLoan =>
    intro α τ ih Γ hty h
    rw [Ty.LiveLifetimes_shrLoan] at h
    rw [Ty.subst, Ty.LiveLifetimes_shrLoan, hfun, id_eq]
    exact ⟨h.1, ih hty h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ hty h
    rw [Ty.LiveLifetimes_resLoan] at h
    rw [Ty.subst, Ty.LiveLifetimes_resLoan, hfun, id_eq]
    exact ⟨h.1, h.2.1, ihp hty h.2.2.1, ihc hty h.2.2.2.1, ihf hty h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ hty h
    rw [Ty.LiveLifetimes_resBorrow] at h
    rw [Ty.subst, Ty.LiveLifetimes_resBorrow, hfun, id_eq]
    exact ⟨h.1, h.2.1, ihp hty h.2.2.1, ihf hty h.2.2.2⟩
  case box =>
    intro τ ih Γ hty h
    rw [Ty.LiveLifetimes_box] at h
    rw [Ty.subst, Ty.LiveLifetimes_box]
    exact ih hty h
  case adt =>
    intro T αs τs ih Γ hty h
    rw [Ty.LiveLifetimes_adt] at h
    rw [Ty.subst, Ty.LiveLifetimes_adt, hfun, List.map_id]
    refine ⟨h.1, ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ hty (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ hty h
    rw [Ty.LiveLifetimes_cons] at h
    rw [Ty.subst, Ty.LiveLifetimes_cons]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ hty (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ hty h
    rw [Ty.LiveLifetimes_ifThenElse] at h
    rw [Ty.subst, Ty.LiveLifetimes_ifThenElse]
    exact ⟨ih₀ hty h.1, ih₁ hty h.2⟩
  case fnPtr =>
    intro n C τs τ ihτs ihτ _ Γ hty h
    obtain ⟨hC, hτs, hτ⟩ := Ty.LiveLifetimes_fnPtr.mp h
    rw [Ty.subst, RenSubst.coe_shift, hsh, Ty.LiveLifetimes_fnPtr, hfun]
    refine ⟨fun c hc => ?_, fun x hx => ?_, ihτ hty hτ⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact hC c₀ hc₀
    · obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact ihτs τ' hτ' hty (hτs τ' hτ')

/-- **Validity under an instantiation.** A substitution sending live lifetimes to
    live lifetimes, and type variables to closed valid types, keeps lifetimes
    valid. -/
theorem Ty.ValidLifetimes.subst {Γ Γ' : LftCtx} {σ : RenSubst}
    (hcl : ∀ a, (σ.ty a).ClosedIn []) (hlive : ∀ α, LftLive Γ α → LftLive Γ' (σ.lft α))
    (hty : ∀ a, (σ.ty a).ValidLifetimes Γ') {τ : Ty} (h : τ.ValidLifetimes Γ) :
    (τ.subst σ).ValidLifetimes Γ' := by
  rw [Ty.subst_eq_substLifetimes_ty, Ty.substLifetimes_eq_mapOpt]
  refine Ty.ValidLifetimes.subst_ty (ty := σ.ty) hcl _ hty
    (Ty.ValidLifetimes.mapOpt (fun a ha => ?_) τ h)
  rcases a with _ | a
  · exact Or.inl rfl
  · exact LftValid_some.mpr (hlive a (LftValid_some.mp ha))

/-- **Liveness under an instantiation.** -/
theorem Ty.LiveLifetimes.subst {Γ Γ' : LftCtx} {σ : RenSubst}
    (hcl : ∀ a, (σ.ty a).ClosedIn []) (hlive : ∀ α, LftLive Γ α → LftLive Γ' (σ.lft α))
    (hty : ∀ a, (σ.ty a).LiveLifetimes Γ') {τ : Ty} (h : τ.LiveLifetimes Γ) :
    (τ.subst σ).LiveLifetimes Γ' := by
  rw [Ty.subst_eq_substLifetimes_ty, Ty.substLifetimes_eq_mapOpt]
  refine Ty.LiveLifetimes.subst_ty (ty := σ.ty) hcl _ hty
    (Ty.LiveLifetimes.mapOpt (fun a ha => ?_) τ h)
  rcases a with _ | a
  · exact ha.elim
  · exact hlive a ha


end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

/-- The callee's lifetimes, valid in its context `Ξ`, stay valid after the call
    instantiation in the lifted context. -/
theorem callee_allValid_subst {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.RenSubst} {τs : List BC.Ty} {τ : BC.Ty}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hargs : ∀ τ ∈ τs, τ.ValidLifetimes Γ) (h : τ.ValidLifetimes Ξ) :
    (τ.subst σ).ValidLifetimes (liftContext Γ Ξ σ.applyLft) :=
  BC.Ty.ValidLifetimes.subst hcl
    (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
    (fun a => (callee_type_variable_allValid hσty hfallback hargs a).mono
      (fun α ha => (liftContext_live _ _ _ α).mpr (Or.inl ha))) h

/-- `callee_allValid_subst` for live lifetimes. -/
theorem callee_allLive_subst {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.RenSubst} {τs : List BC.Ty} {τ : BC.Ty}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hargs : ∀ τ ∈ τs, τ.LiveLifetimes Γ) (h : τ.LiveLifetimes Ξ) :
    (τ.subst σ).LiveLifetimes (liftContext Γ Ξ σ.applyLft) := by
  refine BC.Ty.LiveLifetimes.subst hcl
    (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)) (fun a => ?_) h
  by_cases ha : a ∈ f_d.typeVars
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact BC.Ty.LiveLifetimes.mono
      (fun α hα => (liftContext_live _ _ _ α).mpr (Or.inl hα))
      (hargs _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi))))
  · have : σ.ty a = .var a := hfallback a ha
    rw [this]
    exact .var rfl

open Classical in
/-- The lifetime map of an opened function-pointer premise under a lifetime map
    `g`: the lifetimes `β⃗` opened on the source side go to the lifetimes `β⃗'`
    opened on the target side (along `ρ`), and the other lifetimes whose `g`-image
    falls in `β⃗'` are redirected to the dead lifetime `ω`. -/
noncomputable def openedLftMap (g ρ : Lifetime → Lifetime) (βs βs' : List Lifetime)
    (ω : Lifetime) (x : Lifetime) : Lifetime :=
  if x ∈ βs then ρ x else if g x ∈ βs' then ω else g x

open Classical in
/-- **A lifetime morphism opens a binder on both sides.** A morphism `g` from `Ξ`
    to `Γ` extends to a morphism `openedLftMap g ρ β⃗ β⃗' ω` from `Ξ ∪ {β⃗, C}` to
    `Γ ∪ {β⃗', g'(C)}`, for `β⃗` dead in `Ξ`, `β⃗'` and `ω` dead in `Γ`. -/
theorem openedLftMap_morphism {Ξ Γ : BC.LftCtx} {g ρ : Lifetime → Lifetime}
    {βs βs' : List Lifetime} {ω : Lifetime} (C : List BC.LftOptConstraint)
    (hm : FrozenForget.LftMorphism (Option.map g) Ξ Γ)
    (hlive : ∀ x, BC.LftLive Ξ x → BC.LftLive Γ (g x))
    (hβ : ∀ β ∈ βs, β ∉ Ξ.live) (hβ' : ∀ β ∈ βs', β ∉ Γ.live)
    (hω : ω ∉ Γ.live) (hωβ : ω ∉ βs') :
    FrozenForget.LftMorphism (Option.map (openedLftMap g ρ βs βs' ω)) (Ξ.extend βs C)
      (Γ.extend βs' (C.map fun c => ⟨c.shorter.map (openedLftMap g ρ βs βs' ω),
        c.longer.map (openedLftMap g ρ βs βs' ω)⟩)) := by
  let g₀ : Lifetime → Lifetime := fun x => if g x ∈ βs' then ω else g x
  have hωd : BC.LftDead Γ (some ω) := .dead rfl hω
  have hcase : ∀ a : Option Lifetime,
      a.map g₀ = a.map g ∨ (a.map g₀ = some ω ∧ ∃ x, a = some x ∧ g x ∈ βs') := by
    rintro (_ | x)
    · exact .inl rfl
    · by_cases hx : g x ∈ βs'
      · refine .inr ⟨?_, x, rfl, hx⟩
        simp only [Option.map_some, g₀, hx, if_true]
      · left
        simp only [Option.map_some, g₀, hx, if_false]
  have hdead₀ : ∀ {a}, BC.LftDead Ξ a → BC.LftDead Γ (a.map g₀) := by
    intro a hd
    rcases hcase a with h | ⟨h, -⟩
    · rw [h]; exact hm.dead hd
    · rw [h]; exact hωd
  have hle₀ : ∀ {a b}, BC.LftLe Ξ a b → BC.LftLe Γ (a.map g₀) (b.map g₀) := by
    intro a b hab
    rcases hcase a with ha | ⟨ha, -⟩
    · rcases hcase b with hb | ⟨-, y, rfl, hy⟩
      · rw [ha, hb]; exact hm.le hab
      · refine .deadLe ?_
        have hyd : BC.LftDead Ξ (some y) := .dead rfl fun hl => hβ' _ hy (hlive y hl)
        rw [ha]
        exact hm.dead (hyd.leDead hab)
    · rw [ha]; exact .deadLe hωd
  have hmap := BC.LftCtx.extend_map₂ (Γ_d := Ξ) (Γ := Γ) (βs := βs) (βs' := βs') (C := C)
    (Option.map (openedLftMap g ρ βs βs' ω)) (Option.map g₀) hle₀ hdead₀ ?_ ?_ ?_ hβ
  · exact ⟨rfl, hmap.1, hmap.2⟩
  · rintro (_ | x) β hβ'' h
    · cases h
    · simp only [Option.map_some, Option.some.injEq, g₀] at h
      by_cases hx : g x ∈ βs'
      · rw [if_pos hx] at h; exact hωβ (h ▸ hβ'')
      · rw [if_neg hx] at h; exact hx (h ▸ hβ'')
  · rintro (_ | x) hne
    · rfl
    · have hx : x ∉ βs := fun hx => hne x hx rfl
      simp only [Option.map_some, openedLftMap, hx, if_false, g₀]
  · intro x
    exact .inr ⟨_, rfl⟩

theorem constraints_rename_id (C : List BC.LftVarConstraint) :
    C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename id), c.longer.map (BC.LftVar.rename id)⟩ :
      BC.LftVarConstraint)) = C := by
  induction C with
  | nil => rfl
  | cons c C ih =>
      rw [List.map_cons, ih, BC.LftVar.rename_id_fun, Option.map_id]
      rfl

/-- Closing lifetimes commutes with instantiating type variables by closed types
    that do not mention them. -/
theorem closeLft_subst_ty {ty : String → BC.Ty} (hcl : ∀ a, (ty a).ClosedIn [])
    {γs : List Lifetime} (hnd : γs.Nodup) (hfr : ∀ a, ∀ γ ∈ γs, γ ∉ (ty a).fullLifetimes)
    (τ : BC.Ty) :
    ∀ k, (τ.close γs k).subst (⟨id, ty⟩ : BC.RenSubst) =
      (τ.subst (⟨id, ty⟩ : BC.RenSubst)).close γs k := by
  have hsh : (⟨id, ty⟩ : BC.RenSubst).shift = ⟨id, ty⟩ := BC.RenSubst.shift_eq_of_LC hcl
  have hren : BC.LftVar.subst ((⟨id, ty⟩ : BC.RenSubst) : BC.Subst) = id := by
    funext α
    rw [BC.RenSubst.lftVar_subst]
    show Option.map (BC.LftVar.rename id) α = α
    rw [BC.LftVar.rename_id_fun, Option.map_id]
    rfl
  have hC : ∀ L : List BC.LftVarConstraint,
      L.map (fun c => (⟨c.shorter, c.longer⟩ : BC.LftVarConstraint)) = L := by
    intro L
    induction L with
    | nil => rfl
    | cons c L ih => rw [List.map_cons, ih]
  induction τ using BC.Ty.induct with
  | lit => intro k; simp only [BC.Ty.subst, BC.Ty.close]
  | var a =>
      intro k
      simp only [BC.Ty.subst, BC.Ty.close, BC.RenSubst.toSubst_ty, BC.RenSubst.applyTy]
      have ho := BC.Ty.openLft_of_LC (γs.map some) (ty a) [] k (hcl a) (Nat.zero_le _)
      conv_rhs => rw [← ho]
      exact (BC.Ty.closeLft_openLft hnd (ty a) k (hfr a)).symm
  | symbolic => intro k; simp only [BC.Ty.subst, BC.Ty.close]
  | tuple τs ih =>
      intro k
      simp only [BC.Ty.subst, BC.Ty.close, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [BC.Ty.subst, BC.Ty.close, ihp k, ihc k, hren, id_eq]
  | shrBorrow α τ ih => intro k; simp only [BC.Ty.subst, BC.Ty.close, ih k, hren, id_eq]
  | mutLoan α τ ih => intro k; simp only [BC.Ty.subst, BC.Ty.close, ih k, hren, id_eq]
  | shrLoan α τ ih => intro k; simp only [BC.Ty.subst, BC.Ty.close, ih k, hren, id_eq]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [BC.Ty.subst, BC.Ty.close, ihp k, ihc k, ihf k, hren, id_eq]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [BC.Ty.subst, BC.Ty.close, ihp k, ihf k, hren, id_eq]
  | box τ ih => intro k; simp only [BC.Ty.subst, BC.Ty.close, ih k]
  | bot τ ih => intro k; simp only [BC.Ty.subst, BC.Ty.close, ih k]
  | adt T αs τs ih =>
      intro k
      simp only [BC.Ty.subst, BC.Ty.close, List.map_map, Function.comp_def, hren, id_eq]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  | cons T n τs υs iht ihυ =>
      intro k
      simp only [BC.Ty.subst, BC.Ty.close, List.map_map]
      congr 1
      · exact List.map_congr_left (fun τ hτ => iht τ hτ k)
      · exact List.map_congr_left (fun υ hυ => ihυ υ hυ k)
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [BC.Ty.subst, BC.Ty.close, List.map_map, Function.comp_def, hren, id_eq, BC.RenSubst.coe_shift, hsh,
        hC]
      congr 1
      · exact List.map_congr_left (fun τ' hτ' => ihs τ' hτ' (k + 1))
      · exact ih (k + 1)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [BC.Ty.subst, BC.Ty.close, ih₀ k, ih₁ k]
  | variants T τs V ihτ ihV =>
      intro k
      rw [BC.Ty.close_variants, BC.Ty.subst_variants, BC.Ty.subst_variants, BC.Ty.close_variants,
        BC.Variants.map_optMap_map, BC.Variants.map_optMap_map]
      simp only [List.map_map, BC.Ty.variants.injEq, true_and]
      constructor
      · exact List.map_congr_left (fun τ hτ => ihτ τ hτ k)
      · apply BC.Variants.map_optMap_congr
        intro υs hυs
        exact List.map_congr_left (fun υ hυ => ihV υs hυs υ hυ k)

end BorrowCheck.LLBCA.Call

end
