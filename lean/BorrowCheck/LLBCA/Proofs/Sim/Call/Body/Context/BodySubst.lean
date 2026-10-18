/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodySubst — the lifetime
  predicates of the callee (validity, liveness, callability) under the call
  instantiation `σ`, with function-pointer binders opened at fresh lifetimes.

  `τ.subst σ` first renames the lifetimes of `τ` along `σ.lft`, then instantiates
  its type variables with the (closed) types `σ.ty` (`Value.subst_eq_substLifetimes_ty`).
  The renaming step is `Value.AllValidLifetimes.mapOpt`-style (the binder of a
  function pointer is re-opened at lifetimes fresh for both sides,
  `fnPtr_forall`); the instantiation step commutes with opening
  (`Value.subst_openLft`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyTypeContext

@[expose] public section

namespace BorrowCheck.BC

/-- A substitution renames the lifetimes, then instantiates the type variables. -/
theorem Value.subst_eq_substLifetimes_ty (τ : Value) :
    ∀ σ : Subst, τ.subst σ = (τ.substLifetimes σ.lft).subst ⟨id, σ.ty⟩ := by
  induction τ using Value.induct with
  | lit => intro σ; simp only [Value.subst, Value.substLifetimes]
  | var => intro σ; simp only [Value.subst, Value.substLifetimes]
  | symbolic => intro σ; simp only [Value.subst, Value.substLifetimes]
  | tuple τs ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ σ)
  | mutBorrow α p c ihp ihc =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ihp σ, ihc σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | shrBorrow α τ ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ih σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | mutLoan α τ ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ih σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | shrLoan α τ ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ih σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | resLoan α p c β f ihp ihc ihf =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ihp σ, ihc σ, ihf σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | resBorrow α p β f ihp ihf =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ihp σ, ihf σ, Option.map_map,
        LftVar.rename_id_fun, Function.id_comp]
  | box τ ih => intro σ; simp only [Value.subst, Value.substLifetimes, ih σ]
  | bot τ ih => intro σ; simp only [Value.subst, Value.substLifetimes, ih σ]
  | adt T αs τs ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, List.map_map, Function.comp_def,
        Option.map_map, LftVar.rename_id_fun]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ σ)
  | cons T n τs υs iht ihυ =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, List.map_map]
      congr 1
      · exact List.map_congr_left (fun τ hτ => iht τ hτ σ)
      · exact List.map_congr_left (fun υ hυ => ihυ υ hυ σ)
  | fnPtr n C τs τ ihs ih =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, List.map_map, Function.comp_def,
        Option.map_map, LftVar.rename_id_fun]
      congr 1
      · exact List.map_congr_left (fun τ' hτ' => ihs τ' hτ' σ.shift)
      · exact ih σ.shift
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro σ
      simp only [Value.subst, Value.substLifetimes, ih₀ σ, ih₁ σ]

/-! ### Liveness under a lifetime map -/

theorem LftLiveNonempty.mapFreeV {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveNonempty Γ a → LftLiveNonempty Γ' (g a))
    {α : Option LftVar} (h : LftLiveNonemptyV Γ α) :
    LftLiveNonemptyV Γ' (LftVar.mapFree g α) := by
  obtain ⟨a, rfl, h⟩ := h
  rcases a with _ | a
  · exact ⟨g none, rfl, hg none h⟩
  · exact ⟨g (some a), rfl, hg (some a) h⟩

theorem LftLiveNonempty.addLives {Γ : LftCtx} {βs : List Lifetime} {α : Option Lifetime}
    (h : LftLiveNonempty Γ α) : LftLiveNonempty (Γ.addLives βs) α := by
  rcases α with _ | a
  · exact h.elim
  · exact LftLive.addLives_iff.mpr (Or.inl h)

theorem LftLiveNonempty.fixOn_addLives {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveNonempty Γ a → LftLiveNonempty Γ' (g a))
    (βs : List Lifetime) :
    ∀ a : Option Lifetime, LftLiveNonempty (Γ.addLives βs) a →
      LftLiveNonempty (Γ'.addLives βs) (Lifetime.fixOn βs g a) := by
  intro a ha
  rcases a with _ | b
  · exact ha.elim
  · by_cases hb : b ∈ βs
    · simp only [Lifetime.fixOn, hb, if_true, LftLiveNonempty]
      exact LftLive.addLives_iff.mpr (Or.inr hb)
    · rw [Lifetime.fixOn_of_not_mem g hb]
      have ha' : LftLive Γ b := (LftLive.addLives_iff.mp ha).resolve_right hb
      exact (hg (some b) ha').addLives

theorem LftVarConstraint.AllLive.mapFree {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveNonempty Γ a → LftLiveNonempty Γ' (g a))
    {C : List LftVarConstraint} (h : LftVarConstraint.AllLive Γ C) :
    LftVarConstraint.AllLive Γ' (LftVarConstraint.mapFree g C) := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨α, β, rfl, hα, hβ⟩ := h c₀ hc₀
  refine ⟨g α, g β, ?_, hg α hα, hg β hβ⟩
  simp only [LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]

/-- Live lifetimes survive a lifetime map that sends live lifetimes to live
    lifetimes (the analogue of `Value.AllValidLifetimes.mapOpt`). -/
theorem Value.AllLiveLifetimes.mapOpt {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveNonempty Γ a → LftLiveNonempty Γ' (g a)) :
    ∀ (τ : Value), τ.AllLiveLifetimes Γ →
      (τ.mapOptLifetimes g).AllLiveLifetimes Γ' := by
  suffices h : ∀ (τ : Value) (Γ Γ' : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a : Option Lifetime, LftLiveNonempty Γ a → LftLiveNonempty Γ' (g a)) →
      τ.AllLiveLifetimes Γ → (τ.mapOptLifetimes g).AllLiveLifetimes Γ' from
    fun τ => h τ Γ Γ' g hg
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.mapOptLifetimes]; exact .lit rfl
  case var => intros; simp only [Value.mapOptLifetimes]; exact .var rfl
  case symbolic => intros; simp only [Value.mapOptLifetimes]; exact .symbolic rfl
  case bot => intros; simp only [Value.mapOptLifetimes]; exact .bot rfl
  case tuple =>
    intro τs ih Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_tuple] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_tuple]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ Γ Γ' g hg (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_mutBorrow] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_mutBorrow]
    exact ⟨LftLiveNonempty.mapFreeV hg h.1, ihp Γ Γ' g hg h.2.1, ihc Γ Γ' g hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_shrBorrow] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_shrBorrow]
    exact ⟨LftLiveNonempty.mapFreeV hg h.1, ih Γ Γ' g hg h.2⟩
  case mutLoan =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_mutLoan] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_mutLoan]
    exact ⟨LftLiveNonempty.mapFreeV hg h.1, ih Γ Γ' g hg h.2⟩
  case shrLoan =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_shrLoan] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_shrLoan]
    exact ⟨LftLiveNonempty.mapFreeV hg h.1, ih Γ Γ' g hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_resLoan] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_resLoan]
    exact ⟨LftLiveNonempty.mapFreeV hg h.1, LftLiveNonempty.mapFreeV hg h.2.1,
      ihp Γ Γ' g hg h.2.2.1, ihc Γ Γ' g hg h.2.2.2.1, ihf Γ Γ' g hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_resBorrow] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_resBorrow]
    exact ⟨LftLiveNonempty.mapFreeV hg h.1, LftLiveNonempty.mapFreeV hg h.2.1,
      ihp Γ Γ' g hg h.2.2.1, ihf Γ Γ' g hg h.2.2.2⟩
  case box =>
    intro τ ih Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_box] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_box]
    exact ih Γ Γ' g hg h
  case adt =>
    intro T αs τs ih Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_adt] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_adt]
    simp only [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      exact LftLiveNonempty.mapFreeV hg (h.1 α hα)
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ Γ Γ' g hg (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_cons] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_cons]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ Γ Γ' g hg (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' g hg h
    rw [Value.AllLiveLifetimes_ifThenElse] at h
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_ifThenElse]
    exact ⟨ih₀ Γ Γ' g hg h.1, ih₁ Γ Γ' g hg h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' g hg h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Γ'.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes)) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    have hfr' := hfr.mono
      (Y := Γ'.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes)
      Finset.subset_union_right
    obtain ⟨hlC, hlτs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' := LftLiveNonempty.fixOn_addLives hg βs
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) →
        ((v.openBody (βs.map some)).mapOptLifetimes (Lifetime.fixOn βs g)).AllLiveLifetimes
          (Γ'.addLives βs) →
        ((v.mapOptLifetimes g).openBody (βs.map some)).AllLiveLifetimes (Γ'.addLives βs) := by
      intro v hv hval
      have hfix := Value.mapOptLifetimes_fixOn g (τ := v) fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix, Value.openBody, ← Lifetime.fixOn_map βs g, ← Value.mapOptLifetimes_openLft]
      exact hval
    rw [Value.mapOptLifetimes, Value.AllLiveLifetimes_fnPtr]
    refine ⟨βs, ?_, ?_, ?_, ?_⟩
    · rw [← Value.mapOptLifetimes]
      exact hfr'
    · rw [← LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← LftVarConstraint.mapFree_openBody _ (Lifetime.fixOn_map βs g)]
      exact LftVarConstraint.AllLive.mapFree hg' hC
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      exact hcomp τ' (hlτs τ' hτ') ((ihop 0 (βs.map some)).1 τ' hτ' _ _ _ hg' (hτs τ' hτ'))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 _ _ _ hg' hτ)

/-- Live lifetimes are kept when more lifetimes are live. -/
theorem Value.AllLiveLifetimes.mono {Γ Γ' : LftCtx}
    (hlive : ∀ α, LftLive Γ α → LftLive Γ' α) {τ : Value} (h : τ.AllLiveLifetimes Γ) :
    τ.AllLiveLifetimes Γ' := by
  have := Value.AllLiveLifetimes.mapOpt (g := fun α => α) (Γ' := Γ')
    (fun a ha => by rcases a with _ | a; exact ha.elim; exact hlive a ha) τ h
  rwa [Value.mapOptLifetimes_id] at this

/-! ### Instantiating the type variables -/

/-- The instantiation of type variables (lifetimes unchanged) by closed valid types
    keeps lifetimes valid. -/
theorem Value.AllValidLifetimes.subst_ty {ty : String → Value}
    (hcl : ∀ a, (ty a).ClosedIn []) :
    ∀ (τ : Value) {Γ : LftCtx}, (∀ a, (ty a).AllValidLifetimes Γ) →
      τ.AllValidLifetimes Γ → (τ.subst ⟨id, ty⟩).AllValidLifetimes Γ := by
  have hsh : (⟨id, ty⟩ : Subst).shift = ⟨id, ty⟩ := Subst.shift_eq_of_LC hcl
  have hopen : ∀ (v : Value) (βs : List Lifetime),
      (v.subst ⟨id, ty⟩).openBody (βs.map some) = (v.openBody (βs.map some)).subst ⟨id, ty⟩ := by
    intro v βs
    rw [Value.openBody, Value.openBody, Value.subst_openLft hcl]
    simp [Function.comp_def]
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.subst]; exact .lit rfl
  case var => intro a Γ hty _; simpa only [Value.subst] using hty a
  case symbolic => intros; simp only [Value.subst]; exact .symbolic rfl
  case bot => intros; simp only [Value.subst]; exact .bot rfl
  case tuple =>
    intro τs ih Γ hty h
    rw [Value.AllValidLifetimes_tuple] at h
    rw [Value.subst, Value.AllValidLifetimes_tuple]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ hty (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ hty h
    rw [Value.AllValidLifetimes_mutBorrow] at h
    rw [Value.subst, Value.AllValidLifetimes_mutBorrow, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, ihp hty h.2.1, ihc hty h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ hty h
    rw [Value.AllValidLifetimes_shrBorrow] at h
    rw [Value.subst, Value.AllValidLifetimes_shrBorrow, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, ih hty h.2⟩
  case mutLoan =>
    intro α τ ih Γ hty h
    rw [Value.AllValidLifetimes_mutLoan] at h
    rw [Value.subst, Value.AllValidLifetimes_mutLoan, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, ih hty h.2⟩
  case shrLoan =>
    intro α τ ih Γ hty h
    rw [Value.AllValidLifetimes_shrLoan] at h
    rw [Value.subst, Value.AllValidLifetimes_shrLoan, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, ih hty h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ hty h
    rw [Value.AllValidLifetimes_resLoan] at h
    rw [Value.subst, Value.AllValidLifetimes_resLoan, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, h.2.1, ihp hty h.2.2.1, ihc hty h.2.2.2.1, ihf hty h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ hty h
    rw [Value.AllValidLifetimes_resBorrow] at h
    rw [Value.subst, Value.AllValidLifetimes_resBorrow, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, h.2.1, ihp hty h.2.2.1, ihf hty h.2.2.2⟩
  case box =>
    intro τ ih Γ hty h
    rw [Value.AllValidLifetimes_box] at h
    rw [Value.subst, Value.AllValidLifetimes_box]
    exact ih hty h
  case adt =>
    intro T αs τs ih Γ hty h
    rw [Value.AllValidLifetimes_adt] at h
    rw [Value.subst, Value.AllValidLifetimes_adt, LftVar.rename_id_fun]
    simp only [Option.map_id, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact h.1 a ha
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ hty (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ hty h
    rw [Value.AllValidLifetimes_cons] at h
    rw [Value.subst, Value.AllValidLifetimes_cons]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ hty (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ hty h
    rw [Value.AllValidLifetimes_ifThenElse] at h
    rw [Value.subst, Value.AllValidLifetimes_ifThenElse]
    exact ⟨ih₀ hty h.1, ih₁ hty h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ hty h
    have hCeq : (C.map fun c => (⟨c.shorter.map (LftVar.rename (⟨id, ty⟩ : Subst).lft),
        c.longer.map (LftVar.rename (⟨id, ty⟩ : Subst).lft)⟩ : LftVarConstraint)) = C := by
      simp [LftVar.rename_id_fun]
    have heq : (Value.fnPtr n C τs τ).subst ⟨id, ty⟩ =
        Value.fnPtr n C (τs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩) := by
      simp only [Value.subst, hsh, hCeq]
    rw [heq]
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C (τs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩)).allLifetimes) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    have hfr' : Fresh n βs (Γ.lifetimes ∪
        (Value.fnPtr n C (τs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩)).allLifetimes) :=
      hfr.mono (fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx)
    have hty' : ∀ a, (ty a).AllValidLifetimes (Γ.addLives βs) := fun a =>
      (hty a).mono (fun x hx => LftLive.addLives_iff.mpr (Or.inl hx))
    rw [Value.AllValidLifetimes_fnPtr]
    refine ⟨βs, hfr', hC, ?_, ?_⟩
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      rw [hopen]
      exact (ihop 0 (βs.map some)).1 τ' hτ' hty' (hτs τ' hτ')
    · rw [hopen]
      exact (ihop 0 (βs.map some)).2 hty' hτ

/-- The instantiation of type variables (lifetimes unchanged) by closed live types
    keeps lifetimes live. -/
theorem Value.AllLiveLifetimes.subst_ty {ty : String → Value}
    (hcl : ∀ a, (ty a).ClosedIn []) :
    ∀ (τ : Value) {Γ : LftCtx}, (∀ a, (ty a).AllLiveLifetimes Γ) →
      τ.AllLiveLifetimes Γ → (τ.subst ⟨id, ty⟩).AllLiveLifetimes Γ := by
  have hsh : (⟨id, ty⟩ : Subst).shift = ⟨id, ty⟩ := Subst.shift_eq_of_LC hcl
  have hopen : ∀ (v : Value) (βs : List Lifetime),
      (v.subst ⟨id, ty⟩).openBody (βs.map some) = (v.openBody (βs.map some)).subst ⟨id, ty⟩ := by
    intro v βs
    rw [Value.openBody, Value.openBody, Value.subst_openLft hcl]
    simp [Function.comp_def]
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.subst]; exact .lit rfl
  case var => intro a Γ hty _; simpa only [Value.subst] using hty a
  case symbolic => intros; simp only [Value.subst]; exact .symbolic rfl
  case bot => intros; simp only [Value.subst]; exact .bot rfl
  case tuple =>
    intro τs ih Γ hty h
    rw [Value.AllLiveLifetimes_tuple] at h
    rw [Value.subst, Value.AllLiveLifetimes_tuple]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ hty (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ hty h
    rw [Value.AllLiveLifetimes_mutBorrow] at h
    rw [Value.subst, Value.AllLiveLifetimes_mutBorrow, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, ihp hty h.2.1, ihc hty h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ hty h
    rw [Value.AllLiveLifetimes_shrBorrow] at h
    rw [Value.subst, Value.AllLiveLifetimes_shrBorrow, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, ih hty h.2⟩
  case mutLoan =>
    intro α τ ih Γ hty h
    rw [Value.AllLiveLifetimes_mutLoan] at h
    rw [Value.subst, Value.AllLiveLifetimes_mutLoan, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, ih hty h.2⟩
  case shrLoan =>
    intro α τ ih Γ hty h
    rw [Value.AllLiveLifetimes_shrLoan] at h
    rw [Value.subst, Value.AllLiveLifetimes_shrLoan, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, ih hty h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ hty h
    rw [Value.AllLiveLifetimes_resLoan] at h
    rw [Value.subst, Value.AllLiveLifetimes_resLoan, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, h.2.1, ihp hty h.2.2.1, ihc hty h.2.2.2.1, ihf hty h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ hty h
    rw [Value.AllLiveLifetimes_resBorrow] at h
    rw [Value.subst, Value.AllLiveLifetimes_resBorrow, LftVar.rename_id_fun, Option.map_id]
    exact ⟨h.1, h.2.1, ihp hty h.2.2.1, ihf hty h.2.2.2⟩
  case box =>
    intro τ ih Γ hty h
    rw [Value.AllLiveLifetimes_box] at h
    rw [Value.subst, Value.AllLiveLifetimes_box]
    exact ih hty h
  case adt =>
    intro T αs τs ih Γ hty h
    rw [Value.AllLiveLifetimes_adt] at h
    rw [Value.subst, Value.AllLiveLifetimes_adt, LftVar.rename_id_fun]
    simp only [Option.map_id, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact h.1 a ha
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ hty (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ hty h
    rw [Value.AllLiveLifetimes_cons] at h
    rw [Value.subst, Value.AllLiveLifetimes_cons]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ hty (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ hty h
    rw [Value.AllLiveLifetimes_ifThenElse] at h
    rw [Value.subst, Value.AllLiveLifetimes_ifThenElse]
    exact ⟨ih₀ hty h.1, ih₁ hty h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ hty h
    have hCeq : (C.map fun c => (⟨c.shorter.map (LftVar.rename (⟨id, ty⟩ : Subst).lft),
        c.longer.map (LftVar.rename (⟨id, ty⟩ : Subst).lft)⟩ : LftVarConstraint)) = C := by
      simp [LftVar.rename_id_fun]
    have heq : (Value.fnPtr n C τs τ).subst ⟨id, ty⟩ =
        Value.fnPtr n C (τs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩) := by
      simp only [Value.subst, hsh, hCeq]
    rw [heq]
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C (τs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩)).allLifetimes) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    have hfr' : Fresh n βs (Γ.lifetimes ∪
        (Value.fnPtr n C (τs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩)).allLifetimes) :=
      hfr.mono (fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx)
    have hty' : ∀ a, (ty a).AllLiveLifetimes (Γ.addLives βs) := fun a =>
      Value.AllLiveLifetimes.mono (fun x hx => LftLive.addLives_iff.mpr (Or.inl hx)) (hty a)
    rw [Value.AllLiveLifetimes_fnPtr]
    refine ⟨βs, hfr', hC, ?_, ?_⟩
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      rw [hopen]
      exact (ihop 0 (βs.map some)).1 τ' hτ' hty' (hτs τ' hτ')
    · rw [hopen]
      exact (ihop 0 (βs.map some)).2 hty' hτ


/-- **Validity under an instantiation.** A substitution sending live lifetimes to
    live lifetimes, and type variables to closed valid types, keeps lifetimes
    valid. -/
theorem Value.AllValidLifetimes.subst {Γ Γ' : LftCtx} {σ : Subst}
    (hcl : ∀ a, (σ.ty a).ClosedIn []) (hlive : ∀ α, LftLive Γ α → LftLive Γ' (σ.lft α))
    (hty : ∀ a, (σ.ty a).AllValidLifetimes Γ') {τ : Value} (h : τ.AllValidLifetimes Γ) :
    (τ.subst σ).AllValidLifetimes Γ' := by
  rw [Value.subst_eq_substLifetimes_ty, Value.substLifetimes_eq_mapOpt]
  refine Value.AllValidLifetimes.subst_ty (ty := σ.ty) hcl _ hty
    (Value.AllValidLifetimes.mapOpt (fun a ha => ?_) τ h)
  rcases a with _ | a
  · trivial
  · exact hlive a ha

/-- **Liveness under an instantiation.** -/
theorem Value.AllLiveLifetimes.subst {Γ Γ' : LftCtx} {σ : Subst}
    (hcl : ∀ a, (σ.ty a).ClosedIn []) (hlive : ∀ α, LftLive Γ α → LftLive Γ' (σ.lft α))
    (hty : ∀ a, (σ.ty a).AllLiveLifetimes Γ') {τ : Value} (h : τ.AllLiveLifetimes Γ) :
    (τ.subst σ).AllLiveLifetimes Γ' := by
  rw [Value.subst_eq_substLifetimes_ty, Value.substLifetimes_eq_mapOpt]
  refine Value.AllLiveLifetimes.subst_ty (ty := σ.ty) hcl _ hty
    (Value.AllLiveLifetimes.mapOpt (fun a ha => ?_) τ h)
  rcases a with _ | a
  · exact ha.elim
  · exact hlive a ha


/-! ### Callability under an instantiation -/

private theorem Callable.hl (ρ : Equiv.Perm Lifetime) (Γ : LftCtx) (α : Option Lifetime)
    (h : LftLiveNonempty Γ α) : LftLiveNonempty (Γ.substLifetimes ρ) (α.map ρ) :=
  (LftLiveNonempty.substLifetimes_iff ρ).mpr h

/-- Callability survives a lifetime map sending live lifetimes to live ones. -/
theorem Value.Callable.mapOpt {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (τ : Value) {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime},
      (∀ a : Option Lifetime, LftLiveNonempty Γ a → LftLiveNonempty Γ' (g a)) →
      τ.Callable D Δ Γ → (τ.mapOptLifetimes g).Callable D Δ Γ' := by
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.mapOptLifetimes]; exact .lit rfl
  case var =>
    intro a Γ Γ' g hg h
    cases h with
    | var he hv => cases he; simp only [Value.mapOptLifetimes]; exact .var rfl hv
    | _ => cases ‹_ = _›
  case symbolic | bot | mutLoan | shrLoan | resLoan | resBorrow | ifThenElse =>
    intros
    rename_i h
    cases h <;> cases ‹_ = _›
  case tuple =>
    intro τs ih Γ Γ' g hg h
    cases h with
    | tuple he hall =>
        cases he
        simp only [Value.mapOptLifetimes]
        refine .tuple rfl (fun i hi => ?_)
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem hi) hg (hall i hi)
    | _ => cases ‹_ = _›
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' g hg h
    cases h with
    | mutBorrow he hα hp hc =>
        cases he
        simp only [Value.mapOptLifetimes, LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]
        rw [← LftVar.monadLift_eq_ofOpt]
        exact .mutBorrow rfl (hg _ hα) (ihp hg hp) (ihc hg hc)
    | _ => cases ‹_ = _›
  case shrBorrow =>
    intro α τ ih Γ Γ' g hg h
    cases h with
    | shrBorrow he hα hτ =>
        cases he
        simp only [Value.mapOptLifetimes, LftVar.monadLift_eq_ofOpt, LftVar.mapFree_ofOpt]
        rw [← LftVar.monadLift_eq_ofOpt]
        exact .shrBorrow rfl (hg _ hα) (ih hg hτ)
    | _ => cases ‹_ = _›
  case box =>
    intro τ ih Γ Γ' g hg h
    cases h with
    | box he hτ => cases he; simp only [Value.mapOptLifetimes]; exact .box rfl (ih hg hτ)
    | _ => cases ‹_ = _›
  case adt =>
    intro T αs τs ih Γ Γ' g hg h
    cases h with
    | @adt _ _ _ T_d αs₀ _ he hd hc hαs hτs =>
        injection he with hT hα hτ
        subst hT hα hτ
        simp only [Value.mapOptLifetimes, List.map_map, Function.comp_def,
          LftVar.mapFree_ofOpt]
        refine .adt (αs := αs₀.map g) (τs := τs.map (Value.mapOptLifetimes g))
          (by simp [List.map_map, Function.comp_def]) hd hc
          (fun i hi => ?_) (fun j hj => ?_)
        · simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact hg _ (hαs i hi)
        · simp only [List.length_map] at hj
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem hj) hg (hτs j hj)
    | _ => cases ‹_ = _›
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' g hg h
    cases h with
    | cons he hυs =>
        cases he
        simp only [Value.mapOptLifetimes]
        refine .cons rfl (fun k hk => ?_)
        simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ihυ _ (List.getElem_mem hk) hg (hυs k hk)
    | _ => cases ‹_ = _›
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' g hg h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Γ'.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes)) n
    obtain ⟨hτs, hτ⟩ := Value.CallableAt.fnPtr_forall Callable.hl h
      (hfr.mono Finset.subset_union_left)
    have hfr' := hfr.mono
      (Y := Γ'.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes)
      Finset.subset_union_right
    obtain ⟨-, hlτs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' := LftLiveNonempty.fixOn_addLives hg βs
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) →
        ((v.openBody (βs.map some)).mapOptLifetimes (Lifetime.fixOn βs g)).Callable D Δ
          (Γ'.addLives βs) →
        ((v.mapOptLifetimes g).openBody (βs.map some)).Callable D Δ (Γ'.addLives βs) := by
      intro v hv hval
      have hfix := Value.mapOptLifetimes_fixOn g (τ := v) fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix, Value.openBody, ← Lifetime.fixOn_map βs g, ← Value.mapOptLifetimes_openLft]
      exact hval
    simp only [Value.mapOptLifetimes]
    refine .fnPtr rfl (by simpa only [Value.mapOptLifetimes] using hfr') (fun k hk => ?_) ?_
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      have hm := List.getElem_mem hk
      exact hcomp _ (hlτs _ hm) ((ihop 0 (βs.map some)).1 _ hm hg' (hτs _ hm))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 hg' hτ)

/-- Callability under the instantiation of type variables (lifetimes unchanged) by
    closed types callable where the type variables are callable. -/
theorem Value.Callable.subst_ty {D : DeclCtx} {Δ Δ' : TyVarCtx} {ty : String → Value}
    (hcl : ∀ a, (ty a).ClosedIn []) :
    ∀ (τ : Value) {Γ : LftCtx}, (∀ a, TyVarCallable Δ a → (ty a).Callable D Δ' Γ) →
      τ.Callable D Δ Γ → (τ.subst ⟨id, ty⟩).Callable D Δ' Γ := by
  have hsh : (⟨id, ty⟩ : Subst).shift = ⟨id, ty⟩ := Subst.shift_eq_of_LC hcl
  have hopen : ∀ (v : Value) (βs : List Lifetime),
      (v.subst ⟨id, ty⟩).openBody (βs.map some) = (v.openBody (βs.map some)).subst ⟨id, ty⟩ := by
    intro v βs
    rw [Value.openBody, Value.openBody, Value.subst_openLft hcl]
    simp [Function.comp_def]
  have hmono : ∀ {Γ : LftCtx} (βs : List Lifetime) {v : Value}, v.Callable D Δ' Γ →
      v.Callable D Δ' (Γ.addLives βs) := by
    intro Γ βs v hv
    have := Value.Callable.mapOpt (g := fun α => α) v
      (fun a ha => LftLiveNonempty.addLives (βs := βs) ha) hv
    rwa [Value.mapOptLifetimes_id] at this
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.subst]; exact .lit rfl
  case var =>
    intro a Γ hty h
    cases h with
    | var he hv => cases he; simpa only [Value.subst] using hty a hv
    | _ => cases ‹_ = _›
  case symbolic | bot | mutLoan | shrLoan | resLoan | resBorrow | ifThenElse =>
    intros
    rename_i h
    cases h <;> cases ‹_ = _›
  case tuple =>
    intro τs ih Γ hty h
    cases h with
    | tuple he hall =>
        cases he
        simp only [Value.subst]
        refine .tuple rfl (fun i hi => ?_)
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem hi) hty (hall i hi)
    | _ => cases ‹_ = _›
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ hty h
    cases h with
    | mutBorrow he hα hp hc =>
        cases he
        simp only [Value.subst, LftVar.rename_id_fun, Option.map_id, id_eq]
        exact .mutBorrow rfl hα (ihp hty hp) (ihc hty hc)
    | _ => cases ‹_ = _›
  case shrBorrow =>
    intro α τ ih Γ hty h
    cases h with
    | shrBorrow he hα hτ =>
        cases he
        simp only [Value.subst, LftVar.rename_id_fun, Option.map_id, id_eq]
        exact .shrBorrow rfl hα (ih hty hτ)
    | _ => cases ‹_ = _›
  case box =>
    intro τ ih Γ hty h
    cases h with
    | box he hτ => cases he; simp only [Value.subst]; exact .box rfl (ih hty hτ)
    | _ => cases ‹_ = _›
  case adt =>
    intro T αs τs ih Γ hty h
    cases h with
    | @adt _ _ _ T_d αs₀ _ he hd hc hαs hτs =>
        injection he with hT hα hτ
        subst hT hα hτ
        simp only [Value.subst, LftVar.rename_id_fun, Option.map_id, id_eq, List.map_id']
        refine .adt rfl hd hc hαs (fun j hj => ?_)
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem hj) hty (hτs j hj)
    | _ => cases ‹_ = _›
  case cons =>
    intro T n τs υs _ ihυ Γ hty h
    cases h with
    | cons he hυs =>
        cases he
        simp only [Value.subst]
        refine .cons rfl (fun k hk => ?_)
        simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ihυ _ (List.getElem_mem hk) hty (hυs k hk)
    | _ => cases ‹_ = _›
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ hty h
    have hCeq : (C.map fun c => (⟨c.shorter.map (LftVar.rename (⟨id, ty⟩ : Subst).lft),
        c.longer.map (LftVar.rename (⟨id, ty⟩ : Subst).lft)⟩ : LftVarConstraint)) = C := by
      simp [LftVar.rename_id_fun]
    have heq : (Value.fnPtr n C τs τ).subst ⟨id, ty⟩ =
        Value.fnPtr n C (τs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩) := by
      simp only [Value.subst, hsh, hCeq]
    rw [heq]
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C (τs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩)).allLifetimes) n
    obtain ⟨hτs, hτ⟩ := Value.CallableAt.fnPtr_forall Callable.hl h
      (hfr.mono Finset.subset_union_left)
    have hfr' : Fresh n βs (Γ.lifetimes ∪
        (Value.fnPtr n C (τs.map (Value.subst ⟨id, ty⟩)) (τ.subst ⟨id, ty⟩)).allLifetimes) :=
      hfr.mono (fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_right _ hx)
    have hty' : ∀ a, TyVarCallable Δ a → (ty a).Callable D Δ' (Γ.addLives βs) :=
      fun a ha => hmono βs (hty a ha)
    refine .fnPtr rfl hfr' (fun k hk => ?_) ?_
    · simp only [List.length_map] at hk
      simp only [List.getElem_map]
      have hm := List.getElem_mem hk
      rw [hopen]
      exact (ihop 0 (βs.map some)).1 _ hm hty' (hτs _ hm)
    · rw [hopen]
      exact (ihop 0 (βs.map some)).2 hty' hτ

/-- **Callability under an instantiation.** -/
theorem Value.Callable.subst {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ Γ' : LftCtx} {σ : Subst}
    (hcl : ∀ a, (σ.ty a).ClosedIn []) (hlive : ∀ α, LftLive Γ α → LftLive Γ' (σ.lft α))
    (hty : ∀ a, TyVarCallable Δ a → (σ.ty a).Callable D Δ' Γ') {τ : Value}
    (h : τ.Callable D Δ Γ) : (τ.subst σ).Callable D Δ' Γ' := by
  rw [Value.subst_eq_substLifetimes_ty, Value.substLifetimes_eq_mapOpt]
  refine Value.Callable.subst_ty (ty := σ.ty) hcl _ hty
    (Value.Callable.mapOpt τ (fun a ha => ?_) h)
  rcases a with _ | a
  · exact ha.elim
  · exact hlive a ha

end BorrowCheck.BC

namespace BorrowCheck.LLBCA.Call

/-- A callable type variable of a function declaration has a callable clause. -/
theorem callable_clause_index {f_d : BC.FunDecl} {a : String}
    (h : BC.TyVarCallable f_d.tyVarCtx a) :
    ∃ j, f_d.typeVars[j]? = some a ∧ f_d.callableClause j = true := by
  simp only [BC.TyVarCallable, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at h
  rcases h with ⟨i, hi, hm, he⟩ | ⟨i, hi, hf, he⟩ | ⟨i, hi, hc, he⟩
  · have hc := congrArg BC.TyVarConstraint.capability he
    cases hc
  · have hc := congrArg BC.TyVarConstraint.capability he
    cases hc
  · injection he with hn _
    refine ⟨i, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem hi, hn]
    · simp only [BC.FunDecl.callableClause, hc, Option.getD_some]

/-- The callee's lifetimes, valid in its context `Ξ`, stay valid after the call
    instantiation in the lifted context. -/
theorem callee_allValid_subst {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hargs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) (h : τ.AllValidLifetimes Ξ) :
    (τ.subst σ).AllValidLifetimes (liftContext Γ Ξ σ.applyLft) :=
  BC.Value.AllValidLifetimes.subst hcl
    (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
    (fun a => (callee_type_variable_allValid hσty hfallback hargs a).mono
      (fun α ha => (liftContext_live _ _ _ α).mpr (Or.inl ha))) h

/-- `callee_allValid_subst` for live lifetimes. -/
theorem callee_allLive_subst {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hargs : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ) (h : τ.AllLiveLifetimes Ξ) :
    (τ.subst σ).AllLiveLifetimes (liftContext Γ Ξ σ.applyLft) := by
  refine BC.Value.AllLiveLifetimes.subst hcl
    (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)) (fun a => ?_) h
  by_cases ha : a ∈ f_d.typeVars
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact BC.Value.AllLiveLifetimes.mono
      (fun α hα => (liftContext_live _ _ _ α).mpr (Or.inl hα))
      (hargs _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi))))
  · have : σ.ty a = .var a := hfallback a ha
    rw [this]
    exact .var rfl

/-- Callability of a callee type, after the call instantiation, in the lifted
    context: the type arguments of the callable type variables are callable. -/
theorem callee_callable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : LLBCA.LftCtx} {Ξ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hcl : ∀ a, (σ.ty a).ClosedIn [])
    (hcallτ : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true → τ.Callable D Δ Γ)
    (h : τ.Callable D f_d.tyVarCtx Ξ) :
    (τ.subst σ).Callable D Δ (liftContext Γ Ξ σ.applyLft) := by
  refine BC.Value.Callable.subst hcl
    (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)) (fun a ha => ?_) h
  obtain ⟨j, hj, hc⟩ := callable_clause_index ha
  have hc' := hcallτ j _ (hσty j a hj) hc
  have := BC.Value.Callable.mapOpt (g := fun α => α) (Γ' := liftContext Γ Ξ σ.applyLft) _
    (fun x hx => by
      rcases x with _ | x
      · exact hx.elim
      · exact (liftContext_live _ _ _ x).mpr (Or.inl hx)) hc'
  rwa [BC.Value.mapOptLifetimes_id] at this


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
  have hωd : BC.LftDead Γ (some ω) := .mem hω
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
        have hyd : BC.LftDead Ξ (some y) := .mem fun hl => hβ' _ hy (hlive y hl)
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
theorem closeLft_subst_ty {ty : String → BC.Value} (hcl : ∀ a, (ty a).ClosedIn [])
    {γs : List Lifetime} (hnd : γs.Nodup) (hfr : ∀ a, ∀ γ ∈ γs, γ ∉ (ty a).allLifetimes)
    (τ : BC.Value) :
    ∀ k, (τ.closeLft k γs).subst ⟨id, ty⟩ = (τ.subst ⟨id, ty⟩).closeLft k γs := by
  have hsh : (⟨id, ty⟩ : BC.Subst).shift = ⟨id, ty⟩ := BC.Subst.shift_eq_of_LC hcl
  have hren : ∀ α : Option BC.LftVar, α.map (BC.LftVar.rename id) = α := by
    intro α; rw [BC.LftVar.rename_id_fun, Option.map_id]; rfl
  have hC : ∀ L : List BC.LftVarConstraint,
      L.map (fun c => (⟨c.shorter, c.longer⟩ : BC.LftVarConstraint)) = L := by
    intro L
    induction L with
    | nil => rfl
    | cons c L ih => rw [List.map_cons, ih]
  induction τ using BC.Value.induct with
  | lit => intro k; simp only [BC.Value.subst, BC.Value.closeLft]
  | var a =>
      intro k
      simp only [BC.Value.subst, BC.Value.closeLft]
      have ho := BC.Value.openLft_of_LC (γs.map some) (ty a) [] k (hcl a) (Nat.zero_le _)
      conv_rhs => rw [← ho]
      exact (BC.Value.closeLft_openLft hnd (ty a) k (hfr a)).symm
  | symbolic => intro k; simp only [BC.Value.subst, BC.Value.closeLft]
  | tuple τs ih =>
      intro k
      simp only [BC.Value.subst, BC.Value.closeLft, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [BC.Value.subst, BC.Value.closeLft, ihp k, ihc k, hren]
  | shrBorrow α τ ih => intro k; simp only [BC.Value.subst, BC.Value.closeLft, ih k, hren]
  | mutLoan α τ ih => intro k; simp only [BC.Value.subst, BC.Value.closeLft, ih k, hren]
  | shrLoan α τ ih => intro k; simp only [BC.Value.subst, BC.Value.closeLft, ih k, hren]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [BC.Value.subst, BC.Value.closeLft, ihp k, ihc k, ihf k, hren]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [BC.Value.subst, BC.Value.closeLft, ihp k, ihf k, hren]
  | box τ ih => intro k; simp only [BC.Value.subst, BC.Value.closeLft, ih k]
  | bot τ ih => intro k; simp only [BC.Value.subst, BC.Value.closeLft, ih k]
  | adt T αs τs ih =>
      intro k
      simp only [BC.Value.subst, BC.Value.closeLft, List.map_map, Function.comp_def, hren]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  | cons T n τs υs iht ihυ =>
      intro k
      simp only [BC.Value.subst, BC.Value.closeLft, List.map_map]
      congr 1
      · exact List.map_congr_left (fun τ hτ => iht τ hτ k)
      · exact List.map_congr_left (fun υ hυ => ihυ υ hυ k)
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [BC.Value.subst, BC.Value.closeLft, List.map_map, Function.comp_def, hren, hsh,
        hC]
      congr 1
      · exact List.map_congr_left (fun τ' hτ' => ihs τ' hτ' (k + 1))
      · exact ih (k + 1)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [BC.Value.subst, BC.Value.closeLft, ih₀ k, ih₁ k]

end BorrowCheck.LLBCA.Call

end
