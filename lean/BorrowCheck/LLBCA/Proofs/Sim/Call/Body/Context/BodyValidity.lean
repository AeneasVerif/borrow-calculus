module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyEnvironment
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem allValid_list_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {τs : List BC.Value} {A : List Nat}
    (h : ∀ τ ∈ τs, τ.AllValidLifetimes Ξ A → (τ.subst σ).AllValidLifetimes Γ A)
    (ha : BC.Values.AllValidLifetimes Ξ τs A) :
    BC.Values.AllValidLifetimes Γ (τs.map (BC.Value.subst σ)) A := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (List.mem_cons_self ..) ha.1,
        ih (fun υ hυ => h υ (List.mem_cons_of_mem _ hυ)) ha.2⟩

private theorem mem_lifetimes_rename {f : Lifetime → Lifetime}
    {C : List BC.LftVarConstraint} {β : Lifetime}
    (hβ : β ∈ BC.LftVarConstraint.lifetimes (C.map (fun c =>
      (⟨c.shorter.map (BC.LftVar.rename f), c.longer.map (BC.LftVar.rename f)⟩ :
        BC.LftVarConstraint)))) :
    ∃ γ ∈ BC.LftVarConstraint.lifetimes C, β = f γ := by
  obtain ⟨c', hc', hβ'⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hβ
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  have hfree : ∀ a : Option BC.LftVar,
      β ∈ BC.LftVar.freeLifetimes (a.map (BC.LftVar.rename f)) →
        ∃ γ ∈ BC.LftVar.freeLifetimes a, β = f γ := by
    intro a ha
    match a with
    | none => simp at ha
    | some (.bound _) => simp [BC.LftVar.rename] at ha
    | some (.free γ) =>
        simp only [Option.map_some, BC.LftVar.rename,
          BC.LftVar.mem_freeLifetimes, Option.some.injEq,
          BC.LftVar.free.injEq] at ha
        exact ⟨γ, by simp, ha.symm⟩
  rcases hβ' with hβ' | hβ'
  · obtain ⟨γ, hγ, rfl⟩ := hfree _ hβ'
    exact ⟨γ, BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hγ⟩, rfl⟩
  · obtain ⟨γ, hγ, rfl⟩ := hfree _ hβ'
    exact ⟨γ, BC.LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hγ⟩, rfl⟩

/-- Renaming the free lifetimes of constraints preserves their local closure. -/
private theorem constraints_LC_rename {A : List Nat} {f : Lifetime → Lifetime}
    {C : List BC.LftVarConstraint}
    (h : ∀ c ∈ C, BC.LftVar.LC A c.shorter ∧ BC.LftVar.LC A c.longer) :
    ∀ c ∈ C.map (fun c => (⟨c.shorter.map (BC.LftVar.rename f),
        c.longer.map (BC.LftVar.rename f)⟩ : BC.LftVarConstraint)),
      BC.LftVar.LC A c.shorter ∧ BC.LftVar.LC A c.longer := by
  have hren : ∀ {a : Option BC.LftVar}, BC.LftVar.LC A a →
      BC.LftVar.LC A (a.map (BC.LftVar.rename f)) := by
    rintro (_ | ⟨α⟩ | b) ha
    · trivial
    · trivial
    · exact ha
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact ⟨hren (h c₀ hc₀).1, hren (h c₀ hc₀).2⟩

private theorem validOrBound_rename {Ξ Γ : BC.LftCtx} {f : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (f α)) {α : Option BC.LftVar}
    {A : List Nat} (h : BC.LftValidOrBound Ξ α A) :
    BC.LftValidOrBound Γ (α.map (BC.LftVar.rename f)) A := by
  match α with
  | none => trivial
  | some (.bound _) => exact h
  | some (.free β) => exact hlive β h

private theorem allValid_subst_gen {Ξ Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ {A : List Nat} (σ : BC.Subst), (∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α)) →
      (∀ a, (σ.applyTy a).AllValidLifetimes Γ A) →
      τ.AllValidLifetimes Ξ A → (τ.subst σ).AllValidLifetimes Γ A := by
  induction τ using BC.Value.induct with
  | symbolic s l =>
      intro _ σ _ _ h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
  | ifThenElse s left right ihl ihr =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact ⟨ihl σ hlive hvars h.1, ihr σ hlive hvars h.2⟩
  | lit l =>
      intro _ σ _ _ h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
  | fnPtr n C τs τ ihs ih =>
      intro A σ hlive hvars h
      have hvars' : ∀ a, (σ.shift.applyTy a).AllValidLifetimes Γ (n :: A) :=
        fun a => allValid_shiftLft_zero n (hvars a)
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      refine ⟨fun β hβ => ?_, constraints_LC_rename h.2.1,
        allValid_list_subst (fun τ' hτ' => ihs τ' hτ' σ.shift hlive hvars') h.2.2.1,
        ih σ.shift hlive hvars' h.2.2.2⟩
      obtain ⟨γ, hγ, rfl⟩ := mem_lifetimes_rename hβ
      exact hlive γ (h.1 γ hγ)
  | var a =>
      intro _ σ _ hvars _
      simpa only [BC.Value.subst, BC.Subst.applyTy] using hvars a
  | tuple τs ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact allValid_list_subst (fun τ' hτ' => ih τ' hτ' σ hlive hvars) h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact ⟨validOrBound_rename hlive h.1, ihp σ hlive hvars h.2.1, ihc σ hlive hvars h.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact ⟨validOrBound_rename hlive h.1, validOrBound_rename hlive h.2.1,
        ihp σ hlive hvars h.2.2.1, ihc σ hlive hvars h.2.2.2.1, ihf σ hlive hvars h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact ⟨validOrBound_rename hlive h.1, validOrBound_rename hlive h.2.1,
        ihp σ hlive hvars h.2.2.1, ihf σ hlive hvars h.2.2.2⟩
  | shrBorrow α τ ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact ⟨validOrBound_rename hlive h.1, ih σ hlive hvars h.2⟩
  | mutLoan α τ ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact ⟨validOrBound_rename hlive h.1, ih σ hlive hvars h.2⟩
  | shrLoan α τ ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact ⟨validOrBound_rename hlive h.1, ih σ hlive hvars h.2⟩
  | box τ ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes] at h ⊢
      exact ih σ hlive hvars h
  | adt T αs τs ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      refine ⟨?_, allValid_list_subst (fun τ' hτ' => ih τ' hτ' σ hlive hvars) h.2⟩
      intro α ha
      obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
      exact validOrBound_rename hlive (h.1 β hb)
  | cons T n τs υs ihτ ihυ =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]
      exact allValid_list_subst (fun υ hυ => ihυ υ hυ σ hlive hvars) h
  | bot τ ih =>
      intro _ σ _ _ _
      simp only [BC.Value.subst, BC.Value.AllValidLifetimes]

theorem allValid_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).AllValidLifetimes Γ) :
    ∀ {τ : BC.Value}, τ.AllValidLifetimes Ξ → (τ.subst σ).AllValidLifetimes Γ :=
  fun {τ} h => allValid_subst_gen τ σ hlive hvars h

private theorem allLive_list_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    {τs : List BC.Value} {A : List Nat}
    (h : ∀ τ ∈ τs, τ.AllLiveLifetimes Ξ A → (τ.subst σ).AllLiveLifetimes Γ A)
    (ha : BC.Values.AllLiveLifetimes Ξ τs A) :
    BC.Values.AllLiveLifetimes Γ (τs.map (BC.Value.subst σ)) A := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (List.mem_cons_self ..) ha.1,
        ih (fun υ hυ => h υ (List.mem_cons_of_mem _ hυ)) ha.2⟩

private theorem liveOrBound_shift {Γ : BC.LftCtx} {c : Nat} {A A' : List Nat}
    (hA : BC.ShiftArities c A A') {α : Option BC.LftVar}
    (h : BC.LftLiveOrBound Γ α A) :
    BC.LftLiveOrBound Γ (α.map (BC.LftVar.shift c)) A' := by
  match α with
  | none => exact h
  | some (.free _) => exact h
  | some (.bound ⟨d, i⟩) =>
      have hd := hA d
      by_cases hc : c ≤ d
      · simp only [hc, if_true] at hd
        simp only [Option.map_some, BC.LftVar.shift, hc, if_true]
        simp only [BC.LftLiveOrBound, BC.LftVar.LC, ← hd]
        exact h
      · simp only [hc, if_false] at hd
        simp only [Option.map_some, BC.LftVar.shift, hc, if_false]
        simp only [BC.LftLiveOrBound, BC.LftVar.LC, ← hd]
        exact h

private theorem liveOrBound_rename {Ξ Γ : BC.LftCtx} {f : Lifetime → Lifetime}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (f α)) {α : Option BC.LftVar}
    {A : List Nat} (h : BC.LftLiveOrBound Ξ α A) :
    BC.LftLiveOrBound Γ (α.map (BC.LftVar.rename f)) A := by
  match α with
  | none => exact h
  | some (.bound _) => exact h
  | some (.free β) => exact hlive β h

private theorem allLive_list_shift {Γ : BC.LftCtx} {c : Nat} {τs : List BC.Value}
    {A A' : List Nat}
    (h : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ A → (τ.shiftLft c).AllLiveLifetimes Γ A')
    (ha : BC.Values.AllLiveLifetimes Γ τs A) :
    BC.Values.AllLiveLifetimes Γ (τs.map (BC.Value.shiftLft c)) A' := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (List.mem_cons_self ..) ha.1,
        ih (fun υ hυ => h υ (List.mem_cons_of_mem _ hυ)) ha.2⟩

private theorem allLive_shiftLft {Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ c A A', BC.ShiftArities c A A' → τ.AllLiveLifetimes Γ A →
      (τ.shiftLft c).AllLiveLifetimes Γ A' := by
  induction τ using BC.Value.induct with
  | lit l => intro _ _ _ _ _; simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes]
  | var a => intro _ _ _ _ _; simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes]
  | symbolic s l => intro _ _ _ _ _; simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes]
  | bot τ ih =>
      intro _ _ _ _ _
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes]
  | box τ ih =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      exact ih c A A' hA h
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨ih₀ c A A' hA h.1, ih₁ c A A' hA h.2⟩
  | tuple τs ih =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      exact allLive_list_shift (fun τ' hτ' => ih τ' hτ' c A A' hA) h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨liveOrBound_shift hA h.1, ihp c A A' hA h.2.1, ihc c A A' hA h.2.2⟩
  | shrBorrow α τ ih =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨liveOrBound_shift hA h.1, ih c A A' hA h.2⟩
  | mutLoan α τ ih =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨liveOrBound_shift hA h.1, ih c A A' hA h.2⟩
  | shrLoan α τ ih =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨liveOrBound_shift hA h.1, ih c A A' hA h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨liveOrBound_shift hA h.1, liveOrBound_shift hA h.2.1, ihp c A A' hA h.2.2.1,
        ihc c A A' hA h.2.2.2.1, ihf c A A' hA h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      exact ⟨liveOrBound_shift hA h.1, liveOrBound_shift hA h.2.1, ihp c A A' hA h.2.2.1,
        ihf c A A' hA h.2.2.2⟩
  | adt T αs τs ih =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      refine ⟨?_, allLive_list_shift (fun τ' hτ' => ih τ' hτ' c A A' hA) h.2⟩
      intro α hα
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact liveOrBound_shift hA (h.1 β hβ)
  | cons T n τs υs iht ihv =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes] at h ⊢
      exact allLive_list_shift (fun υ hυ => ihv υ hυ c A A' hA) h
  | fnPtr n C τs τ ihs ih =>
      intro c A A' hA h
      simp only [BC.Value.shiftLft, BC.Value.AllLiveLifetimes,
        BC.LftVarConstraint.lifetimes_shift] at h ⊢
      refine ⟨h.1, fun γ hγ => ?_,
        allLive_list_shift (fun τ' hτ' => ihs τ' hτ' (c + 1) _ _ hA.cons) h.2.2.1,
        ih (c + 1) _ _ hA.cons h.2.2.2⟩
      obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp hγ
      exact ⟨(h.2.1 γ₀ hγ₀).1.shift hA.cons, (h.2.1 γ₀ hγ₀).2.shift hA.cons⟩

private theorem allLive_subst_gen {Ξ Γ : BC.LftCtx} (τ : BC.Value) :
    ∀ {A : List Nat} (σ : BC.Subst), (∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α)) →
      (∀ a, (σ.applyTy a).AllLiveLifetimes Γ A) →
      τ.AllLiveLifetimes Ξ A → (τ.subst σ).AllLiveLifetimes Γ A := by
  induction τ using BC.Value.induct with
  | symbolic s l =>
      intro _ σ _ _ h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
  | ifThenElse s left right ihl ihr =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      exact ⟨ihl σ hlive hvars h.1, ihr σ hlive hvars h.2⟩
  | lit l =>
      intro _ σ _ _ h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
  | fnPtr n C τs τ ihs ih =>
      intro A σ hlive hvars h
      have hvars' : ∀ a, (σ.shift.applyTy a).AllLiveLifetimes Γ (n :: A) :=
        fun a => allLive_shiftLft _ 0 _ _ (BC.ShiftArities.zero n _) (hvars a)
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      refine ⟨fun β hβ => ?_, constraints_LC_rename h.2.1,
        allLive_list_subst (fun τ' hτ' => ihs τ' hτ' σ.shift hlive hvars') h.2.2.1,
        ih σ.shift hlive hvars' h.2.2.2⟩
      obtain ⟨γ, hγ, rfl⟩ := mem_lifetimes_rename hβ
      exact hlive γ (h.1 γ hγ)
  | var a =>
      intro _ σ _ hvars _
      simpa only [BC.Value.subst, BC.Subst.applyTy] using hvars a
  | tuple τs ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      exact allLive_list_subst (fun τ' hτ' => ih τ' hτ' σ hlive hvars) h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      exact ⟨liveOrBound_rename hlive h.1, ihp σ hlive hvars h.2.1, ihc σ hlive hvars h.2.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      exact ⟨liveOrBound_rename hlive h.1, liveOrBound_rename hlive h.2.1,
        ihp σ hlive hvars h.2.2.1, ihc σ hlive hvars h.2.2.2.1, ihf σ hlive hvars h.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      exact ⟨liveOrBound_rename hlive h.1, liveOrBound_rename hlive h.2.1,
        ihp σ hlive hvars h.2.2.1, ihf σ hlive hvars h.2.2.2⟩
  | shrBorrow α τ ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      exact ⟨liveOrBound_rename hlive h.1, ih σ hlive hvars h.2⟩
  | mutLoan α τ ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      exact ⟨liveOrBound_rename hlive h.1, ih σ hlive hvars h.2⟩
  | shrLoan α τ ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      exact ⟨liveOrBound_rename hlive h.1, ih σ hlive hvars h.2⟩
  | box τ ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes] at h ⊢
      exact ih σ hlive hvars h
  | adt T αs τs ih =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      refine ⟨?_, allLive_list_subst (fun τ' hτ' => ih τ' hτ' σ hlive hvars) h.2⟩
      intro α ha
      obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
      exact liveOrBound_rename hlive (h.1 β hb)
  | cons T n τs υs ihτ ihυ =>
      intro _ σ hlive hvars h
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]
      exact allLive_list_subst (fun υ hυ => ihυ υ hυ σ hlive hvars) h
  | bot τ ih =>
      intro _ σ _ _ _
      simp only [BC.Value.subst, BC.Value.AllLiveLifetimes]

theorem allLive_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).AllLiveLifetimes Γ) :
    ∀ {τ : BC.Value}, τ.AllLiveLifetimes Ξ → (τ.subst σ).AllLiveLifetimes Γ :=
  fun {τ} h => allLive_subst_gen τ σ hlive hvars h

private theorem fold_union_forall {A B : Type*} [DecidableEq B] {P : B → Prop}
    {f : A → Finset B} {xs : List A} {s : Finset B}
    (hs : ∀ a ∈ s, P a) (hx : ∀ x ∈ xs, ∀ a ∈ f x, P a) :
    ∀ a ∈ xs.foldl (fun acc x => acc ∪ f x) s, P a := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
      apply ih ?_ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hs a ha
      · exact hx x (List.mem_cons_self ..) a ha

private theorem wellFormedRec_typeVars {D : BC.DeclCtx} {Δ : BC.TyVarCtx} :
    ∀ {τ : BC.Value}, τ.WellFormedRec D Δ → ∀ a ∈ τ.typeVars, a ∈ Δ.names := by
  intro τ
  induction τ using BC.Value.induct with
  | symbolic s l => intro h; simp [BC.Value.typeVars]
  | ifThenElse s left right ihl ihr =>
      intro h a ha
      rw [BC.Value.WellFormedRec.ifThenElse_iff] at h
      simp only [BC.Value.typeVars] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ihl h.2.1 a ha
      · exact ihr h.2.2 a ha
  | lit l => intro h; simp [BC.Value.typeVars]
  | fnPtr n C τs τ ihs ih =>
      intro h
      rw [BC.Value.WellFormedRec.fnPtr_iff] at h
      simp only [BC.Value.typeVars]
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact fold_union_forall (by simp) (fun τ' hτ' => ihs τ' hτ' (h.1 τ' hτ')) a ha
      · exact ih h.2 a ha
  | var x =>
      intro h a ha
      have he : a = x := by simpa only [BC.Value.typeVars, Finset.mem_singleton] using ha
      subst a
      exact BC.Value.WellFormedRec.var_iff.mp h
  | tuple τs ih =>
      intro h
      rw [BC.Value.WellFormedRec.tuple_iff] at h
      simp only [BC.Value.typeVars]
      exact fold_union_forall (by simp) (fun τ hτ => ih τ hτ (h τ hτ))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h a ha
      rw [BC.Value.WellFormedRec.mutBorrow_iff] at h
      simp only [BC.Value.typeVars] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ihp h.2.1 a ha
      · exact ihc h.2.2 a ha
  | resLoan α p c β f ihp ihc ihf =>
      intro h a ha
      rw [BC.Value.WellFormedRec.resLoan_iff] at h
      simp only [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact ihp h.2.2.1 a ha
      · exact ihc h.2.2.2.1 a ha
      · exact ihf h.2.2.2.2 a ha
  | resBorrow α p β f ihp ihf =>
      intro h a ha
      rw [BC.Value.WellFormedRec.resBorrow_iff] at h
      simp only [BC.Value.typeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact ihp h.2.1 a ha
      · exact ihf h.2.2 a ha
  | shrBorrow α τ ih =>
      simpa only [BC.Value.WellFormedRec.shrBorrow_iff, BC.Value.typeVars] using ih
  | mutLoan α τ ih =>
      simpa only [BC.Value.WellFormedRec.mutLoan_iff, BC.Value.typeVars] using ih
  | shrLoan α τ ih =>
      simpa only [BC.Value.WellFormedRec.shrLoan_iff, BC.Value.typeVars] using ih
  | box τ ih => simpa only [BC.Value.WellFormedRec.box_iff, BC.Value.typeVars] using ih
  | adt T αs τs ih =>
      intro h
      rw [BC.Value.WellFormedRec.adt_iff] at h
      simp only [BC.Value.typeVars]
      exact fold_union_forall (by simp) (fun τ hτ => ih τ hτ (h.2 τ hτ))
  | cons T n τs υs ihτ ihυ =>
      intro h a ha
      rw [BC.Value.WellFormedRec.cons_iff] at h
      simp only [BC.Value.typeVars] at ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact fold_union_forall (by simp)
          (fun τ hτ => ihτ τ hτ (h.1 τ hτ)) a ha
      · exact fold_union_forall (by simp)
          (fun υ hυ => ihυ υ hυ (h.2.2 υ hυ)) a ha
  | bot τ ih => simpa only [BC.Value.WellFormedRec.bot_iff, BC.Value.typeVars] using ih

theorem wellFormed_typeVars {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ : BC.Value}
    (h : τ.WellFormed D Δ) : ∀ a ∈ τ.typeVars, a ∈ Δ.names :=
  wellFormedRec_typeVars h.toRec

theorem callee_wellFormed_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlen : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ) (h : τ.WellFormed D f_d.tyVarCtx) :
    (τ.subst σ).WellFormed D Δ := by
  apply subst_wellFormed hD hnd hlen hσty hargs h
  intro a ha
  exact List.mem_toFinset.mpr (wellFormed_typeVars h a ha)

theorem callee_wellFormedV_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlen : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ τ ∈ τs, τ.WellFormedV D Δ) (h : τ.WellFormedV D f_d.tyVarCtx) :
    (τ.subst σ).WellFormedV D Δ := by
  apply subst_wellFormedV hD hnd hlen hσty hargs h
  intro a ha
  exact List.mem_toFinset.mpr (wellFormedRec_typeVars h.2 a ha)

theorem callee_allValid_subst {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hargs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) (h : τ.AllValidLifetimes Ξ) :
    (τ.subst σ).AllValidLifetimes (liftContext Γ Ξ σ.applyLft) :=
  allValid_subst
    (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
    (fun a => BC.Value.AllValidLifetimes.monoLive
      (fun α ha => (liftContext_live _ _ _ α).mpr (Or.inl ha))
      (callee_type_variable_allValid hσty hfallback hargs a)) h

/-- `callee_allValid_subst` for live lifetimes (`Eval-Call` checks the type
    arguments are live). -/
theorem callee_allLive_subst {Γ Ξ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {τs : List BC.Value} {τ : BC.Value}
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hargs : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ) (h : τ.AllLiveLifetimes Ξ) :
    (τ.subst σ).AllLiveLifetimes (liftContext Γ Ξ σ.applyLft) := by
  refine allLive_subst (fun α ha => (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩))
    (fun a => ?_) h
  by_cases ha : a ∈ f_d.typeVars
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact BC.Value.AllLiveLifetimes.monoLive
      (fun α hα => (liftContext_live _ _ _ α).mpr (Or.inl hα)) _
      (hargs _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi))))
  · rw [hfallback a ha]
    trivial

theorem env_allValid_subst {Ξ Γ : BC.LftCtx} {σ : BC.Subst} {Ω : BC.Env}
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hvars : ∀ a, (σ.applyTy a).AllValidLifetimes Γ)
    (h : BC.Env.AllValidLifetimes Ξ Ω) :
    BC.Env.AllValidLifetimes Γ (substEnv σ Ω) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact allValid_subst hlive hvars (h q hq)

end BorrowCheck.LLBCA.Call

end
