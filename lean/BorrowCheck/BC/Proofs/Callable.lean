/-
  BorrowCheck.BC.Proofs.Callable — monotonicity of callability and of
  endability.

  `Value.CallableAt` is monotone in its two liveness predicates. Endability is
  preserved by a context weakening that kills no lifetime (dead lifetimes of
  the weaker context are already dead): its premises only read deadness, the
  subtyping judgement and the forgettable judgement.
-/
module

public import BorrowCheck.BC.Callable
public import BorrowCheck.BC.Endable
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.HR.OpenPrelude
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.HR.TrivEq
public import BorrowCheck.BC.Proofs.Equivariance

@[expose] public section

namespace BorrowCheck.BC

/-- Callability is monotone in the liveness predicates. -/
theorem Value.CallableAt.mono {D : DeclCtx} {Δ : TyVarCtx}
    {live live' : LftCtx → Option LftVar → Prop} (hl : ∀ Γ α, live Γ α → live' Γ α) :
    ∀ (τ : Value) (Γ : LftCtx), τ.CallableAt D Δ live Γ → τ.CallableAt D Δ live' Γ := by
  intro τ
  induction τ using Value.induct_open with
  | lit => intro Γ h; rw [Value.CallableAt] at h ⊢; exact h
  | var => intro Γ h; rw [Value.CallableAt] at h ⊢; exact h
  | symbolic => intro Γ h; rw [Value.CallableAt] at h; exact h.elim
  | bot => intro Γ h; rw [Value.CallableAt] at h; exact h.elim
  | mutLoan => intro Γ h; rw [Value.CallableAt] at h; exact h.elim
  | shrLoan => intro Γ h; rw [Value.CallableAt] at h; exact h.elim
  | resLoan => intro Γ h; rw [Value.CallableAt] at h; exact h.elim
  | resBorrow => intro Γ h; rw [Value.CallableAt] at h; exact h.elim
  | ifThenElse => intro Γ h; rw [Value.CallableAt] at h; exact h.elim
  | tuple τs ih =>
      intro Γ h
      rw [Value.CallableAt] at h ⊢
      exact fun τ hτ => ih τ hτ Γ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro Γ h
      rw [Value.CallableAt] at h ⊢
      exact ⟨hl Γ α h.1, ihp Γ h.2.1, ihc Γ h.2.2⟩
  | shrBorrow α τ ih =>
      intro Γ h
      rw [Value.CallableAt] at h ⊢
      exact ⟨hl Γ α h.1, ih Γ h.2⟩
  | box τ ih =>
      intro Γ h
      rw [Value.CallableAt] at h ⊢
      exact ih Γ h
  | adt T αs τs ih =>
      intro Γ h
      rw [Value.CallableAt] at h ⊢
      obtain ⟨T_d, hd, hc, hαs, hτs⟩ := h
      exact ⟨T_d, hd, hc, fun α hα => hl Γ α (hαs α hα), fun τ hτ => ih τ hτ Γ (hτs τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro Γ h
      rw [Value.CallableAt] at h ⊢
      exact fun υ hυ => ihυ υ hυ Γ (h υ hυ)
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ h
      rw [Value.CallableAt] at h ⊢
      obtain ⟨βs, hfr, hτs, hτ⟩ := h
      exact ⟨βs, hfr, fun τ' hτ' => (ihopen 0 (βs.map some)).1 τ' hτ' _ (hτs τ' hτ'),
        (ihopen 0 (βs.map some)).2 _ hτ⟩

/-- `EndableSel` is preserved entrywise. -/
theorem Values.EndableSel.map {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τs : List Value} {bs : List Bool}
    (hf : ∀ τ ∈ τs, τ.Endable D Δ Γ → τ.Endable D Δ Γ')
    (h : Values.EndableSel D Δ Γ τs bs) :
    Values.EndableSel D Δ Γ' τs bs := by
  induction τs generalizing bs with
  | nil => trivial
  | cons τ τs ih =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun hb => hf τ (by simp) (h.1 hb),
            ih (fun σ hσ => hf σ (by simp [hσ])) h.2⟩

/-- `EndableAll` is preserved entrywise. -/
theorem Values.EndableAll.map {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τs : List Value}
    (hf : ∀ τ ∈ τs, τ.Endable D Δ Γ → τ.Endable D Δ Γ')
    (h : Values.EndableAll D Δ Γ τs) :
    Values.EndableAll D Δ Γ' τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨hf τ (by simp) h.1, ih (fun σ hσ => hf σ (by simp [hσ])) h.2⟩

/-- Endability is preserved by a context weakening that kills no lifetime. -/
theorem Value.Endable.mono_deadBack {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    (hΓΓ' : Ctx.Le Γ Γ') (hDeadBack : ∀ α : Option LftVar, LftDead Γ' α → LftDead Γ α) :
    ∀ (τ : Value), τ.Endable D Δ Γ → τ.Endable D Δ Γ' := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.Endable]
  | var => intro _; simp only [Value.Endable]
  | tuple τs ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact Values.EndableAll.map ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨fun hd => (h.1 (hDeadBack _ hd)).mono hΓΓ', ihc h.2⟩
  | shrBorrow => intro _; simp only [Value.Endable]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ih h
  | shrLoan α τ ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ih h
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨ihc h.1, ihf h.2.1, fun hd => (h.2.2 (hDeadBack _ hd)).mono hΓΓ'⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨ihp h.1, fun hd => (h.2 (hDeadBack _ hd)).mono hΓΓ'⟩
  | box τ ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      obtain ⟨T_d, hT, h⟩ := h
      refine ⟨T_d, hT, ?_⟩
      by_cases hp : AdtLftPending Γ' αs
      · have hp₀ : AdtLftPending Γ αs := by
          obtain ⟨i, hi, hd⟩ := hp
          exact ⟨i, hi, hDeadBack _ hd⟩
        rw [if_pos hp₀] at h
        rw [if_pos hp]
        exact h.mono hΓΓ'
      · have hp₀ : ¬ AdtLftPending Γ αs := by
          rintro ⟨i, hi, hd⟩
          exact hp ⟨i, hi, hΓΓ'.lftDead hd⟩
        rw [if_neg hp₀] at h
        rw [if_neg hp]
        exact Values.EndableSel.map ih h
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact Values.EndableAll.map ihυ h
  | bot => intro _; simp only [Value.Endable]
  | fnPtr => intro _; simp only [Value.Endable]
  | symbolic => intro _; simp only [Value.Endable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩


theorem LftLiveOpt.live_of_mem {Γ : LftCtx} {α : Lifetime} {β : Option LftVar}
    (h : BC.LftLiveOpt Γ β) (hm : α ∈ LftVar.freeLifetimes β) : BC.LftLive Γ α := by
  rw [LftVar.mem_freeLifetimes] at hm
  subst hm
  exact h

/-- Every lifetime of a type with valid lifetimes is live. -/
theorem Value.AllValidLifetimes.live_of_mem {Γ : LftCtx} {α : Lifetime}
    (τ : BC.Value) (h : τ.AllValidLifetimes Γ) (hm : α ∈ τ.lifetimes) : BC.LftLive Γ α :=
  Value.lifetimes_allLive h α hm

/-- The free lifetimes of the instantiated declared constraints come from the
    lifetime arguments. -/
theorem FunDecl.mem_instConstraints_lifetimes {f_d : FunDecl}
    {αs : List (Option LftVar)} {α : Lifetime} {C : List LftVarConstraint}
    (hC : ∀ c ∈ C, c ∈ f_d.instConstraints αs) (hα : α ∈ LftVarConstraint.lifetimes C) :
    some (.free α) ∈ αs := by
  obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hα
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp (hC c hc)
  have hmem : ∀ {β : Lifetime}, f_d.binders.lftArg αs β = some (.free α) →
      some (.free α) ∈ αs := by
    intro β heq
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := f_d.binders) (αs := αs) (α := β) with h | h
    · rw [heq] at h
      cases h
    · rwa [heq] at h
  rcases hm with hm | hm
  · exact hmem (LftVar.mem_freeLifetimes.mp hm)
  · exact hmem (LftVar.mem_freeLifetimes.mp hm)


/-- A locally closed lifetime under the binders `A` stays locally closed under
    more outer binders. -/
theorem LftVar.ClosedIn.of_prefix {α : Option LftVar} {A : List Nat}
    (B : List Nat) (h : LftVar.ClosedIn A α) : LftVar.ClosedIn (A ++ B) α := by
  rcases α with _ | (a | ⟨d, i⟩)
  · trivial
  · trivial
  · simp only [LftVar.ClosedIn] at h ⊢
    cases hd : A[d]? with
    | none => rw [hd] at h; exact h.elim
    | some m =>
        rw [hd] at h
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).1, hd]
        exact h




/-- The type arguments related by the premises of `SharedSubtype-Adt` have the
    same shapes. -/
theorem TypeDecl.sharedArgs_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    τs.map Value.shape = τs'.map Value.shape := by
  refine List.ext_getElem (by simpa using hlen) fun j hj _ => ?_
  simp only [List.length_map] at hj
  simp only [List.getElem_map]
  exact (hτ j hj).toShape

/-- Mapping the free part of an optional lifetime keeps it locally closed. -/
theorem LftVar.LC_mapFree (g : Option Lifetime → Option Lifetime) {A : List Nat} :
    ∀ {α : Option LftVar}, LftVar.ClosedIn A α → LftVar.ClosedIn A (LftVar.mapFree g α)
  | none, _ => LftVar.LC_ofOpt A (g none)
  | some (.free α), _ => LftVar.LC_ofOpt A (g (some α))
  | some (.bound _), h => h

/-- Mapping the free lifetimes of constraints keeps them locally closed. -/
theorem LftVarConstraint.LC_mapFree {g : Option Lifetime → Option Lifetime} {A : List Nat}
    {C : List LftVarConstraint}
    (h : ∀ c ∈ C, LftVar.ClosedIn A c.shorter ∧ LftVar.ClosedIn A c.longer) :
    ∀ c ∈ LftVarConstraint.mapFree g C, LftVar.ClosedIn A c.shorter ∧ LftVar.ClosedIn A c.longer := by
  intro c hc
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hc
  exact ⟨LftVar.LC_mapFree g (h γ hγ).1, LftVar.LC_mapFree g (h γ hγ).2⟩


/-- A free lifetime of a mapped lifetime is live, when the map preserves liveness
    and the free lifetimes of the source are live. -/
theorem LftVar.live_of_mem_mapFree {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a)))
    {x : Option LftVar} (hx : ∀ β ∈ LftVar.freeLifetimes x, LftLive Γ β) {α : Lifetime}
    (hα : α ∈ LftVar.freeLifetimes (LftVar.mapFree g x)) : LftLive Γ' α := by
  rcases x with _ | (a | b)
  · have h' := hg none trivial
    simp only [LftVar.mapFree, LftVar.mem_freeLifetimes, LftVar.ofOpt_eq_some_free] at hα
    rw [hα] at h'
    exact h'
  · have h' := hg (some a) (hx a (by simp))
    simp only [LftVar.mapFree, LftVar.mem_freeLifetimes, LftVar.ofOpt_eq_some_free] at hα
    rw [hα] at h'
    exact h'
  · simp [LftVar.mapFree] at hα

/-- `LftVar.live_of_mem_mapFree` for the free lifetimes of a constraint list. -/
theorem LftVarConstraint.live_of_mem_mapFree {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a)))
    {C : List LftVarConstraint} (hC : ∀ β ∈ LftVarConstraint.lifetimes C, LftLive Γ β) :
    ∀ α ∈ LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C), LftLive Γ' α := by
  intro α hα
  obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hα
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  rcases hm with hm | hm
  · exact LftVar.live_of_mem_mapFree hg (fun β hβ =>
      hC β (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl hβ⟩)) hm
  · exact LftVar.live_of_mem_mapFree hg (fun β hβ =>
      hC β (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr hβ⟩)) hm

/-- Valid lifetimes survive a lifetime map that sends valid lifetimes to valid
    lifetimes (`⊥` annotations and constructor layout arguments are not
    inspected). -/
theorem Value.AllValidLifetimes.mapOpt {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a))) :
    ∀ (τ : Value), τ.AllValidLifetimes Γ →
      (τ.mapOptLifetimes g).AllValidLifetimes Γ' := by
  suffices h : ∀ (τ : Value) (Γ Γ' : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a))) →
      τ.AllValidLifetimes Γ → (τ.mapOptLifetimes g).AllValidLifetimes Γ' from
    fun τ => h τ Γ Γ' g hg
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp [Value.mapOptLifetimes, Value.AllValidLifetimes]
  case var => intros; simp [Value.mapOptLifetimes, Value.AllValidLifetimes]
  case symbolic => intros; simp [Value.mapOptLifetimes, Value.AllValidLifetimes]
  case bot => intros; simp [Value.mapOptLifetimes, Value.AllValidLifetimes]
  case tuple =>
    intro τs ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ Γ Γ' g hg (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, ihp Γ Γ' g hg h.2.1, ihc Γ Γ' g hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, ih Γ Γ' g hg h.2⟩
  case mutLoan =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, ih Γ Γ' g hg h.2⟩
  case shrLoan =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, ih Γ Γ' g hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, LftLiveOpt.mapFree hg h.2.1, ihp Γ Γ' g hg h.2.2.1,
      ihc Γ Γ' g hg h.2.2.2.1, ihf Γ Γ' g hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, LftLiveOpt.mapFree hg h.2.1, ihp Γ Γ' g hg h.2.2.1,
      ihf Γ Γ' g hg h.2.2.2⟩
  case box =>
    intro τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes]
    exact ih Γ Γ' g hg h
  case adt =>
    intro T αs τs ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    simp only [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      exact LftLiveOpt.mapFree hg (h.1 α hα)
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ Γ Γ' g hg (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' g hg h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ Γ Γ' g hg (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes]
    exact ⟨ih₀ Γ Γ' g hg h.1, ih₁ Γ Γ' g hg h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' g hg h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Γ'.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes)) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    have hfr' := hfr.mono (Y := Γ'.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimes g).allLifetimes)
      Finset.subset_union_right
    obtain ⟨hlC, hlτs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' := LftLiveOpt.fixOn_addLives hg βs
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) →
        ((v.openBody (βs.map some)).mapOptLifetimes (Lifetime.fixOn βs g)).AllValidLifetimes
          (Γ'.addLives βs) →
        ((v.mapOptLifetimes g).openBody (βs.map some)).AllValidLifetimes (Γ'.addLives βs) := by
      intro v hv hval
      have hfix := Value.mapOptLifetimes_fixOn g (τ := v) fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix, Value.openBody, ← Lifetime.fixOn_map βs g, ← Value.mapOptLifetimes_openLft]
      exact hval
    rw [Value.mapOptLifetimes, Value.AllValidLifetimes]
    refine ⟨βs, ?_, ?_, ?_, ?_⟩
    · rw [← Value.mapOptLifetimes]
      exact hfr'
    · rw [← LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← LftVarConstraint.mapFree_openBody _ (Lifetime.fixOn_map βs g)]
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ⟨LftLiveOpt.mapFree hg' (hC c₀ hc₀).1, LftLiveOpt.mapFree hg' (hC c₀ hc₀).2⟩
    · rw [Values.allValidLifetimes_iff]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hy
      exact hcomp τ' (hlτs τ' hτ') ((ihop 0 (βs.map some)).1 τ' hτ' _ _ _ hg' (hτs τ' hτ'))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 _ _ _ hg' hτ)


/-- `Value.AllValidLifetimes.mapOpt` for the map leaving layout annotations. -/
theorem Value.AllValidLifetimes.mapOptNoLayout {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a))) :
    ∀ (τ : Value), τ.AllValidLifetimes Γ →
      (τ.mapOptLifetimesNoLayout g).AllValidLifetimes Γ' := by
  suffices h : ∀ (τ : Value) (Γ Γ' : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a))) →
      τ.AllValidLifetimes Γ → (τ.mapOptLifetimesNoLayout g).AllValidLifetimes Γ' from
    fun τ => h τ Γ Γ' g hg
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  case var => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  case symbolic => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  case bot => intros; simp [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  case tuple =>
    intro τs ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ Γ Γ' g hg (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, ihp Γ Γ' g hg h.2.1, ihc Γ Γ' g hg h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, ih Γ Γ' g hg h.2⟩
  case mutLoan =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, ih Γ Γ' g hg h.2⟩
  case shrLoan =>
    intro α τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, ih Γ Γ' g hg h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, LftLiveOpt.mapFree hg h.2.1, ihp Γ Γ' g hg h.2.2.1,
      ihc Γ Γ' g hg h.2.2.2.1, ihf Γ Γ' g hg h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
    exact ⟨LftLiveOpt.mapFree hg h.1, LftLiveOpt.mapFree hg h.2.1, ihp Γ Γ' g hg h.2.2.1,
      ihf Γ Γ' g hg h.2.2.2⟩
  case box =>
    intro τ ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
    exact ih Γ Γ' g hg h
  case adt =>
    intro T αs τs ih Γ Γ' g hg h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    simp only [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      exact LftLiveOpt.mapFree hg (h.1 α hα)
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ Γ Γ' g hg (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ Γ' g hg h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ Γ Γ' g hg (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ Γ' g hg h
    rw [Value.AllValidLifetimes] at h
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
    exact ⟨ih₀ Γ Γ' g hg h.1, ih₁ Γ Γ' g hg h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ Γ' g hg h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Γ'.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes)) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    have hfr' := hfr.mono (Y := Γ'.lifetimes ∪ ((Value.fnPtr n C τs τ).mapOptLifetimesNoLayout g).allLifetimes)
      Finset.subset_union_right
    obtain ⟨hlC, hlτs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    have hnot : ∀ x, x ∈ (Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hg' := LftLiveOpt.fixOn_addLives hg βs
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) →
        ((v.openBody (βs.map some)).mapOptLifetimesNoLayout (Lifetime.fixOn βs g)).AllValidLifetimes
          (Γ'.addLives βs) →
        ((v.mapOptLifetimesNoLayout g).openBody (βs.map some)).AllValidLifetimes (Γ'.addLives βs) := by
      intro v hv hval
      have hfix := Value.mapOptLifetimesNoLayout_fixOn g (τ := v) fun β hβ hx => hnot _ (hv _ hx) β hβ rfl
      rw [← hfix, Value.openBody, ← Value.mapOptLifetimesNoLayout_openLft _ _ (Lifetime.fixOn_map βs g)]
      exact hval
    rw [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
    refine ⟨βs, ?_, ?_, ?_, ?_⟩
    · rw [← Value.mapOptLifetimesNoLayout]
      exact hfr'
    · rw [← LftVarConstraint.mapFree_fixOn g (C := C) fun β hβ hx => hnot _ (hlC _ hx) β hβ rfl,
        ← LftVarConstraint.mapFree_openBody _ (Lifetime.fixOn_map βs g)]
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact ⟨LftLiveOpt.mapFree hg' (hC c₀ hc₀).1, LftLiveOpt.mapFree hg' (hC c₀ hc₀).2⟩
    · rw [Values.allValidLifetimes_iff]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hy
      exact hcomp τ' (hlτs τ' hτ') ((ihop 0 (βs.map some)).1 τ' hτ' _ _ _ hg' (hτs τ' hτ'))
    · exact hcomp τ hlτ ((ihop 0 (βs.map some)).2 _ _ _ hg' hτ)


/-- Replacing the dead lifetimes of `Ξ` by `∅` keeps the lifetimes valid. -/
theorem Value.AllValidLifetimes.endDead {Γ Γ' Ξ : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Ξ α → LftLive Γ' α) {τ : Value}
    (h : τ.AllValidLifetimes Γ) : (τ.endDeadLifetimes Ξ).AllValidLifetimes Γ' := by
  refine Value.AllValidLifetimes.mapOptNoLayout (fun α hα => ?_) τ h
  by_cases hd : LftDead Ξ α
  · simp only [if_pos hd]
    trivial
  · simp only [if_neg hd]
    cases α with
    | none => trivial
    | some a => exact hmap a hα (by simpa using hd)




/-- Well-formedness only depends on the names of the type-variable context. -/
theorem Value.WellFormed.names_congr {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : Δ.names = Δ'.names) (v : Value) :
    v.WellFormed D Δ ↔ v.WellFormed D Δ' := by
  revert v
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.WellFormed.lit_iff]
  case var => intro a; simp only [Value.WellFormed.var_iff, hn]
  case symbolic => intros; simp only [Value.WellFormed.symbolic_iff]
  case tuple =>
    intro τs ih
    simp only [Value.WellFormed.tuple_iff]
    exact forall₂_congr fun τ hτ => ih τ hτ
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc
    simp only [Value.WellFormed.mutBorrow_iff, ihp, ihc]
  case shrBorrow =>
    intro α τ ih
    simp only [Value.WellFormed.shrBorrow_iff, ih]
  case mutLoan =>
    intro α τ ih
    simp only [Value.WellFormed.mutLoan_iff, ih]
  case shrLoan =>
    intro α τ ih
    simp only [Value.WellFormed.shrLoan_iff, ih]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf
    simp only [Value.WellFormed.resLoan_iff, ihp, ihc, ihf]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf
    simp only [Value.WellFormed.resBorrow_iff, ihp, ihf]
  case box =>
    intro τ ih
    simp only [Value.WellFormed.box_iff, ih]
  case bot =>
    intro τ ih
    simp only [Value.WellFormed.bot_iff, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Value.WellFormed.ifThenElse_iff, ih₀, ih₁]
  case adt =>
    intro T αs τs ih
    simp only [Value.WellFormed.adt_iff]
    rw [forall₂_congr fun τ hτ => ih τ hτ]
  case cons =>
    intro T n τs υs ihτ ihυ
    simp only [Value.WellFormed.cons_iff]
    rw [forall₂_congr fun τ hτ => ihτ τ hτ, forall₂_congr fun υ hυ => ihυ υ hυ]
  case fnPtr =>
    intro n C τs τ _ _ ihop
    simp only [Value.WellFormed.fnPtr_iff]
    refine exists_congr fun βs => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact and_congr (forall₂_congr fun τ' hτ' => (ihop 0 (βs.map some)).1 τ' hτ')
      (ihop 0 (βs.map some)).2


/-- A live-or-bound lifetime is valid-or-bound. -/
theorem LftLiveOrBound.validOrBound {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveNonempty Γ α) : LftLiveOpt Γ α := by
  rcases α with _ | (a | b)
  · exact h.elim
  · exact h
  · exact h

/-- A live-or-bound lifetime is not dead. -/
theorem LftLiveOrBound.not_dead {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveNonempty Γ α) : ¬ LftDead Γ α := by
  rcases α with _ | (a | b)
  · exact h.elim
  · exact LftLiveNonempty.not_dead h
  · intro hd
    cases hd



/-- Live lifetimes are valid. -/
theorem Value.AllLiveLifetimes.allValid {Γ : LftCtx} :
    ∀ (τ : Value), τ.AllLiveLifetimes Γ → τ.AllValidLifetimes Γ := by
  suffices h : ∀ (τ : Value) (Γ : LftCtx), τ.AllLiveLifetimes Γ → τ.AllValidLifetimes Γ from
    fun τ => h τ Γ
  have hα : ∀ {Γ : LftCtx} {α : Option LftVar}, LftLiveNonempty Γ α → LftLiveOpt Γ α :=
    fun h => LftLiveOrBound.validOrBound h
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp [Value.AllValidLifetimes]
  case var => intros; simp [Value.AllValidLifetimes]
  case symbolic => intros; simp [Value.AllValidLifetimes]
  case bot => intros; simp [Value.AllValidLifetimes]
  case tuple =>
    intro τs ih Γ h
    rw [Value.AllLiveLifetimes, Values.allLiveLifetimes_iff] at h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    exact fun τ hτ => ih τ hτ Γ (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.AllValidLifetimes]
    exact ⟨hα h.1, ihp Γ h.2.1, ihc Γ h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.AllValidLifetimes]
    exact ⟨hα h.1, ih Γ h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.AllValidLifetimes]
    exact ⟨hα h.1, ih Γ h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.AllValidLifetimes]
    exact ⟨hα h.1, ih Γ h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.AllValidLifetimes]
    exact ⟨hα h.1, hα h.2.1, ihp Γ h.2.2.1, ihc Γ h.2.2.2.1, ihf Γ h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.AllValidLifetimes]
    exact ⟨hα h.1, hα h.2.1, ihp Γ h.2.2.1, ihf Γ h.2.2.2⟩
  case box =>
    intro τ ih Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.AllValidLifetimes]
    exact ih Γ h
  case adt =>
    intro T αs τs ih Γ h
    rw [Value.AllLiveLifetimes, Values.allLiveLifetimes_iff] at h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    exact ⟨fun α hα' => hα (h.1 α hα'), fun τ hτ => ih τ hτ Γ (h.2 τ hτ)⟩
  case cons =>
    intro T n τs υs _ ihυ Γ h
    rw [Value.AllLiveLifetimes, Values.allLiveLifetimes_iff] at h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    exact fun υ hυ => ihυ υ hυ Γ (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.AllValidLifetimes]
    exact ⟨ih₀ Γ h.1, ih₁ Γ h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    rw [Value.AllLiveLifetimes] at h
    obtain ⟨βs, hfr, hC, hτs, hτ⟩ := h
    rw [Values.allLiveLifetimes_iff] at hτs
    rw [Value.AllValidLifetimes]
    refine ⟨βs, hfr, fun c hc => ⟨hα (hC c hc).1, hα (hC c hc).2⟩, ?_,
      (ihop 0 (βs.map some)).2 _ hτ⟩
    rw [Values.allValidLifetimes_iff]
    intro x hx
    obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
    exact (ihop 0 (βs.map some)).1 τ' hτ' _ (hτs _ (List.mem_map_of_mem hτ'))

/-- `Γ ⊢ live(τ)` implies `endable(𝒟, Δ, Γ, τ)` for a well-formed `τ`: every
    guard of `endable` asks for a dead (or empty) lifetime, which `live`
    excludes. Well-formedness supplies the declaration lookup of the ADT case.
    This is why `Rv-FnPtr` and `Eval-Call` need no endability premise on their
    type arguments (`doc/BC/10-rvalue.typ`, `doc/BC/13-statements.typ`). -/
theorem Value.AllLiveLifetimes.endableRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (τ : Value), τ.WellFormedL D Δ → τ.AllLiveLifetimes Γ → τ.Endable D Δ Γ := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _ _; simp only [Value.Endable]
  | var => intro _ _; simp only [Value.Endable]
  | tuple τs ih =>
      intro hw h
      simp only [Value.WellFormedL] at hw
      simp only [Value.AllLiveLifetimes] at h
      rw [Values.allLive_iff] at h
      simp only [Value.Endable]
      exact Values.EndableAll.of_mem fun τ hτ => ih τ hτ (hw τ hτ) (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hw h
      simp only [Value.WellFormedL] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨fun hd => absurd hd h.1.not_dead, ihc hw.2.2 h.2.2⟩
  | shrBorrow => intro _ _; simp only [Value.Endable]
  | mutLoan α τ ih =>
      intro hw h
      simp only [Value.WellFormedL] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ih hw h.2
  | shrLoan α τ ih =>
      intro hw h
      simp only [Value.WellFormedL] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ih hw h.2
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hw h
      simp only [Value.WellFormedL] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨ihc hw.2.2.2.1 h.2.2.2.1, ihf hw.2.2.2.2 h.2.2.2.2,
        fun hd => absurd hd h.1.not_dead⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hw h
      simp only [Value.WellFormedL] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨ihp hw.2.1 h.2.2.1, fun hd => absurd hd h.2.1.not_dead⟩
  | box τ ih =>
      intro hw h
      simp only [Value.WellFormedL] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ih hw h
  | adt T αs τs ih =>
      intro hw h
      simp only [Value.WellFormedL] at hw
      simp only [Value.AllLiveLifetimes] at h
      rw [Values.allLive_iff] at h
      obtain ⟨⟨T_d, hT, -, -⟩, hwτ⟩ := hw
      have hnp : ¬ AdtLftPending Γ αs := by
        rintro ⟨i, hi, hd⟩
        exact (h.1 _ (List.getElem_mem hi)).not_dead hd
      simp only [Value.Endable]
      exact ⟨T_d, hT, by
        rw [if_neg hnp]
        exact Values.EndableSel.of_mem fun τ hτ => ih τ hτ (hwτ τ hτ) (h.2 τ hτ)⟩
  | cons T n τs υs ihτ ihυ =>
      intro hw h
      simp only [Value.WellFormedL] at hw
      simp only [Value.AllLiveLifetimes] at h
      rw [Values.allLive_iff] at h
      simp only [Value.Endable]
      exact Values.EndableAll.of_mem fun υ hυ => ihυ υ hυ (hw.2.2 υ hυ) (h υ hυ)
  | bot => intro _ _; simp only [Value.Endable]
  | fnPtr => intro _ _; simp only [Value.Endable]
  | symbolic => intro _ _; simp only [Value.Endable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hw h
      simp only [Value.WellFormedL] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨ih₀ hw.2.1 h.1, ih₁ hw.2.2 h.2⟩

/-- `Value.AllLiveLifetimes.endableRec` from a well-formed type. -/
theorem Value.AllLiveLifetimes.endable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (τ : Value) (hw : τ.WellFormed D Δ) (h : τ.AllLiveLifetimes Γ) : τ.Endable D Δ Γ :=
  Value.AllLiveLifetimes.endableRec τ hw.toL h

/-- List version of `Value.AllLiveLifetimes.endable`. -/
theorem Values.AllLiveLifetimes.endable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value} (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (h : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ) : Values.Endable D Δ Γ τs :=
  fun τ hτ => Value.AllLiveLifetimes.endable τ (hw τ hτ) (h τ hτ)

/-- Callability implies callability where `∅` is considered live. -/
theorem Value.Callable.callableAtValid {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Value}
    (h : τ.Callable D Δ Γ) :
    τ.CallableAt D Δ LftLiveOpt Γ :=
  Value.CallableAt.mono (fun _ _ h => LftLiveNonempty.valid h) τ Γ h

/-- A value locally closed under no binder is locally closed under one binder. -/
theorem Value.LC_single_of_nil {τ : Value} (h : τ.ClosedIn []) (n : Nat) : τ.ClosedIn [n] := by
  have hlc := Value.LC_shiftLft τ [] 0 n h
  rwa [Value.shiftLft_of_LC τ [] 0 h (Nat.le_refl 0)] at hlc



/-- The lifetime arguments of `Eval-Call` and `Rv-FnPtr` (free lifetimes, or
    lifetimes `⟨0, m⟩` with `m < n`) are locally closed under the binder of the
    pointer type. -/
theorem LftVar.LC_of_fnPtrArg {n : Nat} {ℓ : LftVar}
    (h : (∃ α, ℓ = .free α ∧ LftLive Γ α) ∨ (∃ m < n, ℓ = .bound ⟨0, m⟩)) :
    LftVar.ClosedIn [n] (some ℓ) := by
  rcases h with ⟨α, rfl, -⟩ | ⟨m, hm, rfl⟩
  · trivial
  · exact (LftVar.LC_bound_iff [n] ⟨0, m⟩).mpr ⟨n, rfl, hm⟩

/-- The instantiated signature of a declared function. -/
theorem DeclCtx.HasFunDecl.fnSig_eq {D : DeclCtx} {f : String} {f_d : FunDecl}
    (h : D.HasFunDecl f f_d) (γs : List Lifetime) (αs : List (Option LftVar))
    (τs : List Value) :
    D.fnSig f γs αs τs = f_d.sig γs αs τs := by
  unfold DeclCtx.fnSig
  rw [h]



/-- At present lifetime arguments, the lifetime substitution of a declaration
    agrees with its binder instantiation. -/
theorem FunDecl.lftSubst_eq_lftArg (f_d : FunDecl) (αs : List Lifetime) (α : Lifetime) :
    f_d.lftSubst αs α = f_d.binders.lftArg (αs.map some) α := by
  simp only [FunDecl.lftSubst, FunDecl.binders, TypeDecl.lftArg,
    List.findIdx?_map, Function.comp_def]
  cases f_d.lifetimes.findIdx? (fun β => β = α) with
  | none => rfl
  | some i =>
      simp only [List.getElem?_map]
      cases αs[i]? with
      | none => rfl
      | some β => rfl



/-- The type heads reachable by shared subtyping from a function-pointer type:
    function pointers, `⊥` and type-level (mutable, shared or reserved) loans
    around them. -/
def Value.FnReachable : Value → Prop
  | .fnPtr _ _ _ _ => True
  | .bot _ => True
  | .mutLoan _ τ => τ.FnReachable
  | .shrLoan _ τ => τ.FnReachable
  | .resLoan _ _ _ _ τ_f => τ_f.FnReachable
  | _ => False

/-- Shared subtyping out of a function-pointer type only reaches function
    pointers, `⊥` and type-level loans around them. -/
theorem SharedSubtype.fnReachable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') :
    τ.FnReachable → τ'.FnReachable := by
  refine @SharedSubtype.rec D Δ
      (fun _ τ τ' _ => τ.FnReachable → τ'.FnReachable)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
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
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ τ τ' h
  case sRefl =>
    intro Γ v₀ τ he hr
    subst he
    exact hr
  case sTransRule =>
    intro Γ τ₀ τ₁ τ₂ _ _ ih₁ ih₂ hr
    exact ih₂ (ih₁ hr)
  case sMutLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ _ ih hr
    subst he he'
    exact ih hr
  case sShrLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanDeadLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ _ ih hr
    subst he he'
    exact ih hr
  case sShrLoanLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sShrLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sResLoan =>
    intro Γ v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he he' _ _ _ _ _ _ ih hr
    subst he he'
    exact ih hr
  case sResLoanActivate =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr
  case sResLoanDeadRight =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr
  case sBot =>
    intro Γ v₀ v₁ τ τ_p _ he' _ _
    subst he'
    trivial
  case sFnPtr =>
    intros
    subst_vars
    trivial
  case sLiteralValue | sMutBorrow | sShrBorrow | sResBorrow | sResBorrowActivate
    | sResBorrowRight | sBox | sTuple
    | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim | sSymbolicSubtype
    | sIfThenElse =>
    intros
    subst_vars
    simp_all [Value.FnReachable]
  case sCovariant | sContravariant | sInvariant | refl | transRule | literalValue
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowActivate
    | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight | shrLoanSubsumed
    | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame
    | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant | fVar | fBox
    | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow
    | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse =>
    intros
    trivial

/-- The shared views of a function-pointer type, relative to a lifetime
    context: function pointers, `⊥`, and type-level loans around them, where a
    mutable loan is only entered once its lifetime is dead and a reserved loan's
    reservation is dead (so BC cannot enter its current type). -/
def Value.FnView (Γ : LftCtx) : Value → Prop
  | .fnPtr _ _ _ _ => True
  | .bot _ => True
  | .mutLoan α τ => LftDead Γ α → τ.FnView Γ
  | .shrLoan _ τ => τ.FnView Γ
  | .resLoan α _ _ β τ_f => LftDead Γ α ∧ (LftDead Γ β → τ_f.FnView Γ)
  | _ => False

/-- Shared subtyping out of a function-pointer view stays a function-pointer
    view. -/
theorem SharedSubtype.fnView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') :
    τ.FnView Γ → τ'.FnView Γ := by
  refine @SharedSubtype.rec D Δ
      (fun Γ τ τ' _ => τ.FnView Γ → τ'.FnView Γ)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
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
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ τ τ' h
  case sRefl =>
    intro Γ v₀ τ he hr
    subst he
    exact hr
  case sTransRule =>
    intro Γ τ₀ τ₁ τ₂ _ _ ih₁ ih₂ hr
    exact ih₂ (ih₁ hr)
  case sMutLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' hle _ ih hr
    subst he he'
    intro hd
    exact ih (hr (hd.leDead hle))
  case sShrLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sResLoan =>
    intro Γ v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he he' hge hle _ _ _ _ ih hr
    subst he he'
    exact ⟨hr.1.leDead hge, fun hd => ih (hr.2 (hd.leDead hle))⟩
  case sResLoanActivate =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr.2
  case sResLoanDeadRight =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' hd _ _ hr
    subst he he'
    exact ⟨hd, hr⟩
  case sMutLoanDeadLeft =>
    intro Γ v₀ v₁ α τ τ' he he' hd _ ih hr
    subst he he'
    exact ih (hr hd)
  case sShrLoanLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    intro hd
    rw [LftCtx.kill_eq_of_dead hd] at ih
    exact ih hr
  case sShrLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sBot =>
    intro Γ v₀ v₁ τ τ_p _ he' _ _
    subst he'
    trivial
  case sFnPtr =>
    intros
    subst_vars
    trivial
  case sLiteralValue | sMutBorrow | sShrBorrow | sResBorrow | sResBorrowActivate
    | sResBorrowRight | sBox | sTuple
    | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim | sSymbolicSubtype
    | sIfThenElse =>
    intros
    subst_vars
    simp_all [Value.FnView]
  case sCovariant | sContravariant | sInvariant | refl | transRule | literalValue
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowActivate
    | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight | shrLoanSubsumed
    | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame
    | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant | fVar | fBox
    | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow
    | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse =>
    intros
    trivial

/-- As `Value.FnView`, where every reachable function-pointer head binds `n`
    lifetimes. -/
def Value.FnArity (n : Nat) (Γ : LftCtx) : Value → Prop
  | .fnPtr n' _ _ _ => n' = n
  | .bot _ => True
  | .mutLoan α τ => LftDead Γ α → τ.FnArity n Γ
  | .shrLoan _ τ => τ.FnArity n Γ
  | .resLoan α _ _ β τ_f => LftDead Γ α ∧ (LftDead Γ β → τ_f.FnArity n Γ)
  | _ => False

/-- Shared subtyping preserves the binder arity of the reachable
    function-pointer heads (`SharedSubtype-FnPtr` relates pointers binding the
    same number of lifetimes). -/
theorem SharedSubtype.fnArity {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n : Nat} {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') :
    τ.FnArity n Γ → τ'.FnArity n Γ := by
  refine @SharedSubtype.rec D Δ
      (fun Γ τ τ' _ => τ.FnArity n Γ → τ'.FnArity n Γ)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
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
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ τ τ' h
  case sRefl =>
    intro Γ v₀ τ he hr
    subst he
    exact hr
  case sTransRule =>
    intro Γ τ₀ τ₁ τ₂ _ _ ih₁ ih₂ hr
    exact ih₂ (ih₁ hr)
  case sMutLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' hle _ ih hr
    subst he he'
    intro hd
    exact ih (hr (hd.leDead hle))
  case sShrLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sResLoan =>
    intro Γ v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he he' hge hle _ _ _ _ ih hr
    subst he he'
    exact ⟨hr.1.leDead hge, fun hd => ih (hr.2 (hd.leDead hle))⟩
  case sResLoanActivate =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr.2
  case sResLoanDeadRight =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' hd _ _ hr
    subst he he'
    exact ⟨hd, hr⟩
  case sMutLoanDeadLeft =>
    intro Γ v₀ v₁ α τ τ' he he' hd _ ih hr
    subst he he'
    exact ih (hr hd)
  case sShrLoanLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    intro hd
    rw [LftCtx.kill_eq_of_dead hd] at ih
    exact ih hr
  case sShrLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sBot =>
    intro Γ v₀ v₁ τ τ_p _ he' _ _
    subst he'
    trivial
  case sFnPtr =>
    intros
    subst_vars
    rfl
  case sLiteralValue | sMutBorrow | sShrBorrow | sResBorrow | sResBorrowActivate
    | sResBorrowRight | sBox | sTuple
    | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim | sSymbolicSubtype
    | sIfThenElse =>
    intros
    subst_vars
    simp_all [Value.FnArity]
  case sCovariant | sContravariant | sInvariant | refl | transRule | literalValue
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowActivate
    | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight | shrLoanSubsumed
    | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame
    | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant | fVar | fBox
    | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow
    | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse =>
    intros
    trivial

/-- The shared views of a function-pointer type `φ` that keep track of the
    shared subtyping relation: as `Value.FnView`, where every reachable
    function-pointer head is a shared supertype of `φ`. -/
def Value.FnSubView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (φ : Value) : Value → Prop
  | .fnPtr n C τs τ => SharedSubtype D Δ Γ φ (.fnPtr n C τs τ)
  | .bot _ => True
  | .mutLoan α τ => LftDead Γ α → Value.FnSubView D Δ Γ φ τ
  | .shrLoan _ τ => Value.FnSubView D Δ Γ φ τ
  | .resLoan α _ _ β τ_f => LftDead Γ α ∧ (LftDead Γ β → Value.FnSubView D Δ Γ φ τ_f)
  | _ => False


/-- Copying a function-pointer view yields a function-pointer type that is a
    shared supertype of the viewed function-pointer type. -/
theorem Copy.fnSubView {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx} {φ τ τ' : Value}
    (hc : Copy Δ' τ τ') (hv : Value.FnSubView D Δ Γ φ τ) :
    (∃ n C τs τ_o, τ' = .fnPtr n C τs τ_o) ∧ SharedSubtype D Δ Γ φ τ' := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | tuple hs ht | symbolic hs ht | ifThenElse hs ht =>
      subst hs
      simp only [Value.FnSubView] at hv
  | shrLoan hs _ ih =>
      subst hs
      exact ih hv
  | fnPtr hs ht =>
      subst hs ht
      exact ⟨⟨_, _, _, _, rfl⟩, hv⟩

/-- Mapping the free part of a lifetime by the option lift of a renaming is
    renaming it. -/
@[simp] theorem LftVar.mapFree_map (σ : Lifetime → Lifetime) (α : Option LftVar) :
    LftVar.mapFree (Option.map σ) α = α.map (LftVar.rename σ) := by
  rcases α with _ | (a | b)
  · rfl
  · rfl
  · rfl

/-- A lifetime renaming is the lifetime map of its option lift. -/
theorem Value.substLifetimes_eq_mapOpt (σ : Lifetime → Lifetime) :
    ∀ τ : Value, τ.substLifetimes σ = τ.mapOptLifetimes (Option.map σ) := by
  intro τ
  induction τ using Value.induct with
  | lit => simp only [Value.substLifetimes, Value.mapOptLifetimes]
  | var => simp only [Value.substLifetimes, Value.mapOptLifetimes]
  | tuple τs ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes]
      rw [List.map_congr_left ih]
  | mutBorrow α p c ihp ihc =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ihp, ihc, LftVar.mapFree_map]
  | shrBorrow α τ ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih, LftVar.mapFree_map]
  | mutLoan α τ ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih, LftVar.mapFree_map]
  | shrLoan α τ ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih, LftVar.mapFree_map]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ihp, ihc, ihf, LftVar.mapFree_map]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ihp, ihf, LftVar.mapFree_map]
  | box τ ih => simp only [Value.substLifetimes, Value.mapOptLifetimes, ih]
  | adt T αs τs ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes]
      rw [show LftVar.mapFree (Option.map σ) = Option.map (LftVar.rename σ) from
        funext (LftVar.mapFree_map σ), List.map_congr_left ih]
  | cons T n τs υs iht ihυ =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes]
      rw [List.map_congr_left iht, List.map_congr_left ihυ]
  | bot τ ih => simp only [Value.substLifetimes, Value.mapOptLifetimes, ih]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih, LftVarConstraint.mapFree,
        LftVar.mapFree_map]
      rw [List.map_congr_left ihs]
  | symbolic => simp only [Value.substLifetimes, Value.mapOptLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih₀, ih₁]

/-- Moveability is preserved by a lifetime map that fixes `∅`. -/
theorem Value.isMoveable.mapOpt {D : DeclCtx} {Δ : TyVarCtx}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) :
    ∀ τ : Value, τ.isMoveable D Δ → (τ.mapOptLifetimes g).isMoveable D Δ := by
  have hg' : LftVar.mapFree g none = none := by
    simp only [LftVar.mapFree, hg]
    rfl
  have hall : ∀ τs : List Value, (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimes g).isMoveable D Δ) →
      Values.isMoveable D Δ τs → Values.isMoveable D Δ (τs.map (Value.mapOptLifetimes g)) := by
    intro τs ih h
    induction τs with
    | nil => trivial
    | cons τ τs ihτs =>
        exact ⟨ih τ (by simp) h.1, ihτs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  have hsel : ∀ (τs : List Value) (bs : List Bool), (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimes g).isMoveable D Δ) →
      Values.isMoveableSel D Δ τs bs →
      Values.isMoveableSel D Δ (τs.map (Value.mapOptLifetimes g)) bs := by
    intro τs
    induction τs with
    | nil => intro _ _ _; trivial
    | cons τ τs ihτs =>
        intro bs ih h
        cases bs with
        | nil => trivial
        | cons b bs =>
            exact ⟨fun hb => ih τ (by simp) (h.1 hb),
              ihτs bs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | var => intro h; simpa only [Value.mapOptLifetimes, Value.isMoveable] using h
  | tuple τs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact hall τs ih h
  | mutBorrow => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | shrBorrow => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', by rw [h.2.1]; exact hg', ihf h.2.2⟩
  | resBorrow => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | box => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | adt T αs τs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      obtain ⟨T_d, C, hd, hC, hs⟩ := h
      exact ⟨T_d, C, hd, hC, hsel τs C ih hs⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact hall υs ihυ h
  | bot => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | fnPtr => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | symbolic => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `Value.isMoveable.mapOpt` for the map leaving layout annotations. -/
theorem Value.isMoveable.mapOptNoLayout {D : DeclCtx} {Δ : TyVarCtx}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) :
    ∀ τ : Value, τ.isMoveable D Δ → (τ.mapOptLifetimesNoLayout g).isMoveable D Δ := by
  have hg' : LftVar.mapFree g none = none := by
    simp only [LftVar.mapFree, hg]
    rfl
  have hall : ∀ τs : List Value, (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimesNoLayout g).isMoveable D Δ) →
      Values.isMoveable D Δ τs → Values.isMoveable D Δ (τs.map (Value.mapOptLifetimesNoLayout g)) := by
    intro τs ih h
    induction τs with
    | nil => trivial
    | cons τ τs ihτs =>
        exact ⟨ih τ (by simp) h.1, ihτs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  have hsel : ∀ (τs : List Value) (bs : List Bool), (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimesNoLayout g).isMoveable D Δ) →
      Values.isMoveableSel D Δ τs bs →
      Values.isMoveableSel D Δ (τs.map (Value.mapOptLifetimesNoLayout g)) bs := by
    intro τs
    induction τs with
    | nil => intro _ _ _; trivial
    | cons τ τs ihτs =>
        intro bs ih h
        cases bs with
        | nil => trivial
        | cons b bs =>
            exact ⟨fun hb => ih τ (by simp) (h.1 hb),
              ihτs bs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | var => intro h; simpa only [Value.mapOptLifetimesNoLayout, Value.isMoveable] using h
  | tuple τs ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact hall τs ih h
  | mutBorrow => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | shrBorrow => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', by rw [h.2.1]; exact hg', ihf h.2.2⟩
  | resBorrow => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | box => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | adt T αs τs ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      obtain ⟨T_d, C, hd, hC, hs⟩ := h
      exact ⟨T_d, C, hd, hC, hsel τs C ih hs⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact hall υs ihυ h
  | bot => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | fnPtr => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | symbolic => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩



/-- `Value.compat_mapOptLifetimesRec`, for a well-formed type. -/
theorem Value.compat_mapOptLifetimes {D : DeclCtx} {δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : Value}
    (hw : τ.WellFormed D δ) : Compat D τ (τ.mapOptLifetimes σ) :=
  Value.compat_mapOptLifetimesRec hD σ hw.toL

/-- The type-argument lookup commutes with mapping the arguments. -/
private theorem TypeDecl.tyArg_map {T_d : TypeDecl} {τs : List Value} {e : Value → Value}
    {a : String} : T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

/-- A layout-preserving lifetime map commutes with shifting. -/
theorem Value.mapOptLifetimesNoLayout_shiftLft (g : Option Lifetime → Option Lifetime)
    (τ : Value) : ∀ c, (τ.shiftLft c).mapOptLifetimesNoLayout g =
      (τ.mapOptLifetimesNoLayout g).shiftLft c := by
  apply Value.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).mapOptLifetimesNoLayout g =
      (τ.mapOptLifetimesNoLayout g).shiftLft c)
    (motive_2 := fun τs => ∀ c, (τs.map (Value.shiftLft c)).map (Value.mapOptLifetimesNoLayout g) =
      (τs.map (Value.mapOptLifetimesNoLayout g)).map (Value.shiftLft c))
    (t := τ)
  case lit | var | symbolic =>
    intros
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout]
  case tuple =>
    intro τs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ihp, ihq, LftVar.mapFree_map_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ih, LftVar.mapFree_map_shift]
  case box =>
    intro τ ih c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ih]
  case bot =>
    intro τ _ c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ihp, ihf, LftVar.mapFree_map_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ihp, ihq, ihf,
      LftVar.mapFree_map_shift]
  case adt =>
    intro T αs τs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ih, List.map_map,
      Function.comp_def, LftVar.mapFree_map_shift]
  case cons =>
    intro T n τs υs _ ihυ c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ihs, ih, LftVarConstraint.shift,
      LftVarConstraint.mapFree, List.map_map, Function.comp_def, LftVar.mapFree_map_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ih₀, ih₁]
  case nil => intro c; rfl
  case cons =>
    intro τ τs ih ihs c
    simp only [List.map_cons, ih, ihs]

/-- A bound lifetime is never dead. -/
private theorem not_lftDead_bound {Γ : LftCtx} (b : BoundLft) :
    ¬ LftDead Γ (some (LftVar.bound b)) := by
  intro hd
  cases hd






/-- Transport of a pointwise property along index-wise related lists. -/
theorem List.forall_mem_of_getElem_rel {α β : Type} {P : α → Prop} {Q : β → Prop}
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), P xs[i] → Q (ys[i]'(hlen ▸ hi)))
    (hx : ∀ x ∈ xs, P x) : ∀ y ∈ ys, Q y := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hi' : i < xs.length := by omega
  exact h i hi' (hx _ (List.getElem_mem hi'))

/-- Ending constraints introduces no new free lifetime. -/
theorem endConstraints_lifetimes_subset {Γ : LftCtx} {C : List LftVarConstraint}
    {α : Lifetime} (hα : α ∈ LftVarConstraint.lifetimes (endConstraints Γ C)) :
    α ∈ LftVarConstraint.lifetimes C := by
  have hsub : ∀ γ : Option LftVar,
      α ∈ LftVar.freeLifetimes (if LftDead Γ γ then none else γ) →
        α ∈ LftVar.freeLifetimes γ := by
    intro γ h
    by_cases hd : LftDead Γ γ
    · simp [hd, LftVar.freeLifetimes, LftVar.toFree?] at h
    · simpa only [hd, if_false] using h
  obtain ⟨c, hc, hmem⟩ := LftVarConstraint.mem_lifetimes_iff.mp hα
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  refine LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, ?_⟩
  rcases hmem with hmem | hmem
  · exact Or.inl (hsub _ hmem)
  · exact Or.inr (hsub _ hmem)



/-- Two types related by a lifetime map `g`, read everywhere except in the
    layout annotations (the type of a bottom and the type arguments of a
    constructor application), which are unconstrained. Proof-only. -/
inductive Value.LftMapRel (g : Option Lifetime → Option Lifetime) : Value → Value → Prop
  | lit (l : Literal.Ty) : LftMapRel g (.lit l) (.lit l)
  | var (a : String) : LftMapRel g (.var a) (.var a)
  | symbolic (s : SymbolId) (l : Literal.Ty) : LftMapRel g (.symbolic s l) (.symbolic s l)
  | tuple {τs τs' : List Value} (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.tuple τs) (.tuple τs')
  | mutBorrow {α : Option LftVar} {p c p' c' : Value} :
      LftMapRel g p p' → LftMapRel g c c' →
      LftMapRel g (.mutBorrow α p c) (.mutBorrow (LftVar.mapFree g α) p' c')
  | shrBorrow {α : Option LftVar} {τ τ' : Value} :
      LftMapRel g τ τ' → LftMapRel g (.shrBorrow α τ) (.shrBorrow (LftVar.mapFree g α) τ')
  | mutLoan {α : Option LftVar} {τ τ' : Value} :
      LftMapRel g τ τ' → LftMapRel g (.mutLoan α τ) (.mutLoan (LftVar.mapFree g α) τ')
  | shrLoan {α : Option LftVar} {τ τ' : Value} :
      LftMapRel g τ τ' → LftMapRel g (.shrLoan α τ) (.shrLoan (LftVar.mapFree g α) τ')
  | resBorrow {α β : Option LftVar} {p f p' f' : Value} :
      LftMapRel g p p' → LftMapRel g f f' →
      LftMapRel g (.resBorrow α p β f)
        (.resBorrow (LftVar.mapFree g α) p' (LftVar.mapFree g β) f')
  | resLoan {α β : Option LftVar} {p c f p' c' f' : Value} :
      LftMapRel g p p' → LftMapRel g c c' → LftMapRel g f f' →
      LftMapRel g (.resLoan α p c β f)
        (.resLoan (LftVar.mapFree g α) p' c' (LftVar.mapFree g β) f')
  | box {τ τ' : Value} : LftMapRel g τ τ' → LftMapRel g (.box τ) (.box τ')
  | adt {T : String} {αs : List (Option LftVar)} {τs τs' : List Value}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.adt T αs τs) (.adt T (αs.map (LftVar.mapFree g)) τs')
  | cons {T : String} {n : Nat} {τs τs₂ υs υs' : List Value}
      (hlen : υs.length = υs'.length)
      (h : ∀ i (hi : i < υs.length), LftMapRel g υs[i] (υs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.cons T n τs υs) (.cons T n τs₂ υs')
  | bot {τ τ' : Value} : LftMapRel g (.bot τ) (.bot τ')
  | fnPtr {n : Nat} {C : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g τ τ' →
      LftMapRel g (.fnPtr n C τs τ) (.fnPtr n (LftVarConstraint.mapFree g C) τs' τ')
  | ifThenElse {s : SymbolId} {τ₀ τ₁ τ'₀ τ'₁ : Value} :
      LftMapRel g τ₀ τ'₀ → LftMapRel g τ₁ τ'₁ →
      LftMapRel g (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁)

/-- The layout-preserving lifetime map is an instance of the relation. -/
theorem Value.LftMapRel.noLayout (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, Value.LftMapRel g τ (τ.mapOptLifetimesNoLayout g) := by
  intro τ
  induction τ using Value.induct with
  | lit l => simpa only [Value.mapOptLifetimesNoLayout] using Value.LftMapRel.lit l
  | var a => simpa only [Value.mapOptLifetimesNoLayout] using Value.LftMapRel.var a
  | symbolic s l => simpa only [Value.mapOptLifetimesNoLayout] using Value.LftMapRel.symbolic s l
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .tuple (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .mutBorrow ihp ihc
  | shrBorrow α τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .shrBorrow ih
  | mutLoan α τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .mutLoan ih
  | shrLoan α τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .shrLoan ih
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .resLoan ihp ihc ihf
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .resBorrow ihp ihf
  | box τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .box ih
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .adt (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi))
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .cons (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ihυ _ (List.getElem_mem hi))
  | bot τ _ => simp only [Value.mapOptLifetimesNoLayout]; exact .bot
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .fnPtr (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi)) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .ifThenElse ih₀ ih₁

/-- Instantiating a lifetime with mapped arguments is mapping the instantiation,
    when the map fixes `∅`. -/
theorem TypeDecl.substLftVar_mapFree {T_d : TypeDecl} {αs : List (Option LftVar)}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) (a : Option LftVar) :
    T_d.substLftVar (αs.map (LftVar.mapFree g)) a = LftVar.mapFree g (T_d.substLftVar αs a) := by
  have h0 : LftVar.mapFree g none = none := by
    simp [LftVar.mapFree, hg, LftVar.ofOpt]
  rcases a with _ | (α | b)
  · exact h0.symm
  · exact (TypeDecl.lftArg_map (f := LftVar.mapFree g) h0).symm
  · rfl

/-- Instantiating a declared type with mapped arguments is related to the
    original instantiation. -/
theorem Value.LftMapRel.substDecl {g : Option Lifetime → Option Lifetime} (hg : g none = none)
    {T_d : TypeDecl} (τ : Value) :
    ∀ (αs : List (Option LftVar)) (τs : List Value), Value.LftMapRel g (τ.substDecl T_d αs τs)
      (τ.substDecl T_d (αs.map (LftVar.mapFree g)) (τs.map (Value.mapOptLifetimesNoLayout g))) := by
  have hopt := fun αs => TypeDecl.substLftVar_mapFree (T_d := T_d) (αs := αs) hg
  induction τ using Value.induct with
  | lit l => intros; simpa only [Value.substDecl] using Value.LftMapRel.lit (g := g) l
  | symbolic s l =>
      intros
      simpa only [Value.substDecl] using Value.LftMapRel.symbolic (g := g) s l
  | var a =>
      intro αs τs
      simp only [Value.substDecl, TypeDecl.tyArg_map]
      cases T_d.tyArg τs a with
      | none => exact .var a
      | some τ_j => exact Value.LftMapRel.noLayout g τ_j
  | tuple vs ih =>
      intro αs τs
      simp only [Value.substDecl]
      exact .tuple (by simp) (fun i hi => by
        have hi' : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi') αs τs)
  | mutBorrow a p c ihp ihc =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .mutBorrow (ihp αs τs) (ihc αs τs)
  | shrBorrow a τ ih =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .shrBorrow (ih αs τs)
  | mutLoan a τ ih =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .mutLoan (ih αs τs)
  | shrLoan a τ ih =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .shrLoan (ih αs τs)
  | resLoan a p c b f ihp ihc ihf =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .resLoan (ihp αs τs) (ihc αs τs) (ihf αs τs)
  | resBorrow a p b f ihp ihf =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .resBorrow (ihp αs τs) (ihf αs τs)
  | box τ ih =>
      intro αs τs
      simp only [Value.substDecl]
      exact .box (ih αs τs)
  | bot τ _ => intros; simp only [Value.substDecl]; exact .bot
  | adt U βs υs ih =>
      intro αs τs
      simp only [Value.substDecl]
      have hβ : βs.map (T_d.substLftVar (αs.map (LftVar.mapFree g))) =
          (βs.map (T_d.substLftVar αs)).map (LftVar.mapFree g) := by
        simp only [List.map_map, Function.comp_def]
        exact List.map_congr_left (fun b _ => hopt αs b)
      rw [hβ]
      exact .adt (by simp) (fun i hi => by
        have hi' : i < υs.length := by simpa using hi
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi') αs τs)
  | cons U n υs ws _ ihw =>
      intro αs τs
      simp only [Value.substDecl]
      exact .cons (by simp) (fun i hi => by
        have hi' : i < ws.length := by simpa using hi
        simpa only [List.getElem_map] using ihw _ (List.getElem_mem hi') αs τs)
  | fnPtr n C vs τ ihs ih =>
      intro αs τs
      have hα : (αs.map (LftVar.mapFree g)).map (·.map (LftVar.shift 0)) =
          (αs.map (·.map (LftVar.shift 0))).map (LftVar.mapFree g) := by
        simp only [List.map_map, Function.comp_def, LftVar.mapFree_map_shift]
      have hτ : (τs.map (Value.mapOptLifetimesNoLayout g)).map (Value.shiftLft 0) =
          (τs.map (Value.shiftLft 0)).map (Value.mapOptLifetimesNoLayout g) := by
        simp only [List.map_map, Function.comp_def, Value.mapOptLifetimesNoLayout_shiftLft]
      have hC : ∀ αs' : List (Option LftVar),
          T_d.substConstraints (αs'.map (LftVar.mapFree g)) C =
            LftVarConstraint.mapFree g (T_d.substConstraints αs' C) := by
        intro αs'
        simp only [TypeDecl.substConstraints, LftVarConstraint.mapFree, List.map_map,
          Function.comp_def, hopt]
      simp only [Value.substDecl, hα, hτ, hC]
      exact .fnPtr (by simp) (fun i hi => by
        have hi' : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi') _ _) (ih _ _)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs τs
      simp only [Value.substDecl]
      exact .ifThenElse (ih₀ αs τs) (ih₁ αs τs)





/-- Composition of layout-preserving lifetime maps. -/
theorem Value.mapOptLifetimesNoLayout_comp (g₁ g₂ : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimesNoLayout g₁).mapOptLifetimesNoLayout g₂ =
      τ.mapOptLifetimesNoLayout (g₂ ∘ g₁) := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic | bot => simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimesNoLayout, ihp, ihc, LftVar.mapFree_mapFree]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, ih, LftVar.mapFree_mapFree]
  | box τ ih => simp only [Value.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout, ihp, ihc, ihf, LftVar.mapFree_mapFree]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimesNoLayout, ihp, ihf, LftVar.mapFree_mapFree]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_map, Function.comp_def,
        LftVar.mapFree_mapFree]
      congr 1
      exact List.map_congr_left ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ihυ
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout, LftVarConstraint.mapFree, List.map_map,
        Function.comp_def, LftVar.mapFree_mapFree, ih]
      congr 1
      exact List.map_congr_left ihs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimesNoLayout, ih₀, ih₁]

/-- The free lifetimes of the endpoints of a member constraint are live. -/
theorem LftVarConstraint.freeLive_of_mem {Γ : LftCtx} {C : List LftVarConstraint}
    (h : ∀ α ∈ LftVarConstraint.lifetimes C, LftLive Γ α) {c : LftVarConstraint}
    (hc : c ∈ C) : (∀ α ∈ LftVar.freeLifetimes c.shorter, LftLive Γ α) ∧
      ∀ α ∈ LftVar.freeLifetimes c.longer, LftLive Γ α :=
  ⟨fun α hα => h α (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hα⟩),
    fun α hα => h α (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hα⟩)⟩

/-- A layout-preserving lifetime map fixing every valid lifetime fixes a type
    with valid lifetimes. -/
theorem Value.mapOptLifetimesNoLayout_eq_self {Γ : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → g a = a) :
    ∀ (τ : Value), τ.AllValidLifetimes Γ → τ.mapOptLifetimesNoLayout g = τ := by
  suffices h : ∀ (τ : Value) (Γ : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → g a = a) →
      τ.AllValidLifetimes Γ → τ.mapOptLifetimesNoLayout g = τ from fun τ => h τ Γ g hg
  have hfix : ∀ (Γ : LftCtx) (g : Option Lifetime → Option Lifetime),
      (∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → g a = a) →
      ∀ α, LftLiveOpt Γ α → LftVar.mapFree g α = α := by
    rintro Γ g hg (_ | (a | b)) hα
    · simp only [LftVar.mapFree, hg none trivial]
      rfl
    · simp only [LftVar.mapFree, hg (some a) hα]
      rfl
    · rfl
  have hlist : ∀ (g' : Option Lifetime → Option Lifetime) (τs : List Value),
      (∀ τ ∈ τs, τ.mapOptLifetimesNoLayout g' = τ) →
      τs.map (Value.mapOptLifetimesNoLayout g') = τs := fun _ τs h =>
    (List.map_congr_left h).trans (List.map_id _)
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.mapOptLifetimesNoLayout]
  case var => intros; simp only [Value.mapOptLifetimesNoLayout]
  case symbolic => intros; simp only [Value.mapOptLifetimesNoLayout]
  case bot => intros; simp only [Value.mapOptLifetimesNoLayout]
  case tuple =>
    intro τs ih Γ g hg h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    simp only [Value.mapOptLifetimesNoLayout]
    rw [hlist g τs fun τ hτ => ih τ hτ Γ g hg (h τ hτ)]
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ g hg h
    rw [Value.AllValidLifetimes] at h
    simp only [Value.mapOptLifetimesNoLayout, ihp Γ g hg h.2.1, ihc Γ g hg h.2.2,
      hfix Γ g hg α h.1]
  case shrBorrow =>
    intro α τ ih Γ g hg h
    rw [Value.AllValidLifetimes] at h
    simp only [Value.mapOptLifetimesNoLayout, ih Γ g hg h.2, hfix Γ g hg α h.1]
  case mutLoan =>
    intro α τ ih Γ g hg h
    rw [Value.AllValidLifetimes] at h
    simp only [Value.mapOptLifetimesNoLayout, ih Γ g hg h.2, hfix Γ g hg α h.1]
  case shrLoan =>
    intro α τ ih Γ g hg h
    rw [Value.AllValidLifetimes] at h
    simp only [Value.mapOptLifetimesNoLayout, ih Γ g hg h.2, hfix Γ g hg α h.1]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ g hg h
    rw [Value.AllValidLifetimes] at h
    simp only [Value.mapOptLifetimesNoLayout, ihp Γ g hg h.2.2.1, ihc Γ g hg h.2.2.2.1,
      ihf Γ g hg h.2.2.2.2, hfix Γ g hg α h.1, hfix Γ g hg β h.2.1]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ g hg h
    rw [Value.AllValidLifetimes] at h
    simp only [Value.mapOptLifetimesNoLayout, ihp Γ g hg h.2.2.1, ihf Γ g hg h.2.2.2,
      hfix Γ g hg α h.1, hfix Γ g hg β h.2.1]
  case box =>
    intro τ ih Γ g hg h
    rw [Value.AllValidLifetimes] at h
    simp only [Value.mapOptLifetimesNoLayout, ih Γ g hg h]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ g hg h
    rw [Value.AllValidLifetimes] at h
    simp only [Value.mapOptLifetimesNoLayout, ih₀ Γ g hg h.1, ih₁ Γ g hg h.2]
  case adt =>
    intro T αs τs ih Γ g hg h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    simp only [Value.mapOptLifetimesNoLayout]
    rw [hlist g τs fun τ hτ => ih τ hτ Γ g hg (h.2 τ hτ),
      (List.map_congr_left fun α hα => hfix Γ g hg α (h.1 α hα)).trans (List.map_id _)]
  case cons =>
    intro T n τs υs _ ihυ Γ g hg h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    simp only [Value.mapOptLifetimesNoLayout]
    rw [hlist g υs fun υ hυ => ihυ υ hυ Γ g hg (h υ hυ)]
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ g hg h
    obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n (LftVarConstraint.mapFree g C) (τs.map (Value.mapOptLifetimesNoLayout g))
        (τ.mapOptLifetimesNoLayout g)).allLifetimes) n
    obtain ⟨hC, hτs, hτ⟩ := h.fnPtr_forall (hfr.mono Finset.subset_union_left)
    obtain ⟨hlC, hlτs, hlτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
      (τs := τs) (τ := τ)
    obtain ⟨-, hmτs, hmτ⟩ := Value.allLifetimes_fnPtr_components (n := n)
      (C := LftVarConstraint.mapFree g C) (τs := τs.map (Value.mapOptLifetimesNoLayout g))
      (τ := τ.mapOptLifetimesNoLayout g)
    have hnot : ∀ x, x ∈ (Value.fnPtr n C τs τ).allLifetimes → ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_left _
        (Finset.mem_union_right _ hx))
    have hnot' : ∀ x, x ∈ (Value.fnPtr n (LftVarConstraint.mapFree g C)
        (τs.map (Value.mapOptLifetimesNoLayout g)) (τ.mapOptLifetimesNoLayout g)).allLifetimes →
        ∀ β ∈ βs, β ≠ x :=
      fun x hx β hβ hβx => hfr.not_mem hβ (hβx ▸ Finset.mem_union_right _ hx)
    have hg' : ∀ a : Option Lifetime, LftLiveOpt (Γ.addLives βs) (LftVar.ofOpt a) →
        Lifetime.fixOn βs g a = a := by
      intro a ha
      rcases a with _ | b
      · exact hg none trivial
      · by_cases hb : b ∈ βs
        · simp [Lifetime.fixOn, hb]
        · rw [Lifetime.fixOn_of_not_mem g hb]
          exact hg (some b) ((LftLive.addLives_iff.mp ha).resolve_right hb)
    have hcomp : ∀ v : Value, (∀ x ∈ v.allLifetimes, x ∈ (Value.fnPtr n C τs τ).allLifetimes) →
        (∀ x ∈ (v.mapOptLifetimesNoLayout g).allLifetimes,
          x ∈ (Value.fnPtr n (LftVarConstraint.mapFree g C)
            (τs.map (Value.mapOptLifetimesNoLayout g)) (τ.mapOptLifetimesNoLayout g)).allLifetimes) →
        (v.openBody (βs.map some)).mapOptLifetimesNoLayout (Lifetime.fixOn βs g) =
          v.openBody (βs.map some) →
        v.mapOptLifetimesNoLayout g = v := by
      intro v hv hv' heq
      rw [Value.openBody, Value.mapOptLifetimesNoLayout_openLft _ _ (Lifetime.fixOn_map βs g),
        Value.mapOptLifetimesNoLayout_fixOn g (τ := v) fun β hβ hx => hnot _ (hv _ hx) β hβ rfl]
        at heq
      have := congrArg (Value.closeLft 0 βs) heq
      rwa [Value.closeLft_openLft hfr.2.1 _ 0 fun β hβ hx => hnot' _ (hv' _ hx) β hβ rfl,
        Value.closeLft_openLft hfr.2.1 _ 0 fun β hβ hx => hnot _ (hv _ hx) β hβ rfl] at this
    have hCeq : LftVarConstraint.mapFree g C = C := by
      refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
      have hc' := hC _ (List.mem_map_of_mem hc)
      have hx : ∀ x : Option LftVar, (∀ β ∈ βs, β ∉ LftVar.freeLifetimes x) →
          LftLiveOpt (Γ.addLives βs) (x.bind (LftVar.openLft 0 (βs.map some))) →
          LftVar.mapFree g x = x := by
        rintro (_ | (a | b)) hβ hval
        · simp only [LftVar.mapFree, hg none trivial]
          rfl
        · have ha : a ∉ βs := fun haβ => hβ a haβ (by simp [LftVar.freeLifetimes, LftVar.toFree?])
          have hl : LftLive Γ a :=
            (LftLive.addLives_iff.mp (by simpa [LftVar.openLft, LftLiveOpt] using hval)).resolve_right ha
          simp only [LftVar.mapFree, hg (some a) hl]
          rfl
        · rfl
      have hs := hx c.shorter (fun β hβ hm => hnot _ (hlC _
        (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hm⟩)) β hβ rfl) hc'.1
      have hl := hx c.longer (fun β hβ hm => hnot _ (hlC _
        (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hm⟩)) β hβ rfl) hc'.2
      simp only [hs, hl, id]
    simp only [Value.mapOptLifetimesNoLayout]
    rw [hCeq, hcomp τ hlτ hmτ ((ihop 0 (βs.map some)).2 _ _ hg' hτ)]
    congr 1
    refine (List.map_congr_left fun τ' hτ' => ?_).trans (List.map_id _)
    exact hcomp τ' (hlτs τ' hτ') (hmτs _ (List.mem_map_of_mem hτ'))
      ((ihop 0 (βs.map some)).1 τ' hτ' _ _ hg' (hτs τ' hτ'))

/-- A layout-preserving map after a full lifetime map commutes, when the two
    lifetime maps commute. -/
theorem Value.mapOptLifetimesNoLayout_mapOpt {g₁ g₂ h : Option Lifetime → Option Lifetime}
    (hc : ∀ α, g₂ (h α) = h (g₁ α)) :
    ∀ τ : Value, (τ.mapOptLifetimes h).mapOptLifetimesNoLayout g₂ =
      (τ.mapOptLifetimesNoLayout g₁).mapOptLifetimes h := by
  have hf : ∀ α : Option LftVar,
      LftVar.mapFree g₂ (LftVar.mapFree h α) = LftVar.mapFree h (LftVar.mapFree g₁ α) := by
    intro α
    simp only [LftVar.mapFree_mapFree]
    exact congrArg (fun k => LftVar.mapFree k α) (funext hc)
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout]
  | bot τ _ => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ihp, ihc, hf]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih, hf]
  | box τ ih => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ihp, ihc, ihf, hf]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ihp, ihf, hf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      · exact List.map_congr_left (fun α _ => hf α)
      · exact List.map_congr_left ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ihυ
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, LftVarConstraint.mapFree,
        List.map_map, Function.comp_def, hf, ih]
      congr 1
      exact List.map_congr_left ihs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih₀, ih₁]

/-- Mapping a symbol-preserving function over a list preserves the folded
    symbols. -/
theorem Values.foldl_symbols_map {h : Value → Value} :
    ∀ (τs : List Value) (acc : Finset SymbolId), (∀ τ ∈ τs, (h τ).symbols = τ.symbols) →
      (τs.map h).foldl (fun acc τ => acc ∪ τ.symbols) acc =
        τs.foldl (fun acc τ => acc ∪ τ.symbols) acc := by
  intro τs
  induction τs with
  | nil => intro _ _; rfl
  | cons τ τs ih =>
      intro acc hτ
      simp only [List.map_cons, List.foldl_cons]
      rw [hτ τ (by simp)]
      exact ih _ (fun υ hυ => hτ υ (by simp [hυ]))

/-- A layout-preserving lifetime map does not change the symbols. -/
theorem Value.symbols_mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimesNoLayout g).symbols = τ.symbols := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic | bot => simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols]
      exact Values.foldl_symbols_map υs ∅ ihυ
  | mutBorrow α p c ihp ihc => simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ih]
      rw [Values.foldl_symbols_map τs ∅ ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ih₀, ih₁]

/-- A lifetime map does not change the symbols. -/
theorem Value.symbols_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimes g).symbols = τ.symbols := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes]
  | bot τ _ => simp only [Value.mapOptLifetimes, Value.symbols]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimes, Value.symbols]
      exact Values.foldl_symbols_map υs ∅ ihυ
  | mutBorrow α p c ihp ihc => simp only [Value.mapOptLifetimes, Value.symbols, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      simp only [Value.mapOptLifetimes, Value.symbols, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.symbols, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, Value.symbols, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.symbols, ih]
      rw [Values.foldl_symbols_map τs ∅ ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimes, Value.symbols, ih₀, ih₁]

/-- The folded symbols of a list are empty iff those of every element are. -/
theorem Values.foldl_symbols_eq_empty :
    ∀ (τs : List Value) (acc : Finset SymbolId),
      τs.foldl (fun acc τ => acc ∪ τ.symbols) acc = ∅ ↔
        acc = ∅ ∧ ∀ τ ∈ τs, τ.symbols = ∅ := by
  intro τs
  induction τs with
  | nil => intro acc; simp
  | cons τ τs ih =>
      intro acc
      simp only [List.foldl_cons, ih, Finset.union_eq_empty, List.mem_cons, forall_eq_or_imp]
      tauto

/-- Renaming the symbols of a symbol-free type changes nothing. -/
theorem Value.substSymbols_eq_self_of_symbols {η : SymbolId → SymbolId} :
    ∀ τ : Value, τ.symbols = ∅ → τ.substSymbols η = τ := by
  have hl : ∀ τs : List Value, (∀ τ ∈ τs, τ.symbols = ∅ → τ.substSymbols η = τ) →
      (∀ τ ∈ τs, τ.symbols = ∅) → τs.map (Value.substSymbols η) = τs := by
    intro τs ih h
    exact (List.map_congr_left (fun τ hτ => ih τ hτ (h τ hτ))).trans (List.map_id _)
  intro τ
  induction τ using Value.induct with
  | lit | var => intro _; simp only [Value.substSymbols]
  | bot τ _ => intro _; simp only [Value.substSymbols]
  | symbolic s l => intro h; simp [Value.symbols] at h
  | ifThenElse s τ₀ τ₁ _ _ => intro h; simp [Value.symbols] at h
  | tuple τs ih =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl τs ih h.2]
  | adt T αs τs ih =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl τs ih h.2]
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl υs ihυ h.2]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substSymbols, ihp h.1, ihc h.2]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro h
      simp only [Value.symbols] at h
      simp only [Value.substSymbols, ih h]
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substSymbols, ihp h.1, ihf h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substSymbols, ihp h.1.1, ihc h.1.2, ihf h.2]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl τs ihs h.1.2, ih h.2]

/-- Shifting does not change the symbols. -/
theorem Value.symbols_shiftLft (τ : Value) : ∀ c, (τ.shiftLft c).symbols = τ.symbols := by
  induction τ using Value.induct with
  | lit | var | symbolic => intro c; simp only [Value.shiftLft]
  | bot τ _ => intro c; simp only [Value.shiftLft, Value.symbols]
  | tuple τs ih =>
      intro c
      simp only [Value.shiftLft, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ (fun τ hτ => ih τ hτ c)
  | adt T αs τs ih =>
      intro c
      simp only [Value.shiftLft, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ (fun τ hτ => ih τ hτ c)
  | cons T n τs υs _ ihυ =>
      intro c
      simp only [Value.shiftLft, Value.symbols]
      exact Values.foldl_symbols_map υs ∅ (fun τ hτ => ihυ τ hτ c)
  | mutBorrow α p q ihp ihq => intro c; simp only [Value.shiftLft, Value.symbols, ihp, ihq]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro c
      simp only [Value.shiftLft, Value.symbols, ih]
  | resLoan α p q β f ihp ihq ihf =>
      intro c
      simp only [Value.shiftLft, Value.symbols, ihp, ihq, ihf]
  | resBorrow α p β f ihp ihf => intro c; simp only [Value.shiftLft, Value.symbols, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      intro c
      simp only [Value.shiftLft, Value.symbols, ih]
      rw [Values.foldl_symbols_map τs ∅ (fun τ hτ => ihs τ hτ (c + 1))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro c; simp only [Value.shiftLft, Value.symbols, ih₀, ih₁]

private theorem Value.symbols_substDecl_empty_aux {T_d : TypeDecl} (τ : Value) :
    ∀ (αs : List (Option LftVar)) (τs : List Value), (∀ τ ∈ τs, τ.symbols = ∅) →
      τ.symbols = ∅ → (τ.substDecl T_d αs τs).symbols = ∅ := by
  have hl : ∀ (αs : List (Option LftVar)) (τs : List Value) (vs : List Value),
      (∀ v ∈ vs, v.symbols = ∅ → (v.substDecl T_d αs τs).symbols = ∅) →
      (∀ v ∈ vs, v.symbols = ∅) →
      (vs.map (Value.substDecl T_d αs τs)).foldl (fun acc τ => acc ∪ τ.symbols) ∅ = ∅ := by
    intro αs τs vs ih h
    rw [Values.foldl_symbols_eq_empty]
    refine ⟨rfl, fun v hv => ?_⟩
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    exact ih v₀ hv₀ (h v₀ hv₀)
  induction τ using Value.induct with
  | lit | symbolic => intro αs τs _ h; simpa only [Value.substDecl] using h
  | var a =>
      intro αs τs hτs _
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simp [Value.symbols]
        | some τ_j =>
            simp only [Option.getD_some]
            exact hτs τ_j (List.mem_of_getElem? hj)
      · simp [Value.symbols]
  | bot τ _ => intros; simp only [Value.substDecl, Value.symbols]
  | ifThenElse s τ₀ τ₁ _ _ => intro αs τs _ h; simp [Value.symbols] at h
  | tuple vs ih =>
      intro αs τs hτs h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols]
      exact hl αs τs vs (fun v hv => ih v hv αs τs hτs) h.2
  | adt T βs vs ih =>
      intro αs τs hτs h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols]
      exact hl αs τs vs (fun v hv => ih v hv αs τs hτs) h.2
  | cons T n vs ws _ ihw =>
      intro αs τs hτs h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols]
      exact hl αs τs ws (fun v hv => ihw v hv αs τs hτs) h.2
  | mutBorrow α p c ihp ihc =>
      intro αs τs hτs h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ihp αs τs hτs h.1, ihc αs τs hτs h.2,
        Finset.union_empty]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro αs τs hτs h
      simp only [Value.symbols] at h
      simp only [Value.substDecl, Value.symbols, ih αs τs hτs h]
  | resBorrow α p β f ihp ihf =>
      intro αs τs hτs h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ihp αs τs hτs h.1, ihf αs τs hτs h.2,
        Finset.union_empty]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs hτs h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ihp αs τs hτs h.1.1, ihc αs τs hτs h.1.2,
        ihf αs τs hτs h.2, Finset.union_empty]
  | fnPtr n C vs τ ihs ih =>
      intro αs τs hτs h
      have hτs' : ∀ τ ∈ τs.map (Value.shiftLft 0), τ.symbols = ∅ := by
        intro τ' hτ'
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
        rw [Value.symbols_shiftLft]
        exact hτs σ hσ
      simp only [Value.symbols, Finset.union_eq_empty, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ih _ _ hτs' h.2, Finset.union_empty]
      exact hl _ _ vs (fun v hv => ihs v hv _ _ hτs') h.1.2

/-- Instantiating a symbol-free type with symbol-free arguments is symbol free. -/
theorem Value.symbols_substDecl_empty {T_d : TypeDecl} {αs : List (Option LftVar)}
    {τs : List Value} (hτs : ∀ τ ∈ τs, τ.symbols = ∅) (τ : Value) (h : τ.symbols = ∅) :
    (τ.substDecl T_d αs τs).symbols = ∅ :=
  Value.symbols_substDecl_empty_aux τ αs τs hτs h


end BorrowCheck.BC

end
