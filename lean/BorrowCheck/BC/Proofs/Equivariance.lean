/-
  BorrowCheck.BC.Proofs.Equivariance — the predicates opening function-pointer
  binders are invariant under renaming the lifetimes along a permutation, hence
  do not depend on the choice of the fresh opening lifetimes.

  `Value.AllValidLifetimes`, `Value.AllLiveLifetimes`, `Value.noLifetimeFor` and
  `Value.HasDeadBorrow` open the binder of a function pointer with *some* fresh
  lifetimes `β⃗`. Renaming along a permutation `ρ` maps a witness `β⃗` to the
  witness `ρ(β⃗)` (`*.substLifetimes`); a permutation exchanging two fresh choices
  fixes the context and the pointer, so the predicates hold at every fresh
  choice as soon as they hold at one (`*.fnPtr_forall`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.SubtypingRename
public import BorrowCheck.BC.Callable

@[expose] public section

namespace BorrowCheck.BC

/-! ### Exchanging two fresh choices -/

/-- Fresh lifetimes exist. -/
theorem Fresh.exists (X : Finset Lifetime) (n : Nat) : ∃ βs, Fresh n βs X := by
  obtain ⟨βs, hlen, hnd, hfr⟩ := Lifetime.exists_fresh_list X n
  refine ⟨βs, hlen, hnd, ?_⟩
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  exact hfr x

/-- Lifetimes fresh for a set are fresh for a subset. -/
theorem Fresh.mono {n : Nat} {βs : List Lifetime} {X Y : Finset Lifetime} (h : Fresh n βs X)
    (hsub : Y ⊆ X) : Fresh n βs Y := by
  refine ⟨h.1, h.2.1, ?_⟩
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  exact fun hx hY => h.not_mem hx (hsub hY)

/-- Two fresh choices of lifetimes are exchanged by a permutation fixing the
    avoided set. -/
theorem Fresh.exists_perm {n : Nat} {βs βs' : List Lifetime} {X : Finset Lifetime}
    (h : Fresh n βs X) (h' : Fresh n βs' X) :
    ∃ ρ : Equiv.Perm Lifetime, βs.map ρ = βs' ∧ ∀ x ∈ X, ρ x = x := by
  obtain ⟨γs, hlen, hnd, hγ⟩ :=
    Lifetime.exists_fresh_list (X ∪ βs.toFinset ∪ βs'.toFinset) n
  have hγX : ∀ γ ∈ γs, γ ∉ X := fun γ hγs hX => hγ γ hγs (by simp [hX])
  have hγβ : ∀ γ ∈ γs, γ ∉ βs := fun γ hγs hβ => hγ γ hγs (by simp [hβ])
  have hγβ' : ∀ γ ∈ γs, γ ∉ βs' := fun γ hγs hβ => hγ γ hγs (by simp [hβ])
  refine ⟨(Lifetime.swapList βs γs).trans (Lifetime.swapList γs βs'), ?_, ?_⟩
  · have hmap : βs.map ((Lifetime.swapList βs γs).trans (Lifetime.swapList γs βs')) =
        (βs.map (Lifetime.swapList βs γs)).map (Lifetime.swapList γs βs') := by
      simp only [Equiv.coe_trans, List.map_map]
    rw [hmap, Lifetime.swapList_map h.2.1 hnd (fun β hβ hγs => hγβ β hγs hβ)
        (by rw [h.1, hlen]),
      Lifetime.swapList_map hnd h'.2.1 hγβ' (by rw [h'.1, hlen])]
  · intro x hx
    have hxβ : x ∉ βs := fun hβ => h.not_mem hβ hx
    have hxβ' : x ∉ βs' := fun hβ => h'.not_mem hβ hx
    have hxγ : x ∉ γs := fun hγs => hγX x hγs hx
    simp only [Equiv.trans_apply]
    rw [Lifetime.swapList_fix hxβ hxγ, Lifetime.swapList_fix hxγ hxβ']

/-- Renaming a function pointer keeps a fresh choice of opening lifetimes fresh. -/
theorem Fresh.substLifetimes_fnPtr (ρ : Equiv.Perm Lifetime) {Γ : LftCtx} {n : Nat}
    {βs : List Lifetime} {τ : Value}
    (h : Fresh n βs (Γ.lifetimes ∪ τ.allLifetimes)) :
    Fresh n (βs.map ρ) ((Γ.substLifetimes ρ).lifetimes ∪ (τ.substLifetimes ρ).allLifetimes) := by
  have := h.substLifetimes ρ
  rwa [Finset.image_union, ← LftCtx.lifetimes_substLifetimes,
    ← Value.allLifetimes_substLifetimes] at this

/-- A permutation fixing the lifetimes of a context and of a value leaves them
    unchanged. -/
theorem substLifetimes_eq_self_of_fix {ρ : Equiv.Perm Lifetime} {Γ : LftCtx} {τ : Value}
    (h : ∀ x ∈ Γ.lifetimes ∪ τ.allLifetimes, ρ x = x) :
    Γ.substLifetimes ρ = Γ ∧ τ.substLifetimes ρ = τ :=
  ⟨LftCtx.substLifetimes_eq_self ρ fun x hx => h x (Finset.mem_union_left _ hx),
    Value.substLifetimes_eq_self fun x hx => h x (Finset.mem_union_right _ hx)⟩

section perm
variable (ρ : Equiv.Perm Lifetime)

/-! ### Renaming optional lifetimes -/

theorem LftLiveOpt.substLifetimes_iff {Γ : LftCtx} {α : Option LftVar} :
    LftLiveOpt (Γ.substLifetimes ρ) (α.map (LftVar.rename ρ)) ↔ LftLiveOpt Γ α := by
  rcases α with _ | ⟨a⟩ | b
  · simp [LftLiveOpt]
  · simp only [Option.map_some, LftVar.rename, LftLiveOpt]
    exact LftLive.substLifetimes_iff ρ
  · simp [LftLiveOpt, LftVar.rename]

theorem LftLiveNonempty.substLifetimes_iff {Γ : LftCtx} {α : Option LftVar} :
    LftLiveNonempty (Γ.substLifetimes ρ) (α.map (LftVar.rename ρ)) ↔ LftLiveNonempty Γ α := by
  rcases α with _ | ⟨a⟩ | b
  · simp [LftLiveNonempty]
  · simp only [Option.map_some, LftVar.rename, LftLiveNonempty]
    exact LftLive.substLifetimes_iff ρ

  · simp [LftLiveNonempty, LftVar.rename]

/-- Renaming the opened constraints of a function pointer. -/
theorem LftVarConstraint.substLifetimes_openBody' (βs : List Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes ρ (LftVarConstraint.openBody (βs.map some) C) =
      LftVarConstraint.openBody ((βs.map ρ).map some) (LftVarConstraint.substLifetimes ρ C) :=
  LftVarConstraint.substLifetimes_openBody ρ βs C

/-- Every pointwise property of the endpoints of constraints is transported by
    renaming. -/
theorem LftVarConstraint.forall_substLifetimes {P Q : Option LftVar → Prop}
    (hPQ : ∀ α, P α → Q (α.map (LftVar.rename ρ))) {C : List LftVarConstraint}
    (h : ∀ c ∈ C, P c.shorter ∧ P c.longer) :
    ∀ c ∈ LftVarConstraint.substLifetimes ρ C, Q c.shorter ∧ Q c.longer := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := LftVarConstraint.mem_substLifetimes.mp hc
  exact ⟨hPQ _ (h c₀ hc₀).1, hPQ _ (h c₀ hc₀).2⟩

/-! ### `Γ ⊢ valid(τ)` -/

theorem Values.allValidLifetimes_iff {Γ : LftCtx} :
    ∀ {τs : List Value}, Values.AllValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ
  | [] => by simp [Values.AllValidLifetimes]
  | τ :: τs => by
      rw [Values.AllValidLifetimes, Values.allValidLifetimes_iff]
      simp

theorem Values.allLiveLifetimes_iff {Γ : LftCtx} :
    ∀ {τs : List Value}, Values.AllLiveLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllLiveLifetimes Γ
  | [] => by simp [Values.AllLiveLifetimes]
  | τ :: τs => by
      rw [Values.AllLiveLifetimes, Values.allLiveLifetimes_iff]
      simp

/-- `Γ ⊢ valid(τ)` is invariant under renaming along a permutation. -/
theorem Value.AllValidLifetimes.substLifetimes :
    ∀ (τ : Value) {Γ : LftCtx}, τ.AllValidLifetimes Γ →
      (τ.substLifetimes ρ).AllValidLifetimes (Γ.substLifetimes ρ) := by
  have hα : ∀ {Γ : LftCtx} {α : Option LftVar}, LftLiveOpt Γ α →
      LftLiveOpt (Γ.substLifetimes ρ) (α.map (LftVar.rename ρ)) :=
    fun h => (LftLiveOpt.substLifetimes_iff ρ).mpr h
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp [Value.substLifetimes, Value.AllValidLifetimes]
  case var => intros; simp [Value.substLifetimes, Value.AllValidLifetimes]
  case symbolic => intros; simp [Value.substLifetimes, Value.AllValidLifetimes]
  case bot => intros; simp [Value.substLifetimes, Value.AllValidLifetimes]
  case tuple =>
    intro τs ih Γ h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes]
    exact ⟨hα h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes]
    exact ⟨hα h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes]
    exact ⟨hα h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes]
    exact ⟨hα h.1, ih h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes]
    exact ⟨hα h.1, hα h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes]
    exact ⟨hα h.1, hα h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case box =>
    intro τ ih Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes]
    exact ih h
  case adt =>
    intro T αs τs ih Γ h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    simp only [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, hα', rfl⟩
      exact hα (h.1 α hα')
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ h
    rw [Value.AllValidLifetimes, Values.allValidLifetimes_iff] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes, Values.allValidLifetimes_iff]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    rw [Value.AllValidLifetimes] at h
    rw [Value.substLifetimes, Value.AllValidLifetimes]
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    rw [Value.AllValidLifetimes] at h
    obtain ⟨βs, hfr, hC, hτs, hτ⟩ := h
    rw [Values.allValidLifetimes_iff] at hτs
    rw [Value.substLifetimes_fnPtr, Value.AllValidLifetimes]
    refine ⟨βs.map ρ, ?_, ?_, ?_, ?_⟩
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · rw [← LftVarConstraint.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact LftVarConstraint.forall_substLifetimes ρ (fun _ h => hα h) hC
    · rw [Values.allValidLifetimes_iff]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hy
      rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact (ihop 0 (βs.map some)).1 τ' hτ' (hτs _ (List.mem_map_of_mem hτ'))
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact (ihop 0 (βs.map some)).2 hτ

/-- `Γ ⊢ live(τ)` is invariant under renaming along a permutation. -/
theorem Value.AllLiveLifetimes.substLifetimes :
    ∀ (τ : Value) {Γ : LftCtx}, τ.AllLiveLifetimes Γ →
      (τ.substLifetimes ρ).AllLiveLifetimes (Γ.substLifetimes ρ) := by
  have hα : ∀ {Γ : LftCtx} {α : Option LftVar}, LftLiveNonempty Γ α →
      LftLiveNonempty (Γ.substLifetimes ρ) (α.map (LftVar.rename ρ)) :=
    fun h => (LftLiveNonempty.substLifetimes_iff ρ).mpr h
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp [Value.substLifetimes, Value.AllLiveLifetimes]
  case var => intros; simp [Value.substLifetimes, Value.AllLiveLifetimes]
  case symbolic => intros; simp [Value.substLifetimes, Value.AllLiveLifetimes]
  case bot => intros; simp [Value.substLifetimes, Value.AllLiveLifetimes]
  case tuple =>
    intro τs ih Γ h
    rw [Value.AllLiveLifetimes, Values.allLiveLifetimes_iff] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes, Values.allLiveLifetimes_iff]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes]
    exact ⟨hα h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes]
    exact ⟨hα h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes]
    exact ⟨hα h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes]
    exact ⟨hα h.1, ih h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes]
    exact ⟨hα h.1, hα h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes]
    exact ⟨hα h.1, hα h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case box =>
    intro τ ih Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes]
    exact ih h
  case adt =>
    intro T αs τs ih Γ h
    rw [Value.AllLiveLifetimes, Values.allLiveLifetimes_iff] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes, Values.allLiveLifetimes_iff]
    simp only [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, hα', rfl⟩
      exact hα (h.1 α hα')
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ h
    rw [Value.AllLiveLifetimes, Values.allLiveLifetimes_iff] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes, Values.allLiveLifetimes_iff]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    rw [Value.AllLiveLifetimes] at h
    rw [Value.substLifetimes, Value.AllLiveLifetimes]
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    rw [Value.AllLiveLifetimes] at h
    obtain ⟨βs, hfr, hC, hτs, hτ⟩ := h
    rw [Values.allLiveLifetimes_iff] at hτs
    rw [Value.substLifetimes_fnPtr, Value.AllLiveLifetimes]
    refine ⟨βs.map ρ, ?_, ?_, ?_, ?_⟩
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · rw [← LftVarConstraint.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact LftVarConstraint.forall_substLifetimes ρ (fun _ h => hα h) hC
    · rw [Values.allLiveLifetimes_iff]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hy
      rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact (ihop 0 (βs.map some)).1 τ' hτ' (hτs _ (List.mem_map_of_mem hτ'))
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact (ihop 0 (βs.map some)).2 hτ


/-! ### `no_lifetime_for(Γ, τ)` -/

/-- `no_lifetime_for(Γ, τ)` is invariant under renaming along a permutation. -/
theorem Value.noLifetimeFor.substLifetimes :
    ∀ (τ : Value) {Γ : LftCtx}, τ.noLifetimeFor Γ →
      (τ.substLifetimes ρ).noLifetimeFor (Γ.substLifetimes ρ) := by
  have hα : ∀ {Γ : LftCtx} {α : Option LftVar}, LftLiveOpt Γ α →
      LftLiveOpt (Γ.substLifetimes ρ) (α.map (LftVar.rename ρ)) :=
    fun h => (LftLiveOpt.substLifetimes_iff ρ).mpr h
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp [Value.substLifetimes, Value.noLifetimeFor]
  case var => intros; simp [Value.substLifetimes, Value.noLifetimeFor]
  case symbolic => intros; simp [Value.substLifetimes, Value.noLifetimeFor]
  case bot => intros; simp [Value.substLifetimes, Value.noLifetimeFor]
  case tuple =>
    intro τs ih Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    exact ⟨hα h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    exact ⟨hα h.1, ih h.2⟩
  case mutLoan =>
    intro α τ ih Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    exact ⟨hα h.1, ih h.2⟩
  case shrLoan =>
    intro α τ ih Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    exact ⟨hα h.1, ih h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    exact ⟨hα h.1, hα h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    exact ⟨hα h.1, hα h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  case box =>
    intro τ ih Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    exact ih h
  case adt =>
    intro T αs τs ih Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    simp only [List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨α, hα', rfl⟩
      exact hα (h.1 α hα')
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h.2 τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ (h υ hυ)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h
    rw [Value.noLifetimeFor] at h
    rw [Value.substLifetimes, Value.noLifetimeFor]
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    rw [Value.noLifetimeFor] at h
    obtain ⟨βs, hfr, hC, hτs, hτ⟩ := h
    rw [Value.substLifetimes_fnPtr, Value.noLifetimeFor]
    refine ⟨βs.map ρ, ?_, ?_, ?_, ?_⟩
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · rw [← LftVarConstraint.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact LftVarConstraint.forall_substLifetimes ρ (fun _ h => hα h) hC
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact (ihop 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact (ihop 0 (βs.map some)).2 hτ

/-! ### `callable` -/

/-- Callability is invariant under renaming along a permutation, for a liveness
    predicate invariant under renaming. -/
theorem Value.CallableAt.substLifetimes {D : DeclCtx} {Δ : TyVarCtx}
    {live : LftCtx → Option LftVar → Prop}
    (hl : ∀ Γ α, live Γ α → live (Γ.substLifetimes ρ) (α.map (LftVar.rename ρ))) :
    ∀ (τ : Value) {Γ : LftCtx}, τ.CallableAt D Δ live Γ →
      (τ.substLifetimes ρ).CallableAt D Δ live (Γ.substLifetimes ρ) := by
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ Γ _; rw [Value.substLifetimes, Value.CallableAt]; trivial
  case var =>
    intro _ Γ h; rw [Value.CallableAt] at h; rw [Value.substLifetimes, Value.CallableAt]; exact h
  case symbolic => intro _ _ Γ h; rw [Value.CallableAt] at h; exact h.elim
  case bot => intro _ _ Γ h; rw [Value.CallableAt] at h; exact h.elim
  case mutLoan => intro _ _ _ Γ h; rw [Value.CallableAt] at h; exact h.elim
  case shrLoan => intro _ _ _ Γ h; rw [Value.CallableAt] at h; exact h.elim
  case resLoan => intro _ _ _ _ _ _ _ _ Γ h; rw [Value.CallableAt] at h; exact h.elim
  case resBorrow => intro _ _ _ _ _ _ Γ h; rw [Value.CallableAt] at h; exact h.elim
  case ifThenElse => intro _ _ _ _ _ Γ h; rw [Value.CallableAt] at h; exact h.elim
  case tuple =>
    intro τs ih Γ h
    rw [Value.CallableAt] at h
    rw [Value.substLifetimes, Value.CallableAt]
    simp only [List.mem_map]
    rintro _ ⟨τ, hτ, rfl⟩
    exact ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h
    rw [Value.CallableAt] at h
    rw [Value.substLifetimes, Value.CallableAt]
    exact ⟨hl Γ α h.1, ihp h.2.1, ihc h.2.2⟩
  case shrBorrow =>
    intro α τ ih Γ h
    rw [Value.CallableAt] at h
    rw [Value.substLifetimes, Value.CallableAt]
    exact ⟨hl Γ α h.1, ih h.2⟩
  case box =>
    intro τ ih Γ h
    rw [Value.CallableAt] at h
    rw [Value.substLifetimes, Value.CallableAt]
    exact ih h
  case adt =>
    intro T αs τs ih Γ h
    rw [Value.CallableAt] at h
    obtain ⟨T_d, hd, hc, hαs, hτs⟩ := h
    rw [Value.substLifetimes, Value.CallableAt]
    refine ⟨T_d, hd, hc, ?_, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨α, hα', rfl⟩
      exact hl Γ α (hαs α hα')
    · simp only [List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (hτs τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ h
    rw [Value.CallableAt] at h
    rw [Value.substLifetimes, Value.CallableAt]
    simp only [List.mem_map]
    rintro _ ⟨υ, hυ, rfl⟩
    exact ihυ υ hυ (h υ hυ)
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h
    rw [Value.CallableAt] at h
    obtain ⟨βs, hfr, hτs, hτ⟩ := h
    rw [Value.substLifetimes_fnPtr, Value.CallableAt]
    refine ⟨βs.map ρ, ?_, ?_, ?_⟩
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · intro x hx
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hx
      rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact (ihop 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ')
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact (ihop 0 (βs.map some)).2 hτ

end perm


/-! ### Lifetime maps only depend on the lifetimes occurring in a value -/

theorem LftVar.mapFree_congr {f g : Option Lifetime → Option Lifetime} (h0 : f none = g none)
    (α : Option LftVar) (h : ∀ x ∈ LftVar.freeLifetimes α, f (some x) = g (some x)) :
    LftVar.mapFree f α = LftVar.mapFree g α := by
  rcases α with _ | ⟨a⟩ | ⟨b⟩
  · simp only [LftVar.mapFree, h0]
  · simp only [LftVar.freeLifetimes, LftVar.toFree?, Option.toList_some, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.mem_singleton, forall_eq] at h
    simp only [LftVar.mapFree, h]
  · rfl

theorem LftVarConstraint.mapFree_congr {f g : Option Lifetime → Option Lifetime}
    (h0 : f none = g none) (C : List LftVarConstraint)
    (h : ∀ x ∈ LftVarConstraint.lifetimes C, f (some x) = g (some x)) :
    LftVarConstraint.mapFree f C = LftVarConstraint.mapFree g C := by
  refine List.map_congr_left (fun c hc => ?_)
  rw [LftVar.mapFree_congr h0 c.shorter (fun x hx =>
      h x (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hx⟩)),
    LftVar.mapFree_congr h0 c.longer (fun x hx =>
      h x (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hx⟩))]

/-- `Value.mapOptLifetimes` on a list only depends on the free lifetimes. -/
theorem Values.mapOptLifetimes_congr {f g : Option Lifetime → Option Lifetime} {τs : List Value}
    (ih : ∀ τ ∈ τs, (∀ x ∈ τ.allLifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimes f = τ.mapOptLifetimes g)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅, f (some x) = g (some x)) :
    τs.map (Value.mapOptLifetimes f) = τs.map (Value.mapOptLifetimes g) :=
  List.map_congr_left (fun τ hτ =>
    ih τ hτ (fun x hx => h x (Values.mem_foldl_allLifetimes hτ hx)))

/-- `Value.mapOptLifetimes` only depends on the free lifetimes of the value. -/
theorem Value.mapOptLifetimes_congr {f g : Option Lifetime → Option Lifetime}
    (h0 : f none = g none) :
    ∀ τ : Value, (∀ x ∈ τ.allLifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimes f = τ.mapOptLifetimes g := by
  intro τ
  induction τ using Value.induct with
  | lit => intro; simp only [Value.mapOptLifetimes]
  | var => intro; simp only [Value.mapOptLifetimes]
  | symbolic => intro; simp only [Value.mapOptLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimes, Values.mapOptLifetimes_congr ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan α p c β fr ihp ihc ihf =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow α p β fr ihp ihf =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box τ ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimes, ih h]
  | bot τ ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimes, ih h]
  | adt T αs τs ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      have hα : αs.map (LftVar.mapFree f) = αs.map (LftVar.mapFree g) := by
        refine List.map_congr_left (fun α hα => LftVar.mapFree_congr h0 α (fun x hx => ?_))
        refine h x (Or.inl ?_)
        simp only [LftVar.freeLifetimes, List.mem_toFinset] at hx
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, hx⟩
      simp only [Value.mapOptLifetimes, hα,
        Values.mapOptLifetimes_congr ih (fun x hx => h x (Or.inr hx))]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes,
        Values.mapOptLifetimes_congr ihτ (fun x hx => h x (Or.inl hx)),
        Values.mapOptLifetimes_congr ihυ (fun x hx => h x (Or.inr hx))]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes,
        LftVarConstraint.mapFree_congr h0 C (fun x hx => h x (Or.inl (Or.inl hx))),
        Values.mapOptLifetimes_congr ihs (fun x hx => h x (Or.inl (Or.inr hx))),
        ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]

/-- `Value.mapOptLifetimesNoLayout` on a list only depends on the free lifetimes. -/
theorem Values.mapOptLifetimesNoLayout_congr {f g : Option Lifetime → Option Lifetime} {τs : List Value}
    (ih : ∀ τ ∈ τs, (∀ x ∈ τ.allLifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimesNoLayout f = τ.mapOptLifetimesNoLayout g)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅, f (some x) = g (some x)) :
    τs.map (Value.mapOptLifetimesNoLayout f) = τs.map (Value.mapOptLifetimesNoLayout g) :=
  List.map_congr_left (fun τ hτ =>
    ih τ hτ (fun x hx => h x (Values.mem_foldl_allLifetimes hτ hx)))

/-- `Value.mapOptLifetimesNoLayout` only depends on the free lifetimes of the value. -/
theorem Value.mapOptLifetimesNoLayout_congr {f g : Option Lifetime → Option Lifetime}
    (h0 : f none = g none) :
    ∀ τ : Value, (∀ x ∈ τ.allLifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimesNoLayout f = τ.mapOptLifetimesNoLayout g := by
  intro τ
  induction τ using Value.induct with
  | lit => intro; simp only [Value.mapOptLifetimesNoLayout]
  | var => intro; simp only [Value.mapOptLifetimesNoLayout]
  | symbolic => intro; simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, Values.mapOptLifetimesNoLayout_congr ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan α τ ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan α p c β fr ihp ihc ihf =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow α p β fr ihp ihf =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box τ ih =>
      intro h
      simp only [Value.allLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ih h]
  | bot τ ih =>
      intro _
      simp only [Value.mapOptLifetimesNoLayout]
  | adt T αs τs ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      have hα : αs.map (LftVar.mapFree f) = αs.map (LftVar.mapFree g) := by
        refine List.map_congr_left (fun α hα => LftVar.mapFree_congr h0 α (fun x hx => ?_))
        refine h x (Or.inl ?_)
        simp only [LftVar.freeLifetimes, List.mem_toFinset] at hx
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, hx⟩
      simp only [Value.mapOptLifetimesNoLayout, hα,
        Values.mapOptLifetimesNoLayout_congr ih (fun x hx => h x (Or.inr hx))]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout,
        Values.mapOptLifetimesNoLayout_congr ihυ (fun x hx => h x (Or.inr hx))]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout,
        LftVarConstraint.mapFree_congr h0 C (fun x hx => h x (Or.inl (Or.inl hx))),
        Values.mapOptLifetimesNoLayout_congr ihs (fun x hx => h x (Or.inl (Or.inr hx))),
        ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.allLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]

/-- Opening commutes with a layout-preserving lifetime map fixing the opening
    lifetimes. -/
theorem Value.mapOptLifetimesNoLayout_openLft (g : Option Lifetime → Option Lifetime)
    (a : List (Option Lifetime)) (ha : a.map g = a) (τ : Value) :
    ∀ k, (τ.openLft k a).mapOptLifetimesNoLayout g = (τ.mapOptLifetimesNoLayout g).openLft k a := by
  have hl : ∀ k (x : Option LftVar), LftVar.mapFree g (x.bind (LftVar.openLft k a)) =
      (LftVar.mapFree g x).bind (LftVar.openLft k a) := fun k x => by
    rw [LftVar.mapFree_openLft, ha]
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ k,
      (τ.openLft k a).mapOptLifetimesNoLayout g = (τ.mapOptLifetimesNoLayout g).openLft k a) →
      ∀ k, (τs.map (Value.openLft k a)).map (Value.mapOptLifetimesNoLayout g) =
        (τs.map (Value.mapOptLifetimesNoLayout g)).map (Value.openLft k a) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  induction τ using Value.induct with
  | lit | var | symbolic => intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout]
  | tuple τs ih => intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout, hl, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout, hl, ih k]
  | mutLoan α τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout, hl, ih k]
  | shrLoan α τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout, hl, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout, hl, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout, hl, ihp k, ihf k]
  | box τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout, ih k]
  | adt T αs τs ih =>
      intro k
      simp only [Value.openLft, Value.mapOptLifetimesNoLayout, hlist τs ih k, List.map_map,
        Function.comp_def, hl]
  | cons T n τs υs ihτ ihυ =>
      intro k
      simp only [Value.openLft, Value.mapOptLifetimesNoLayout, hlist υs ihυ k]
  | bot τ ih => intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Value.openLft, Value.mapOptLifetimesNoLayout, hlist τs ihs (k + 1), ih (k + 1),
        LftVarConstraint.mapFree, LftVarConstraint.openLft, List.map_map, Function.comp_def, hl]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Value.openLft, Value.mapOptLifetimesNoLayout, ih₀ k, ih₁ k]



/-! ### Extending the live lifetimes -/

theorem LftCtx.addLives_live (Γ : LftCtx) (βs : List Lifetime) :
    (Γ.addLives βs).live = Γ.live ∪ βs.toFinset := by
  simp [LftCtx.addLives, LftCtx.extend, LftCtx.killSet]

theorem LftLive.addLives_iff {Γ : LftCtx} {βs : List Lifetime} {x : Lifetime} :
    LftLive (Γ.addLives βs) x ↔ LftLive Γ x ∨ x ∈ βs := by
  simp [LftLive, LftCtx.addLives_live]

theorem LftLiveOpt.addLives {Γ : LftCtx} {βs : List Lifetime} {α : Option LftVar}
    (h : LftLiveOpt Γ α) : LftLiveOpt (Γ.addLives βs) α := by
  rcases α with _ | ⟨a⟩ | b
  · trivial
  · exact LftLive.addLives_iff.mpr (Or.inl h)
  · exact h

/-! ### Fixing the opening lifetimes in a lifetime map -/

/-- `g`, except that the lifetimes `βs` are fixed. Proof-only. -/
def Lifetime.fixOn (βs : List Lifetime) (g : Option Lifetime → Option Lifetime) :
    Option Lifetime → Option Lifetime
  | some b => if b ∈ βs then some b else g (some b)
  | none => g none

@[simp] theorem Lifetime.fixOn_none (βs : List Lifetime) (g : Option Lifetime → Option Lifetime) :
    Lifetime.fixOn βs g none = g none := rfl

theorem Lifetime.fixOn_of_not_mem {βs : List Lifetime} (g : Option Lifetime → Option Lifetime)
    {b : Lifetime} (hb : b ∉ βs) : Lifetime.fixOn βs g (some b) = g (some b) := by
  simp [Lifetime.fixOn, hb]

theorem Lifetime.fixOn_map (βs : List Lifetime) (g : Option Lifetime → Option Lifetime) :
    (βs.map some).map (Lifetime.fixOn βs g) = βs.map some := by
  simp only [List.map_map]
  conv_rhs => rw [← List.map_id (βs.map some), List.map_map]
  exact List.map_congr_left fun b hb => by simp [Lifetime.fixOn, hb]

/-- `Lifetime.fixOn` does not change the map on a value avoiding `βs`. -/
theorem Value.mapOptLifetimes_fixOn {βs : List Lifetime} (g : Option Lifetime → Option Lifetime)
    {τ : Value} (h : ∀ β ∈ βs, β ∉ τ.allLifetimes) :
    τ.mapOptLifetimes (Lifetime.fixOn βs g) = τ.mapOptLifetimes g :=
  Value.mapOptLifetimes_congr (Lifetime.fixOn_none βs g) τ fun x hx =>
    Lifetime.fixOn_of_not_mem g fun hxβ => h x hxβ hx

theorem Value.mapOptLifetimesNoLayout_fixOn {βs : List Lifetime}
    (g : Option Lifetime → Option Lifetime) {τ : Value} (h : ∀ β ∈ βs, β ∉ τ.allLifetimes) :
    τ.mapOptLifetimesNoLayout (Lifetime.fixOn βs g) = τ.mapOptLifetimesNoLayout g :=
  Value.mapOptLifetimesNoLayout_congr (Lifetime.fixOn_none βs g) τ fun x hx =>
    Lifetime.fixOn_of_not_mem g fun hxβ => h x hxβ hx

theorem LftVarConstraint.mapFree_fixOn {βs : List Lifetime} (g : Option Lifetime → Option Lifetime)
    {C : List LftVarConstraint} (h : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C) :
    LftVarConstraint.mapFree (Lifetime.fixOn βs g) C = LftVarConstraint.mapFree g C :=
  LftVarConstraint.mapFree_congr (Lifetime.fixOn_none βs g) C fun x hx =>
    Lifetime.fixOn_of_not_mem g fun hxβ => h x hxβ hx

/-- Opening the mapped constraints at lifetimes fixed by the map. -/
theorem LftVarConstraint.mapFree_openBody {βs : List Lifetime}
    (g : Option Lifetime → Option Lifetime) (hg : (βs.map some).map g = βs.map some)
    (C : List LftVarConstraint) :
    LftVarConstraint.mapFree g (LftVarConstraint.openBody (βs.map some) C) =
      LftVarConstraint.openBody (βs.map some) (LftVarConstraint.mapFree g C) := by
  simp only [LftVarConstraint.mapFree, LftVarConstraint.openBody, LftVarConstraint.openLft,
    List.map_map, Function.comp_def, LftVar.mapFree_openLft, hg]

/-- The lifetime-map hypothesis of `Value.AllValidLifetimes.mapOpt`, under a
    binder opened at `βs` and fixed by the map. -/
theorem LftLiveOpt.fixOn_addLives {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a)))
    (βs : List Lifetime) :
    ∀ a : Option Lifetime, LftLiveOpt (Γ.addLives βs) (LftVar.ofOpt a) →
      LftLiveOpt (Γ'.addLives βs) (LftVar.ofOpt (Lifetime.fixOn βs g a)) := by
  intro a ha
  rcases a with _ | b
  · exact (hg none trivial).addLives
  · by_cases hb : b ∈ βs
    · simp only [Lifetime.fixOn, hb, if_true, LftVar.ofOpt, LftLiveOpt]
      exact LftLive.addLives_iff.mpr (Or.inr hb)
    · rw [Lifetime.fixOn_of_not_mem g hb]
      have ha' : LftLive Γ b := (LftLive.addLives_iff.mp ha).resolve_right hb
      exact (hg (some b) ha').addLives

/-- A lifetime map sending valid lifetimes to valid lifetimes sends a valid
    optional lifetime to a valid one. -/
theorem LftLiveOpt.mapFree {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a)))
    {α : Option LftVar} (h : LftLiveOpt Γ α) : LftLiveOpt Γ' (LftVar.mapFree g α) := by
  rcases α with _ | ⟨a⟩ | b
  · exact hg none trivial
  · exact hg (some a) h
  · exact h.elim

/-! ### Every fresh choice of opening lifetimes -/

/-- Two fresh choices of opening lifetimes for a function pointer are exchanged
    by a permutation fixing the context and the pointer. -/
theorem fnPtr_fresh_swap {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ : Value} {βs βs' : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes))
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes)) :
    ∃ ρ : Equiv.Perm Lifetime, βs.map ρ = βs' ∧ Γ.substLifetimes ρ = Γ ∧
      LftVarConstraint.substLifetimes ρ C = C ∧
      (∀ τ' ∈ τs, τ'.substLifetimes ρ = τ') ∧ τ.substLifetimes ρ = τ := by
  obtain ⟨ρ, hβ, hfix⟩ := hfr.exists_perm hfr'
  obtain ⟨hC, hτs, hτ⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  refine ⟨ρ, hβ, LftCtx.substLifetimes_eq_self ρ fun x hx => hfix x (Finset.mem_union_left _ hx),
    LftVarConstraint.substLifetimes_eq_self fun x hx =>
      hfix x (Finset.mem_union_right _ (hC x hx)),
    fun τ' hτ' => Value.substLifetimes_eq_self fun x hx =>
      hfix x (Finset.mem_union_right _ (hτs τ' hτ' x hx)),
    Value.substLifetimes_eq_self fun x hx => hfix x (Finset.mem_union_right _ (hτ x hx))⟩

/-- Transporting an opened component of a function pointer along the permutation
    exchanging two fresh choices. -/
theorem fnPtr_fresh_swap_open {ρ : Equiv.Perm Lifetime} {Γ : LftCtx} {βs βs' : List Lifetime}
    {τ : Value} (hβ : βs.map ρ = βs') (hΓ : Γ.substLifetimes ρ = Γ) (hτ : τ.substLifetimes ρ = τ) :
    (Γ.addLives βs).substLifetimes ρ = Γ.addLives βs' ∧
      (τ.openBody (βs.map some)).substLifetimes ρ = τ.openBody (βs'.map some) := by
  rw [LftCtx.addLives_substLifetimes, Value.substLifetimes_openBody, hΓ, hτ, hβ]
  exact ⟨rfl, rfl⟩

/-- Transporting the opened constraints of a function pointer along the
    permutation exchanging two fresh choices. -/
theorem fnPtr_fresh_swap_constraints {ρ : Equiv.Perm Lifetime} {βs βs' : List Lifetime}
    {C : List LftVarConstraint} (hβ : βs.map ρ = βs') (hC : LftVarConstraint.substLifetimes ρ C = C) :
    LftVarConstraint.substLifetimes ρ (LftVarConstraint.openBody (βs.map some) C) =
      LftVarConstraint.openBody (βs'.map some) C := by
  rw [LftVarConstraint.substLifetimes_openBody, hC, hβ]

/-- `Γ ⊢ valid(fn …)` holds at every fresh choice of opening lifetimes. -/
theorem Value.AllValidLifetimes.fnPtr_forall {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).AllValidLifetimes Γ) {βs' : List Lifetime}
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes)) :
    LftVarConstraint.AllValid (Γ.addLives βs') (LftVarConstraint.openBody (βs'.map some) C) ∧
      (∀ τ' ∈ τs, (τ'.openBody (βs'.map some)).AllValidLifetimes (Γ.addLives βs')) ∧
      (τ.openBody (βs'.map some)).AllValidLifetimes (Γ.addLives βs') := by
  rw [Value.AllValidLifetimes] at h
  obtain ⟨βs, hfr, hC, hτs, hτ⟩ := h
  rw [Values.allValidLifetimes_iff] at hτs
  obtain ⟨ρ, hβ, hΓ, hCρ, hτsρ, hτρ⟩ := fnPtr_fresh_swap hfr hfr'
  refine ⟨?_, fun τ' hτ' => ?_, ?_⟩
  · have := LftVarConstraint.forall_substLifetimes ρ
      (fun _ h => (LftLiveOpt.substLifetimes_iff ρ).mpr h) hC
    rwa [fnPtr_fresh_swap_constraints hβ hCρ,
      (fnPtr_fresh_swap_open (τ := τ) hβ hΓ hτρ).1] at this
  · have := Value.AllValidLifetimes.substLifetimes ρ _ (hτs _ (List.mem_map_of_mem hτ'))
    rwa [(fnPtr_fresh_swap_open hβ hΓ (hτsρ τ' hτ')).1,
      (fnPtr_fresh_swap_open hβ hΓ (hτsρ τ' hτ')).2] at this
  · have := Value.AllValidLifetimes.substLifetimes ρ _ hτ
    rwa [(fnPtr_fresh_swap_open hβ hΓ hτρ).1, (fnPtr_fresh_swap_open hβ hΓ hτρ).2] at this

/-- `Γ ⊢ live(fn …)` holds at every fresh choice of opening lifetimes. -/
theorem Value.AllLiveLifetimes.fnPtr_forall {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).AllLiveLifetimes Γ) {βs' : List Lifetime}
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes)) :
    LftVarConstraint.AllLive (Γ.addLives βs') (LftVarConstraint.openBody (βs'.map some) C) ∧
      (∀ τ' ∈ τs, (τ'.openBody (βs'.map some)).AllLiveLifetimes (Γ.addLives βs')) ∧
      (τ.openBody (βs'.map some)).AllLiveLifetimes (Γ.addLives βs') := by
  rw [Value.AllLiveLifetimes] at h
  obtain ⟨βs, hfr, hC, hτs, hτ⟩ := h
  rw [Values.allLiveLifetimes_iff] at hτs
  obtain ⟨ρ, hβ, hΓ, hCρ, hτsρ, hτρ⟩ := fnPtr_fresh_swap hfr hfr'
  refine ⟨?_, fun τ' hτ' => ?_, ?_⟩
  · have := LftVarConstraint.forall_substLifetimes ρ
      (fun _ h => (LftLiveNonempty.substLifetimes_iff ρ).mpr h) hC
    rwa [fnPtr_fresh_swap_constraints hβ hCρ,
      (fnPtr_fresh_swap_open (τ := τ) hβ hΓ hτρ).1] at this
  · have := Value.AllLiveLifetimes.substLifetimes ρ _ (hτs _ (List.mem_map_of_mem hτ'))
    rwa [(fnPtr_fresh_swap_open hβ hΓ (hτsρ τ' hτ')).1,
      (fnPtr_fresh_swap_open hβ hΓ (hτsρ τ' hτ')).2] at this
  · have := Value.AllLiveLifetimes.substLifetimes ρ _ hτ
    rwa [(fnPtr_fresh_swap_open hβ hΓ hτρ).1, (fnPtr_fresh_swap_open hβ hΓ hτρ).2] at this

/-- `no_lifetime_for(Γ, fn …)` holds at every fresh choice of opening lifetimes. -/
theorem Value.noLifetimeFor.fnPtr_forall {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).noLifetimeFor Γ) {βs' : List Lifetime}
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes)) :
    LftVarConstraint.AllValid (Γ.addLives βs') (LftVarConstraint.openBody (βs'.map some) C) ∧
      (∀ τ' ∈ τs, (τ'.openBody (βs'.map some)).noLifetimeFor (Γ.addLives βs')) ∧
      (τ.openBody (βs'.map some)).noLifetimeFor (Γ.addLives βs') := by
  rw [Value.noLifetimeFor] at h
  obtain ⟨βs, hfr, hC, hτs, hτ⟩ := h
  obtain ⟨ρ, hβ, hΓ, hCρ, hτsρ, hτρ⟩ := fnPtr_fresh_swap hfr hfr'
  refine ⟨?_, fun τ' hτ' => ?_, ?_⟩
  · have := LftVarConstraint.forall_substLifetimes ρ
      (fun _ h => (LftLiveOpt.substLifetimes_iff ρ).mpr h) hC
    rwa [fnPtr_fresh_swap_constraints hβ hCρ,
      (fnPtr_fresh_swap_open (τ := τ) hβ hΓ hτρ).1] at this
  · have := Value.noLifetimeFor.substLifetimes ρ _ (hτs τ' hτ')
    rwa [(fnPtr_fresh_swap_open hβ hΓ (hτsρ τ' hτ')).1,
      (fnPtr_fresh_swap_open hβ hΓ (hτsρ τ' hτ')).2] at this
  · have := Value.noLifetimeFor.substLifetimes ρ _ hτ
    rwa [(fnPtr_fresh_swap_open hβ hΓ hτρ).1, (fnPtr_fresh_swap_open hβ hΓ hτρ).2] at this

/-- Callability of a function pointer holds at every fresh choice of opening
    lifetimes, for a liveness predicate invariant under renaming. -/
theorem Value.CallableAt.fnPtr_forall {D : DeclCtx} {Δ : TyVarCtx}
    {live : LftCtx → Option LftVar → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α →
      live (Γ.substLifetimes ρ) (α.map (LftVar.rename ρ)))
    {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).CallableAt D Δ live Γ) {βs' : List Lifetime}
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes)) :
    (∀ τ' ∈ τs, (τ'.openBody (βs'.map some)).CallableAt D Δ live (Γ.addLives βs')) ∧
      (τ.openBody (βs'.map some)).CallableAt D Δ live (Γ.addLives βs') := by
  rw [Value.CallableAt] at h
  obtain ⟨βs, hfr, hτs, hτ⟩ := h
  obtain ⟨ρ, hβ, hΓ, -, hτsρ, hτρ⟩ := fnPtr_fresh_swap hfr hfr'
  refine ⟨fun τ' hτ' => ?_, ?_⟩
  · have := Value.CallableAt.substLifetimes ρ (hl ρ) _ (hτs τ' hτ')
    rwa [(fnPtr_fresh_swap_open hβ hΓ (hτsρ τ' hτ')).1,
      (fnPtr_fresh_swap_open hβ hΓ (hτsρ τ' hτ')).2] at this
  · have := Value.CallableAt.substLifetimes ρ (hl ρ) _ hτ
    rwa [(fnPtr_fresh_swap_open hβ hΓ hτρ).1, (fnPtr_fresh_swap_open hβ hΓ hτρ).2] at this


end BorrowCheck.BC

end
