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
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.EraseLayout
public import BorrowCheck.BC.Proofs.Basic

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

/-- A permutation fixing the lifetimes of a context and of a value leaves them
    unchanged. -/
theorem substLifetimes_eq_self_of_fix {ρ : Equiv.Perm Lifetime} {Γ : LftCtx} {τ : Value}
    (h : ∀ x ∈ Γ.lifetimes ∪ τ.fullLifetimes, ρ x = x) :
    Γ.substLifetimes ρ = Γ ∧ τ.substLifetimes ρ = τ :=
  ⟨LftCtx.substLifetimes_eq_self ρ fun x hx => h x (Finset.mem_union_left _ hx),
    Value.substLifetimes_eq_self fun x hx => h x (Finset.mem_union_right _ hx)⟩

section perm
variable (ρ : Equiv.Perm Lifetime)

/-! ### Renaming optional lifetimes -/
theorem LftLiveOpt.substLifetimes_iff {Γ : LftCtx} {α : Option Lifetime} :
    LftLiveOpt (Γ.substLifetimes ρ) (α.map ρ) ↔ LftLiveOpt Γ α := by
  rcases α with _ | a
  · simp [LftLiveOpt]
  · simp only [Option.map_some, LftLiveOpt]
    exact LftLive.substLifetimes_iff ρ

theorem LftLiveNonempty.substLifetimes_iff {Γ : LftCtx} {α : Option Lifetime} :
    LftLiveNonempty (Γ.substLifetimes ρ) (α.map ρ) ↔ LftLiveNonempty Γ α := by
  rcases α with _ | a
  · simp [LftLiveNonempty]
  · simp only [Option.map_some, LftLiveNonempty]
    exact LftLive.substLifetimes_iff ρ

/-- Renaming the opened constraints of a function pointer. -/
theorem LftVarConstraint.substLifetimes_openBody' (βs : List Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes ρ (LftVarConstraint.openBody (βs.map some) C) =
      LftVarConstraint.openBody ((βs.map ρ).map some) (LftVarConstraint.substLifetimes ρ C) :=
  LftVarConstraint.substLifetimes_openBody ρ βs C

/-- Every pointwise property of the endpoints of constraints between optional
    free lifetimes is transported by renaming. -/
theorem LftVarConstraint.forall_substLifetimes {P Q : Option Lifetime → Prop}
    (hPQ : ∀ α, P α → Q (α.map ρ)) {C : List LftVarConstraint}
    (h : ∀ c ∈ C, ∃ α β : Option Lifetime, c = ⟨α, β⟩ ∧ P α ∧ P β) :
    ∀ c ∈ LftVarConstraint.substLifetimes ρ C,
      ∃ α β : Option Lifetime, c = ⟨α, β⟩ ∧ Q α ∧ Q β := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := LftVarConstraint.mem_substLifetimes.mp hc
  obtain ⟨α, β, hc, hα, hβ⟩ := h c₀ hc₀
  subst hc
  exact ⟨α.map ρ, β.map ρ, by simp only [LftVar.map_rename_bind], hPQ _ hα, hPQ _ hβ⟩

/-! ### `Γ ⊢ valid(τ)` -/
theorem Values.allValidLifetimes_iff {Γ : LftCtx} {τs : List Value} :
    Values.AllValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ :=
  Iff.rfl

theorem Values.allLiveLifetimes_iff {Γ : LftCtx} {τs : List Value} :
    Values.AllLiveLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.AllLiveLifetimes Γ :=
  Iff.rfl

/-- `Γ ⊢ valid(τ)` is invariant under renaming along a permutation. -/
theorem Value.AllValidLifetimes.substLifetimes :
    ∀ (τ : Value) {Γ : LftCtx}, τ.AllValidLifetimes Γ →
      (τ.substLifetimes ρ).AllValidLifetimes (Γ.substLifetimes ρ) := by
  have hα : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftLiveOpt Γ α →
      LftLiveOpt (Γ.substLifetimes ρ) (α.map ρ) :=
    fun h => (LftLiveOpt.substLifetimes_iff ρ).mpr h
  intro τ Γ h
  induction h with
  | lit heq => subst heq; simp only [Value.substLifetimes]; exact .lit rfl
  | var heq => subst heq; simp only [Value.substLifetimes]; exact .var rfl
  | tuple heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      simpa only [List.getElem_map] using ih i (by simpa using hi))
  | mutBorrow heq hl _ _ ihp ihc =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl (hα hl) ihp ihc
  | shrBorrow heq hl _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl (hα hl) ih
  | mutLoan heq hl _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl (hα hl) ih
  | shrLoan heq hl _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl (hα hl) ih
  | resBorrow heq hl hl' _ _ ihp ihf =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrow rfl (hα hl) (hα hl') ihp ihf
  | resLoan heq hl hl' _ _ _ ihp ihc ihf =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoan rfl (hα hl) (hα hl') ihp ihc ihf
  | box heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .box rfl ih
  | adt heq hαs _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    exact .adt rfl
      (fun i hi => by
        simpa only [List.getElem_map] using hα (hαs i (by simpa using hi)))
      (fun j hj => by
        simpa only [List.getElem_map] using ih j (by simpa using hj))
  | cons heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .cons rfl (fun k hk => by
      simpa only [List.getElem_map] using ih k (by simpa using hk))
  | bot heq => subst heq; simp only [Value.substLifetimes]; exact .bot rfl
  | symbolic heq => subst heq; simp only [Value.substLifetimes]; exact .symbolic rfl
  | ifThenElse heq _ _ ih₀ ih₁ =>
    subst heq
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl ih₀ ih₁
  | @fnPtr Γ v n C τs τ βs heq hfr hC _ _ ihs ih =>
    subst heq
    rw [Value.substLifetimes_fnPtr]
    refine .fnPtr (βs := βs.map ρ) rfl ?_ ?_ (fun i hi => ?_) ?_
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · rw [← LftVarConstraint.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact LftVarConstraint.forall_substLifetimes ρ (fun _ h => hα h) hC
    · have hi' : i < τs.length := by simpa using hi
      rw [List.getElem_map, ← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ihs i hi'
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ih

/-- `Γ ⊢ live(τ)` is invariant under renaming along a permutation. -/
theorem Value.AllLiveLifetimes.substLifetimes :
    ∀ (τ : Value) {Γ : LftCtx}, τ.AllLiveLifetimes Γ →
      (τ.substLifetimes ρ).AllLiveLifetimes (Γ.substLifetimes ρ) := by
  have hα : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftLiveNonempty Γ α →
      LftLiveNonempty (Γ.substLifetimes ρ) (α.map ρ) :=
    fun h => (LftLiveNonempty.substLifetimes_iff ρ).mpr h
  intro τ Γ h
  induction h with
  | lit heq => subst heq; simp only [Value.substLifetimes]; exact .lit rfl
  | var heq => subst heq; simp only [Value.substLifetimes]; exact .var rfl
  | tuple heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      simpa only [List.getElem_map] using ih i (by simpa using hi))
  | mutBorrow heq hl _ _ ihp ihc =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl (hα hl) ihp ihc
  | shrBorrow heq hl _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl (hα hl) ih
  | mutLoan heq hl _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl (hα hl) ih
  | shrLoan heq hl _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl (hα hl) ih
  | resBorrow heq hl hl' _ _ ihp ihf =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrow rfl (hα hl) (hα hl') ihp ihf
  | resLoan heq hl hl' _ _ _ ihp ihc ihf =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoan rfl (hα hl) (hα hl') ihp ihc ihf
  | box heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .box rfl ih
  | adt heq hαs _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    exact .adt rfl
      (fun i hi => by
        simpa only [List.getElem_map] using hα (hαs i (by simpa using hi)))
      (fun j hj => by
        simpa only [List.getElem_map] using ih j (by simpa using hj))
  | cons heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .cons rfl (fun k hk => by
      simpa only [List.getElem_map] using ih k (by simpa using hk))
  | bot heq => subst heq; simp only [Value.substLifetimes]; exact .bot rfl
  | symbolic heq => subst heq; simp only [Value.substLifetimes]; exact .symbolic rfl
  | ifThenElse heq _ _ ih₀ ih₁ =>
    subst heq
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl ih₀ ih₁
  | @fnPtr Γ v n C τs τ βs heq hfr hC _ _ ihs ih =>
    subst heq
    rw [Value.substLifetimes_fnPtr]
    refine .fnPtr (βs := βs.map ρ) rfl ?_ ?_ (fun i hi => ?_) ?_
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · rw [← LftVarConstraint.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact LftVarConstraint.forall_substLifetimes ρ (fun _ h => hα h) hC
    · have hi' : i < τs.length := by simpa using hi
      rw [List.getElem_map, ← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ihs i hi'
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ih

/-! ### `no_lifetime_for(Γ, τ)` -/

/-- `no_lifetime_for(Γ, τ)` is invariant under renaming along a permutation. -/
theorem Value.noLifetimeFor.substLifetimes :
    ∀ (τ : Value) {Γ : LftCtx}, τ.noLifetimeFor Γ →
      (τ.substLifetimes ρ).noLifetimeFor (Γ.substLifetimes ρ) := by
  have hα : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftLiveOpt Γ α →
      LftLiveOpt (Γ.substLifetimes ρ) (α.map ρ) :=
    fun h => (LftLiveOpt.substLifetimes_iff ρ).mpr h
  intro τ Γ h
  induction h with
  | lit heq => subst heq; simp only [Value.substLifetimes]; exact .lit rfl
  | var heq => subst heq; simp only [Value.substLifetimes]; exact .var rfl
  | tuple heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .tuple rfl (fun i hi => by
      simpa only [List.getElem_map] using ih i (by simpa using hi))
  | mutBorrow heq hl _ _ ihp ihc =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl (hα hl) ihp ihc
  | shrBorrow heq hl _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl (hα hl) ih
  | mutLoan heq hl _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl (hα hl) ih
  | shrLoan heq hl _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl (hα hl) ih
  | resBorrow heq hl hl' _ _ ihp ihf =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrow rfl (hα hl) (hα hl') ihp ihf
  | resLoan heq hl hl' _ _ _ ihp ihc ihf =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoan rfl (hα hl) (hα hl') ihp ihc ihf
  | box heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .box rfl ih
  | adt heq hαs _ ih =>
    subst heq
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    exact .adt rfl
      (fun i hi => by
        simpa only [List.getElem_map] using hα (hαs i (by simpa using hi)))
      (fun j hj => by
        simpa only [List.getElem_map] using ih j (by simpa using hj))
  | cons heq _ ih =>
    subst heq
    simp only [Value.substLifetimes]
    exact .cons rfl (fun k hk => by
      simpa only [List.getElem_map] using ih k (by simpa using hk))
  | bot heq => subst heq; simp only [Value.substLifetimes]; exact .bot rfl
  | symbolic heq => subst heq; simp only [Value.substLifetimes]; exact .symbolic rfl
  | ifThenElse heq _ _ ih₀ ih₁ =>
    subst heq
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl ih₀ ih₁
  | @fnPtr Γ v n C τs τ βs heq hfr hC _ _ ihs ih =>
    subst heq
    rw [Value.substLifetimes_fnPtr]
    refine .fnPtr (βs := βs.map ρ) rfl ?_ ?_ (fun i hi => ?_) ?_
    · rw [← Value.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · rw [← LftVarConstraint.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact LftVarConstraint.forall_substLifetimes ρ (fun _ h => hα h) hC
    · have hi' : i < τs.length := by simpa using hi
      rw [List.getElem_map, ← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ihs i hi'
    · rw [← Value.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ih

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
    (ih : ∀ τ ∈ τs, (∀ x ∈ τ.fullLifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimes f = τ.mapOptLifetimes g)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅, f (some x) = g (some x)) :
    τs.map (Value.mapOptLifetimes f) = τs.map (Value.mapOptLifetimes g) :=
  List.map_congr_left (fun τ hτ =>
    ih τ hτ (fun x hx => h x (Values.mem_foldl_fullLifetimes hτ hx)))

/-- `Value.mapOptLifetimes` only depends on the free lifetimes of the value. -/
theorem Value.mapOptLifetimes_congr {f g : Option Lifetime → Option Lifetime}
    (h0 : f none = g none) :
    ∀ τ : Value, (∀ x ∈ τ.fullLifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimes f = τ.mapOptLifetimes g := by
  intro τ
  induction τ using Value.induct with
  | lit => intro; simp only [Value.mapOptLifetimes]
  | var => intro; simp only [Value.mapOptLifetimes]
  | symbolic => intro; simp only [Value.mapOptLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Value.fullLifetimes] at h
      simp only [Value.mapOptLifetimes, Values.mapOptLifetimes_congr ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.fullLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.fullLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.fullLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan α τ ih =>
      intro h
      simp only [Value.fullLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan α p c β fr ihp ihc ihf =>
      intro h
      simp only [Value.fullLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow α p β fr ihp ihf =>
      intro h
      simp only [Value.fullLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box τ ih =>
      intro h
      simp only [Value.fullLifetimes] at h
      simp only [Value.mapOptLifetimes, ih h]
  | bot τ ih =>
      intro h
      simp only [Value.fullLifetimes] at h
      simp only [Value.mapOptLifetimes, ih h]
  | adt T αs τs ih =>
      intro h
      simp only [Value.fullLifetimes, Finset.mem_union] at h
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
      simp only [Value.fullLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes,
        Values.mapOptLifetimes_congr ihτ (fun x hx => h x (Or.inl hx)),
        Values.mapOptLifetimes_congr ihυ (fun x hx => h x (Or.inr hx))]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Value.fullLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes,
        LftVarConstraint.mapFree_congr h0 C (fun x hx => h x (Or.inl (Or.inl hx))),
        Values.mapOptLifetimes_congr ihs (fun x hx => h x (Or.inl (Or.inr hx))),
        ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.fullLifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimes, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]

/-- `Value.mapOptLifetimesNoLayout` on a list only depends on the free lifetimes. -/
theorem Values.mapOptLifetimesNoLayout_congr {f g : Option Lifetime → Option Lifetime} {τs : List Value}
    (ih : ∀ τ ∈ τs, (∀ x ∈ τ.lifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimesNoLayout f = τ.mapOptLifetimesNoLayout g)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, f (some x) = g (some x)) :
    τs.map (Value.mapOptLifetimesNoLayout f) = τs.map (Value.mapOptLifetimesNoLayout g) :=
  List.map_congr_left (fun τ hτ =>
    ih τ hτ (fun x hx => h x (Values.mem_foldl_lifetimes hτ hx)))

/-- `Value.mapOptLifetimesNoLayout` only depends on the free lifetimes of the value. -/
theorem Value.mapOptLifetimesNoLayout_congr {f g : Option Lifetime → Option Lifetime}
    (h0 : f none = g none) :
    ∀ τ : Value, (∀ x ∈ τ.lifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimesNoLayout f = τ.mapOptLifetimesNoLayout g := by
  intro τ
  induction τ using Value.induct with
  | lit => intro; simp only [Value.mapOptLifetimesNoLayout]
  | var => intro; simp only [Value.mapOptLifetimesNoLayout]
  | symbolic => intro; simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      intro h
      simp only [Value.lifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, Values.mapOptLifetimesNoLayout_congr ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow α τ ih =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan α τ ih =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan α p c β fr ihp ihc ihf =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow α p β fr ihp ihf =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box τ ih =>
      intro h
      simp only [Value.lifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ih h]
  | bot τ ih =>
      intro _
      simp only [Value.mapOptLifetimesNoLayout]
  | adt T αs τs ih =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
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
      simp only [Value.lifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, Values.mapOptLifetimesNoLayout_congr ihυ h]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.mapOptLifetimesNoLayout,
        LftVarConstraint.mapFree_congr h0 C (fun x hx => h x (Or.inl (Or.inl hx))),
        Values.mapOptLifetimesNoLayout_congr ihs (fun x hx => h x (Or.inl (Or.inr hx))),
        ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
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

theorem LftLiveOpt.addLives {Γ : LftCtx} {βs : List Lifetime} {α : Option Lifetime}
    (h : LftLiveOpt Γ α) : LftLiveOpt (Γ.addLives βs) α := by
  rcases α with _ | a
  · trivial
  · exact LftLive.addLives_iff.mpr (Or.inl h)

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
    {τ : Value} (h : ∀ β ∈ βs, β ∉ τ.fullLifetimes) :
    τ.mapOptLifetimes (Lifetime.fixOn βs g) = τ.mapOptLifetimes g :=
  Value.mapOptLifetimes_congr (Lifetime.fixOn_none βs g) τ fun x hx =>
    Lifetime.fixOn_of_not_mem g fun hxβ => h x hxβ hx

theorem Value.mapOptLifetimesNoLayout_fixOn {βs : List Lifetime}
    (g : Option Lifetime → Option Lifetime) {τ : Value} (h : ∀ β ∈ βs, β ∉ τ.lifetimes) :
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
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveOpt Γ' (g a))
    (βs : List Lifetime) :
    ∀ a : Option Lifetime, LftLiveOpt (Γ.addLives βs) a →
      LftLiveOpt (Γ'.addLives βs) (Lifetime.fixOn βs g a) := by
  intro a ha
  rcases a with _ | b
  · exact (hg none trivial).addLives
  · by_cases hb : b ∈ βs
    · simp only [Lifetime.fixOn, hb, if_true, LftLiveOpt]
      exact LftLive.addLives_iff.mpr (Or.inr hb)
    · rw [Lifetime.fixOn_of_not_mem g hb]
      have ha' : LftLive Γ b := (LftLive.addLives_iff.mp ha).resolve_right hb
      exact (hg (some b) ha').addLives

/-- A lifetime map sending valid lifetimes to valid lifetimes sends a valid
    optional lifetime of a type to a valid one. -/
theorem LftLiveOpt.mapFree {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ a → LftLiveOpt Γ' (g a))
    {α : Option LftVar} (h : LftLiveOptV Γ α) : LftLiveOptV Γ' (LftVar.mapFree g α) := by
  obtain ⟨a, rfl, h⟩ := h
  rcases a with _ | a
  · exact ⟨g none, rfl, hg none h⟩
  · exact ⟨g (some a), rfl, hg (some a) h⟩

/-! ### Every fresh choice of opening lifetimes -/

/-- Two fresh choices of opening lifetimes for a function pointer are exchanged
    by a permutation fixing the context and the pointer. -/
theorem fnPtr_fresh_swap {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ : Value} {βs βs' : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).fullLifetimes))
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).fullLifetimes)) :
    ∃ ρ : Equiv.Perm Lifetime, βs.map ρ = βs' ∧ Γ.substLifetimes ρ = Γ ∧
      LftVarConstraint.substLifetimes ρ C = C ∧
      (∀ τ' ∈ τs, τ'.substLifetimes ρ = τ') ∧ τ.substLifetimes ρ = τ := by
  obtain ⟨ρ, hβ, hfix⟩ := hfr.exists_perm hfr'
  obtain ⟨hC, hτs, hτ⟩ := Value.fullLifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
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

/-! ### Predicates ignoring the layout annotations -/

/-- `Γ ⊢ valid(τ)` ignores the layout annotations. -/
theorem Value.allValid_eraseLayout_iff :
    ∀ (τ : Value) {Γ : LftCtx}, τ.eraseLayout.AllValidLifetimes Γ ↔ τ.AllValidLifetimes Γ := by
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.eraseLayout]
  case var => intros; simp only [Value.eraseLayout]
  case symbolic => intros; simp only [Value.eraseLayout]
  case bot => intros; simp only [Value.eraseLayout, Value.AllValidLifetimes_bot]
  case tuple =>
    intro τs ih Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_tuple,
      List.forall_mem_map]
    exact forall₂_congr fun τ hτ => ih τ hτ
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_mutBorrow, ihp, ihc]
  case shrBorrow =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.AllValidLifetimes_shrBorrow, ih]
  case mutLoan =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.AllValidLifetimes_mutLoan, ih]
  case shrLoan =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.AllValidLifetimes_shrLoan, ih]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_resLoan, ihp, ihc, ihf]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_resBorrow, ihp, ihf]
  case box => intro τ ih Γ; simp only [Value.eraseLayout, Value.AllValidLifetimes_box, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ; simp only [Value.eraseLayout, Value.AllValidLifetimes_ifThenElse, ih₀, ih₁]
  case adt =>
    intro T αs τs ih Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_adt,
      List.forall_mem_map]
    exact and_congr_right' (forall₂_congr fun τ hτ => ih τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ
    simp only [Value.eraseLayout, Value.AllValidLifetimes_cons,
      List.forall_mem_map]
    exact forall₂_congr fun υ hυ => ihυ υ hυ
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ
    have hlft : (Value.fnPtr n C (τs.map Value.eraseLayout) τ.eraseLayout).lifetimes =
        (Value.fnPtr n C τs τ).lifetimes := by
      have := Value.lifetimes_eraseLayout_eq (.fnPtr n C τs τ)
      simpa only [Value.eraseLayout] using this
    simp only [Value.eraseLayout]
    rw [Value.AllValidLifetimes_fnPtr, Value.AllValidLifetimes_fnPtr, hlft]
    constructor
    · rintro ⟨βs, hfr, hC, hτs, hτ⟩
      refine ⟨βs, hfr, hC, fun τ' hτ' => ?_, ?_⟩
      · exact ((ihop 0 (βs.map some)).1 τ' hτ').mp
          (by rw [Value.eraseLayout_openLft]; exact hτs _ (List.mem_map_of_mem hτ'))
      · exact ((ihop 0 (βs.map some)).2).mp (by rw [Value.eraseLayout_openLft]; exact hτ)
    · rintro ⟨βs, hfr, hC, hτs, hτ⟩
      refine ⟨βs, hfr, hC, fun x hx => ?_, ?_⟩
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hx
        rw [Value.openBody, ← Value.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).1 τ₀ hτ₀).mpr (hτs τ₀ hτ₀)
      · rw [Value.openBody, ← Value.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).2).mpr hτ

/-- `Γ ⊢ live(τ)` ignores the layout annotations. -/
theorem Value.allLive_eraseLayout_iff :
    ∀ (τ : Value) {Γ : LftCtx}, τ.eraseLayout.AllLiveLifetimes Γ ↔ τ.AllLiveLifetimes Γ := by
  refine Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.eraseLayout]
  case var => intros; simp only [Value.eraseLayout]
  case symbolic => intros; simp only [Value.eraseLayout]
  case bot => intros; simp only [Value.eraseLayout, Value.AllLiveLifetimes_bot]
  case tuple =>
    intro τs ih Γ
    simp only [Value.eraseLayout, Value.AllLiveLifetimes_tuple,
      List.forall_mem_map]
    exact forall₂_congr fun τ hτ => ih τ hτ
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ
    simp only [Value.eraseLayout, Value.AllLiveLifetimes_mutBorrow, ihp, ihc]
  case shrBorrow =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.AllLiveLifetimes_shrBorrow, ih]
  case mutLoan =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.AllLiveLifetimes_mutLoan, ih]
  case shrLoan =>
    intro α τ ih Γ; simp only [Value.eraseLayout, Value.AllLiveLifetimes_shrLoan, ih]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ
    simp only [Value.eraseLayout, Value.AllLiveLifetimes_resLoan, ihp, ihc, ihf]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ
    simp only [Value.eraseLayout, Value.AllLiveLifetimes_resBorrow, ihp, ihf]
  case box => intro τ ih Γ; simp only [Value.eraseLayout, Value.AllLiveLifetimes_box, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ; simp only [Value.eraseLayout, Value.AllLiveLifetimes_ifThenElse, ih₀, ih₁]
  case adt =>
    intro T αs τs ih Γ
    simp only [Value.eraseLayout, Value.AllLiveLifetimes_adt,
      List.forall_mem_map]
    exact and_congr_right' (forall₂_congr fun τ hτ => ih τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ
    simp only [Value.eraseLayout, Value.AllLiveLifetimes_cons,
      List.forall_mem_map]
    exact forall₂_congr fun υ hυ => ihυ υ hυ
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ
    have hlft : (Value.fnPtr n C (τs.map Value.eraseLayout) τ.eraseLayout).lifetimes =
        (Value.fnPtr n C τs τ).lifetimes := by
      have := Value.lifetimes_eraseLayout_eq (.fnPtr n C τs τ)
      simpa only [Value.eraseLayout] using this
    simp only [Value.eraseLayout]
    rw [Value.AllLiveLifetimes_fnPtr, Value.AllLiveLifetimes_fnPtr, hlft]
    constructor
    · rintro ⟨βs, hfr, hC, hτs, hτ⟩
      refine ⟨βs, hfr, hC, fun τ' hτ' => ?_, ?_⟩
      · exact ((ihop 0 (βs.map some)).1 τ' hτ').mp
          (by rw [Value.eraseLayout_openLft]; exact hτs _ (List.mem_map_of_mem hτ'))
      · exact ((ihop 0 (βs.map some)).2).mp (by rw [Value.eraseLayout_openLft]; exact hτ)
    · rintro ⟨βs, hfr, hC, hτs, hτ⟩
      refine ⟨βs, hfr, hC, fun x hx => ?_, ?_⟩
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hx
        rw [Value.openBody, ← Value.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).1 τ₀ hτ₀).mpr (hτs τ₀ hτ₀)
      · rw [Value.openBody, ← Value.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).2).mpr hτ

/-- Two fresh choices of opening lifetimes for a function pointer are exchanged
    by a permutation fixing the context and the pointer up to its layout
    annotations: the freshness only avoids `lifetimes(fn …)`, which ignores them. -/
theorem fnPtr_fresh_swap_eraseLayout {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint}
    {τs : List Value} {τ : Value} {βs βs' : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes))
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes)) :
    ∃ ρ : Equiv.Perm Lifetime, βs.map ρ = βs' ∧ Γ.substLifetimes ρ = Γ ∧
      LftVarConstraint.substLifetimes ρ C = C ∧
      (∀ τ' ∈ τs, (τ'.substLifetimes ρ).eraseLayout = τ'.eraseLayout) ∧
      (τ.substLifetimes ρ).eraseLayout = τ.eraseLayout := by
  obtain ⟨ρ, hβ, hfix⟩ := hfr.exists_perm hfr'
  obtain ⟨hC, hτs, hτ⟩ := Value.lifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  refine ⟨ρ, hβ, LftCtx.substLifetimes_eq_self ρ fun x hx => hfix x (Finset.mem_union_left _ hx),
    LftVarConstraint.substLifetimes_eq_self fun x hx =>
      hfix x (Finset.mem_union_right _ (hC x hx)),
    fun τ' hτ' => Value.eraseLayout_substLifetimes_eq_self fun x hx =>
      hfix x (Finset.mem_union_right _ (hτs τ' hτ' x hx)),
    Value.eraseLayout_substLifetimes_eq_self fun x hx =>
      hfix x (Finset.mem_union_right _ (hτ x hx))⟩

/-- `Γ ⊢ valid(fn …)` holds at every fresh choice of opening lifetimes. -/
theorem Value.AllValidLifetimes.fnPtr_forall {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).AllValidLifetimes Γ) {βs' : List Lifetime}
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes)) :
    LftVarConstraint.AllValid (Γ.addLives βs') (LftVarConstraint.openBody (βs'.map some) C) ∧
      (∀ τ' ∈ τs, (τ'.openBody (βs'.map some)).AllValidLifetimes (Γ.addLives βs')) ∧
      (τ.openBody (βs'.map some)).AllValidLifetimes (Γ.addLives βs') := by
  obtain ⟨βs, hfr, hC, hτs, hτ⟩ := Value.AllValidLifetimes_fnPtr.mp h
  obtain ⟨ρ, hβ, hΓ, hCρ, hτsρ, hτρ⟩ := fnPtr_fresh_swap_eraseLayout hfr hfr'
  have hopen : ∀ x : Value, (x.substLifetimes ρ).eraseLayout = x.eraseLayout →
      (x.openBody (βs.map some)).AllValidLifetimes (Γ.addLives βs) →
      (x.openBody (βs'.map some)).AllValidLifetimes (Γ.addLives βs') := by
    intro x hx hv
    have := Value.AllValidLifetimes.substLifetimes ρ _ hv
    rw [LftCtx.addLives_substLifetimes, Value.substLifetimes_openBody, hΓ, hβ] at this
    rw [← Value.allValid_eraseLayout_iff] at this ⊢
    rwa [Value.eraseLayout_openBody_congr _ hx] at this
  refine ⟨?_, fun τ' hτ' => hopen τ' (hτsρ τ' hτ') (hτs τ' hτ'), hopen τ hτρ hτ⟩
  have := LftVarConstraint.forall_substLifetimes ρ
    (fun _ h => (LftLiveOpt.substLifetimes_iff ρ).mpr h) hC
  rwa [fnPtr_fresh_swap_constraints hβ hCρ, LftCtx.addLives_substLifetimes, hΓ, hβ] at this

/-- `Γ ⊢ live(fn …)` holds at every fresh choice of opening lifetimes. -/
theorem Value.AllLiveLifetimes.fnPtr_forall {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).AllLiveLifetimes Γ) {βs' : List Lifetime}
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes)) :
    LftVarConstraint.AllLive (Γ.addLives βs') (LftVarConstraint.openBody (βs'.map some) C) ∧
      (∀ τ' ∈ τs, (τ'.openBody (βs'.map some)).AllLiveLifetimes (Γ.addLives βs')) ∧
      (τ.openBody (βs'.map some)).AllLiveLifetimes (Γ.addLives βs') := by
  obtain ⟨βs, hfr, hC, hτs, hτ⟩ := Value.AllLiveLifetimes_fnPtr.mp h
  obtain ⟨ρ, hβ, hΓ, hCρ, hτsρ, hτρ⟩ := fnPtr_fresh_swap_eraseLayout hfr hfr'
  have hopen : ∀ x : Value, (x.substLifetimes ρ).eraseLayout = x.eraseLayout →
      (x.openBody (βs.map some)).AllLiveLifetimes (Γ.addLives βs) →
      (x.openBody (βs'.map some)).AllLiveLifetimes (Γ.addLives βs') := by
    intro x hx hv
    have := Value.AllLiveLifetimes.substLifetimes ρ _ hv
    rw [LftCtx.addLives_substLifetimes, Value.substLifetimes_openBody, hΓ, hβ] at this
    rw [← Value.allLive_eraseLayout_iff] at this ⊢
    rwa [Value.eraseLayout_openBody_congr _ hx] at this
  refine ⟨?_, fun τ' hτ' => hopen τ' (hτsρ τ' hτ') (hτs τ' hτ'), hopen τ hτρ hτ⟩
  have := LftVarConstraint.forall_substLifetimes ρ
    (fun _ h => (LftLiveNonempty.substLifetimes_iff ρ).mpr h) hC
  rwa [fnPtr_fresh_swap_constraints hβ hCρ, LftCtx.addLives_substLifetimes, hΓ, hβ] at this

/-- `no_lifetime_for(Γ, fn …)` holds at every fresh choice of opening lifetimes. -/
theorem Value.noLifetimeFor.fnPtr_forall {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).noLifetimeFor Γ) {βs' : List Lifetime}
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).lifetimes)) :
    LftVarConstraint.AllValid (Γ.addLives βs') (LftVarConstraint.openBody (βs'.map some) C) ∧
      (∀ τ' ∈ τs, (τ'.openBody (βs'.map some)).noLifetimeFor (Γ.addLives βs')) ∧
      (τ.openBody (βs'.map some)).noLifetimeFor (Γ.addLives βs') := by
  obtain ⟨hC, hτs, hτ⟩ := (Value.noLifetimeFor_iff_allValid.mp h).fnPtr_forall hfr'
  exact ⟨hC, fun τ' hτ' => Value.noLifetimeFor_iff_allValid.mpr (hτs τ' hτ'),
    Value.noLifetimeFor_iff_allValid.mpr hτ⟩


end BorrowCheck.BC

end
