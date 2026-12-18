/-
  BorrowCheck.BC.Proofs.Equivariance — the predicates opening function-pointer
  binders are invariant under renaming the lifetimes along a permutation, hence
  do not depend on the choice of the fresh opening lifetimes.

  `Ty.ValidLifetimes`, `Ty.LiveLifetimes`, `Ty.NoLifetimeFor` and
  `Ty.HasDeadBorrow` open the binder of a function pointer with *some* fresh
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
theorem substLifetimes_eq_self_of_fix {ρ : Equiv.Perm Lifetime} {Γ : LftCtx} {τ : Ty}
    (h : ∀ x ∈ Γ.lifetimes ∪ τ.fullLifetimes, ρ x = x) :
    Γ.substLifetimes ρ = Γ ∧ τ.substLifetimes ρ = τ :=
  ⟨LftCtx.substLifetimes_eq_self ρ fun x hx => h x (Finset.mem_union_left _ hx),
    Ty.substLifetimes_eq_self fun x hx => h x (Finset.mem_union_right _ hx)⟩

section perm
variable (ρ : Equiv.Perm Lifetime)

/-! ### Renaming optional lifetimes -/
theorem LftValid.substLifetimes_iff {Γ : LftCtx} {α : Option Lifetime} :
    LftValid (Γ.substLifetimes ρ) (α.map ρ) ↔ LftValid Γ α := by
  rcases α with _ | a
  · simp [LftValid]
  · simp only [Option.map_some, LftValid_some]
    exact LftLive.substLifetimes_iff ρ

theorem LftLiveOpt.substLifetimes_iff {Γ : LftCtx} {α : Option Lifetime} :
    LftLiveOpt (Γ.substLifetimes ρ) (α.map ρ) ↔ LftLiveOpt Γ α := by
  rcases α with _ | a
  · simp [LftLiveOpt]
  · simp only [Option.map_some, LftLiveOpt]
    exact LftLive.substLifetimes_iff ρ

theorem LftValidV.substLifetimes_iff {Γ : LftCtx} {α : Option LftVar} :
    LftValidV (Γ.substLifetimes ρ) (α.map (LftVar.rename ρ)) ↔ LftValidV Γ α := by
  rcases α with _ | (a | b)
  · simp
  · simp only [Option.map_some, LftVar.rename, LftValidV_free]
    exact LftLive.substLifetimes_iff ρ
  · simp [LftVar.rename]

theorem LftLiveOptV.substLifetimes_iff {Γ : LftCtx} {α : Option LftVar} :
    LftLiveOptV (Γ.substLifetimes ρ) (α.map (LftVar.rename ρ)) ↔ LftLiveOptV Γ α := by
  rcases α with _ | (a | b)
  · simp
  · simp only [Option.map_some, LftVar.rename, LftLiveOptV_free]
    exact LftLive.substLifetimes_iff ρ
  · simp [LftVar.rename]

/-- Renaming the opened constraints of a function pointer. -/
theorem LftVarConstraint.substLifetimes_openBody' (βs : List Lifetime)
    (C : List LftVarConstraint) :
    LftVarConstraint.substLifetimes ρ (LftVarConstraint.open (βs.map some) 0 C) =
      LftVarConstraint.open ((βs.map ρ).map some) 0 (LftVarConstraint.substLifetimes ρ C) :=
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
theorem Tys.allValidLifetimes_iff {Γ : LftCtx} {τs : List Ty} :
    Tys.ValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.ValidLifetimes Γ :=
  Iff.rfl

theorem Tys.allLiveLifetimes_iff {Γ : LftCtx} {τs : List Ty} :
    Tys.LiveLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.LiveLifetimes Γ :=
  Iff.rfl

/-- `Γ ⊢ valid(τ)` is invariant under renaming along a permutation. -/
theorem Ty.ValidLifetimes.substLifetimes :
    ∀ (τ : Ty) {Γ : LftCtx}, τ.ValidLifetimes Γ →
      (τ.substLifetimes ρ).ValidLifetimes (Γ.substLifetimes ρ) := by
  intro τ Γ h
  rw [Ty.allValidLifetimes_iff, Ty.allLifetimes_substLifetimes]
  exact Ty.allLifetimes_mono (fun α hα => (LftValidV.substLifetimes_iff ρ).mpr hα) τ h

/-- `Γ ⊢ live(τ)` is invariant under renaming along a permutation. -/
theorem Ty.LiveLifetimes.substLifetimes :
    ∀ (τ : Ty) {Γ : LftCtx}, τ.LiveLifetimes Γ →
      (τ.substLifetimes ρ).LiveLifetimes (Γ.substLifetimes ρ) := by
  intro τ Γ h
  rw [Ty.allLiveLifetimes_iff, Ty.allLifetimes_substLifetimes]
  exact Ty.allLifetimes_mono (fun α hα => (LftLiveOptV.substLifetimes_iff ρ).mpr hα) τ h

/-! ### `no_lifetime_for(Γ, τ)` -/

/-- `no_lifetime_for(Γ, τ)` is invariant under renaming along a permutation. -/
theorem Ty.NoLifetimeFor.substLifetimes :
    ∀ (τ : Ty) {Γ : LftCtx}, τ.NoLifetimeFor Γ →
      (τ.substLifetimes ρ).NoLifetimeFor (Γ.substLifetimes ρ) := by
  have hα : ∀ {Γ : LftCtx} {α : Option Lifetime}, LftValid Γ α →
      LftValid (Γ.substLifetimes ρ) (α.map ρ) :=
    fun h => (LftValid.substLifetimes_iff ρ).mpr h
  intro τ Γ h
  induction h with
  | lit heq => subst heq; simp only [Ty.substLifetimes]; exact .lit rfl
  | var heq => subst heq; simp only [Ty.substLifetimes]; exact .var rfl
  | tuple heq _ ih =>
    subst heq
    simp only [Ty.substLifetimes]
    exact .tuple rfl (fun i hi => by
      simpa only [List.getElem_map] using ih i (by simpa using hi))
  | mutBorrow heq hl _ _ ihp ihc =>
    subst heq
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl (hα hl) ihp ihc
  | shrBorrow heq hl _ ih =>
    subst heq
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl (hα hl) ih
  | mutLoan heq hl _ ih =>
    subst heq
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl (hα hl) ih
  | shrLoan heq hl _ ih =>
    subst heq
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl (hα hl) ih
  | resBorrow heq hl hl' _ _ ihp ihf =>
    subst heq
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrow rfl (hα hl) (hα hl') ihp ihf
  | resLoan heq hl hl' _ _ _ ihp ihc ihf =>
    subst heq
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .resLoan rfl (hα hl) (hα hl') ihp ihc ihf
  | box heq _ ih =>
    subst heq
    simp only [Ty.substLifetimes]
    exact .box rfl ih
  | adt heq hαs _ ih =>
    subst heq
    simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
    exact .adt rfl
      (fun i hi => by
        simpa only [List.getElem_map] using hα (hαs i (by simpa using hi)))
      (fun j hj => by
        simpa only [List.getElem_map] using ih j (by simpa using hj))
  | cons heq _ ih =>
    subst heq
    simp only [Ty.substLifetimes]
    exact .cons rfl (fun k hk => by
      simpa only [List.getElem_map] using ih k (by simpa using hk))
  | bot heq => subst heq; simp only [Ty.substLifetimes]; exact .bot rfl
  | symbolic heq => subst heq; simp only [Ty.substLifetimes]; exact .symbolic rfl
  | ifThenElse heq _ _ ih₀ ih₁ =>
    subst heq
    simp only [Ty.substLifetimes]
    exact .ifThenElse rfl ih₀ ih₁
  | @fnPtr Γ v n C τs τ βs heq hfr hC _ _ ihs ih =>
    subst heq
    rw [Ty.substLifetimes_fnPtr]
    refine .fnPtr (βs := βs.map ρ) rfl ?_ ?_ (fun i hi => ?_) ?_
    · rw [← Ty.substLifetimes_fnPtr]
      exact hfr.substLifetimes_fnPtr ρ
    · rw [← LftVarConstraint.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact LftVarConstraint.forall_substLifetimes ρ (fun _ h => hα h) hC
    · have hi' : i < τs.length := by simpa using hi
      rw [List.getElem_map, ← Ty.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ihs i hi'
    · rw [← Ty.substLifetimes_openBody, ← LftCtx.addLives_substLifetimes]
      exact ih
  | variants heq _ ih =>
    subst heq
    rw [Ty.substLifetimes_variants]
    refine .variants rfl fun n υs h k hk => ?_
    obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
    simpa only [List.getElem_map] using ih n υs₀ h₀ k (by simpa using hk)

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

/-- `Ty.mapOptLifetimes` on a list only depends on the free lifetimes. -/
theorem Tys.mapOptLifetimes_congr {f g : Option Lifetime → Option Lifetime} {τs : List Ty}
    (ih : ∀ τ ∈ τs, (∀ x ∈ τ.fullLifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimes f = τ.mapOptLifetimes g)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅, f (some x) = g (some x)) :
    τs.map (Ty.mapOptLifetimes f) = τs.map (Ty.mapOptLifetimes g) :=
  List.map_congr_left (fun τ hτ =>
    ih τ hτ (fun x hx => h x (Tys.mem_foldl_fullLifetimes hτ hx)))

/-- `Ty.mapOptLifetimes` only depends on the free lifetimes of the value. -/
theorem Ty.mapOptLifetimes_congr {f g : Option Lifetime → Option Lifetime}
    (h0 : f none = g none) :
    ∀ τ : Ty, (∀ x ∈ τ.fullLifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimes f = τ.mapOptLifetimes g := by
  intro τ
  induction τ using Ty.induct with
  | lit => intro; simp only [Ty.mapOptLifetimes]
  | var => intro; simp only [Ty.mapOptLifetimes]
  | symbolic => intro; simp only [Ty.mapOptLifetimes]
  | tuple τs ih =>
      intro h
      simp only [Ty.fullLifetimes] at h
      simp only [Ty.mapOptLifetimes, Tys.mapOptLifetimes_congr ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimes,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow α τ ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimes, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan α τ ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimes, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan α τ ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimes, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan α p c β fr ihp ihc ihf =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimes,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow α p β fr ihp ihf =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimes,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box τ ih =>
      intro h
      simp only [Ty.fullLifetimes] at h
      simp only [Ty.mapOptLifetimes, ih h]
  | bot τ ih =>
      intro h
      simp only [Ty.fullLifetimes] at h
      simp only [Ty.mapOptLifetimes, ih h]
  | adt T αs τs ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      have hα : αs.map (LftVar.mapFree f) = αs.map (LftVar.mapFree g) := by
        refine List.map_congr_left (fun α hα => LftVar.mapFree_congr h0 α (fun x hx => ?_))
        refine h x (Or.inl ?_)
        simp only [LftVar.freeLifetimes, List.mem_toFinset] at hx
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, hx⟩
      simp only [Ty.mapOptLifetimes, hα,
        Tys.mapOptLifetimes_congr ih (fun x hx => h x (Or.inr hx))]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimes,
        Tys.mapOptLifetimes_congr ihτ (fun x hx => h x (Or.inl hx)),
        Tys.mapOptLifetimes_congr ihυ (fun x hx => h x (Or.inr hx))]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimes,
        LftVarConstraint.mapFree_congr h0 C (fun x hx => h x (Or.inl (Or.inl hx))),
        Tys.mapOptLifetimes_congr ihs (fun x hx => h x (Or.inl (Or.inr hx))),
        ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Ty.fullLifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimes, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]
  | variants T τs V ihτ ihV =>
      intro h
      rw [Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants,
        Tys.mapOptLifetimes_congr ihτ
          (fun x hx => h x (Ty.mem_fullLifetimes_variants.mpr (Or.inl hx))),
        Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ =>
          ihV υs hυs υ hυ fun x hx =>
            h x (Ty.mem_fullLifetimes_variants.mpr (Or.inr ⟨υs, hυs, υ, hυ, hx⟩))]

/-- `Ty.mapOptLifetimesNoLayout` on a list only depends on the free lifetimes. -/
theorem Tys.mapOptLifetimesNoLayout_congr {f g : Option Lifetime → Option Lifetime} {τs : List Ty}
    (ih : ∀ τ ∈ τs, (∀ x ∈ τ.lifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimesNoLayout f = τ.mapOptLifetimesNoLayout g)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, f (some x) = g (some x)) :
    τs.map (Ty.mapOptLifetimesNoLayout f) = τs.map (Ty.mapOptLifetimesNoLayout g) :=
  List.map_congr_left (fun τ hτ =>
    ih τ hτ (fun x hx => h x (Tys.mem_foldl_lifetimes hτ hx)))

/-- `Ty.mapOptLifetimesNoLayout` only depends on the free lifetimes of the value. -/
theorem Ty.mapOptLifetimesNoLayout_congr {f g : Option Lifetime → Option Lifetime}
    (h0 : f none = g none) :
    ∀ τ : Ty, (∀ x ∈ τ.lifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimesNoLayout f = τ.mapOptLifetimesNoLayout g := by
  intro τ
  induction τ using Ty.induct with
  | lit => intro; simp only [Ty.mapOptLifetimesNoLayout]
  | var => intro; simp only [Ty.mapOptLifetimesNoLayout]
  | symbolic => intro; simp only [Ty.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      intro h
      simp only [Ty.lifetimes] at h
      simp only [Ty.mapOptLifetimesNoLayout, Tys.mapOptLifetimesNoLayout_congr ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimesNoLayout,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow α τ ih =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimesNoLayout, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan α τ ih =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimesNoLayout, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan α τ ih =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimesNoLayout, LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan α p c β fr ihp ihc ihf =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimesNoLayout,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow α p β fr ihp ihf =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimesNoLayout,
        LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box τ ih =>
      intro h
      simp only [Ty.lifetimes] at h
      simp only [Ty.mapOptLifetimesNoLayout, ih h]
  | bot τ ih =>
      intro _
      simp only [Ty.mapOptLifetimesNoLayout]
  | adt T αs τs ih =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      have hα : αs.map (LftVar.mapFree f) = αs.map (LftVar.mapFree g) := by
        refine List.map_congr_left (fun α hα => LftVar.mapFree_congr h0 α (fun x hx => ?_))
        refine h x (Or.inl ?_)
        simp only [LftVar.freeLifetimes, List.mem_toFinset] at hx
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, hx⟩
      simp only [Ty.mapOptLifetimesNoLayout, hα,
        Tys.mapOptLifetimesNoLayout_congr ih (fun x hx => h x (Or.inr hx))]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [Ty.lifetimes] at h
      simp only [Ty.mapOptLifetimesNoLayout, Tys.mapOptLifetimesNoLayout_congr ihυ h]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimesNoLayout,
        LftVarConstraint.mapFree_congr h0 C (fun x hx => h x (Or.inl (Or.inl hx))),
        Tys.mapOptLifetimesNoLayout_congr ihs (fun x hx => h x (Or.inl (Or.inr hx))),
        ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.mapOptLifetimesNoLayout, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]
  | variants T τs V _ ihV =>
      intro h
      rw [Ty.mapOptLifetimesNoLayout_variants, Ty.mapOptLifetimesNoLayout_variants,
        Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ =>
          ihV υs hυs υ hυ fun x hx => h x (Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, hx⟩)]

/-- Opening commutes with a layout-preserving lifetime map fixing the opening
    lifetimes. -/
theorem Ty.mapOptLifetimesNoLayout_openLft (g : Option Lifetime → Option Lifetime)
    (a : List (Option Lifetime)) (ha : a.map g = a) (τ : Ty) :
    ∀ k, (τ.open a k).mapOptLifetimesNoLayout g = (τ.mapOptLifetimesNoLayout g).open a k := by
  have hl : ∀ k (x : Option LftVar), LftVar.mapFree g (x.bind (LftVar.open a k)) =
      (LftVar.mapFree g x).bind (LftVar.open a k) := fun k x => by
    rw [LftVar.mapFree_openLft, ha]
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ k,
      (τ.open a k).mapOptLifetimesNoLayout g = (τ.mapOptLifetimesNoLayout g).open a k) →
      ∀ k, (τs.map (Ty.open a k)).map (Ty.mapOptLifetimesNoLayout g) =
        (τs.map (Ty.mapOptLifetimesNoLayout g)).map (Ty.open a k) := by
    intro τs ih k
    simp only [List.map_map]
    exact List.map_congr_left (fun τ hτ => ih τ hτ k)
  induction τ using Ty.induct with
  | lit | var | symbolic => intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout]
  | tuple τs ih => intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout, hlist τs ih k]
  | mutBorrow α p c ihp ihc =>
      intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout, hl, ihp k, ihc k]
  | shrBorrow α τ ih => intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout, hl, ih k]
  | mutLoan α τ ih => intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout, hl, ih k]
  | shrLoan α τ ih => intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout, hl, ih k]
  | resLoan α p c β f ihp ihc ihf =>
      intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout, hl, ihp k, ihc k, ihf k]
  | resBorrow α p β f ihp ihf =>
      intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout, hl, ihp k, ihf k]
  | box τ ih => intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout, ih k]
  | adt T αs τs ih =>
      intro k
      simp only [Ty.open, Ty.mapOptLifetimesNoLayout, hlist τs ih k, List.map_map,
        Function.comp_def, hl]
  | cons T n τs υs ihτ ihυ =>
      intro k
      simp only [Ty.open, Ty.mapOptLifetimesNoLayout, hlist υs ihυ k]
  | bot τ ih => intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout]
  | fnPtr n C τs τ ihs ih =>
      intro k
      simp only [Ty.open, Ty.mapOptLifetimesNoLayout, hlist τs ihs (k + 1), ih (k + 1),
        LftVarConstraint.mapFree, LftVarConstraint.open, List.map_map, Function.comp_def, hl]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k; simp only [Ty.open, Ty.mapOptLifetimesNoLayout, ih₀ k, ih₁ k]
  | variants T τs V _ ihV =>
      intro k
      simp only [Ty.open_variants, Ty.mapOptLifetimesNoLayout_variants]
      rw [Variants.map_optMap_comm fun υs hυs => hlist υs (ihV υs hυs) k]



/-! ### Extending the live lifetimes -/

theorem LftCtx.addLives_live (Γ : LftCtx) (βs : List Lifetime) :
    (Γ.addLives βs).live = Γ.live ∪ βs.toFinset := by
  simp [LftCtx.addLives, LftCtx.extend, LftCtx.kill]

theorem LftLive.addLives_iff {Γ : LftCtx} {βs : List Lifetime} {x : Lifetime} :
    LftLive (Γ.addLives βs) x ↔ LftLive Γ x ∨ x ∈ βs := by
  simp [LftLive, LftCtx.addLives_live]

theorem LftValid.addLives {Γ : LftCtx} {βs : List Lifetime} {α : Option Lifetime}
    (h : LftValid Γ α) : LftValid (Γ.addLives βs) α := by
  rcases α with _ | a
  · exact LftValid_none
  · exact LftValid_some.mpr (LftLive.addLives_iff.mpr (Or.inl (LftValid_some.mp h)))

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
theorem Ty.mapOptLifetimes_fixOn {βs : List Lifetime} (g : Option Lifetime → Option Lifetime)
    {τ : Ty} (h : ∀ β ∈ βs, β ∉ τ.fullLifetimes) :
    τ.mapOptLifetimes (Lifetime.fixOn βs g) = τ.mapOptLifetimes g :=
  Ty.mapOptLifetimes_congr (Lifetime.fixOn_none βs g) τ fun x hx =>
    Lifetime.fixOn_of_not_mem g fun hxβ => h x hxβ hx

theorem Ty.mapOptLifetimesNoLayout_fixOn {βs : List Lifetime}
    (g : Option Lifetime → Option Lifetime) {τ : Ty} (h : ∀ β ∈ βs, β ∉ τ.lifetimes) :
    τ.mapOptLifetimesNoLayout (Lifetime.fixOn βs g) = τ.mapOptLifetimesNoLayout g :=
  Ty.mapOptLifetimesNoLayout_congr (Lifetime.fixOn_none βs g) τ fun x hx =>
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
    LftVarConstraint.mapFree g (LftVarConstraint.open (βs.map some) 0 C) =
      LftVarConstraint.open (βs.map some) 0 (LftVarConstraint.mapFree g C) := by
  simp only [LftVarConstraint.mapFree, LftVarConstraint.open,
    List.map_map, Function.comp_def, LftVar.mapFree_openLft, hg]

/-- The lifetime-map hypothesis of `Ty.ValidLifetimes.mapOpt`, under a
    binder opened at `βs` and fixed by the map. -/
theorem LftValid.fixOn_addLives {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftValid Γ a → LftValid Γ' (g a))
    (βs : List Lifetime) :
    ∀ a : Option Lifetime, LftValid (Γ.addLives βs) a →
      LftValid (Γ'.addLives βs) (Lifetime.fixOn βs g a) := by
  intro a ha
  rcases a with _ | b
  · exact (hg none LftValid_none).addLives
  · by_cases hb : b ∈ βs
    · simp only [Lifetime.fixOn, hb, ite_true, LftValid_some]
      exact LftLive.addLives_iff.mpr (Or.inr hb)
    · rw [Lifetime.fixOn_of_not_mem g hb]
      have ha' : LftValid Γ (some b) :=
        LftValid_some.mpr ((LftLive.addLives_iff.mp (LftValid_some.mp ha)).resolve_right hb)
      exact (hg (some b) ha').addLives

/-- A lifetime map sending valid lifetimes to valid lifetimes sends a valid
    optional lifetime of a type to a valid one. -/
theorem LftValid.mapFree {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftValid Γ a → LftValid Γ' (g a))
    {α : Option LftVar} (h : LftValidV Γ α) : LftValidV Γ' (LftVar.mapFree g α) := by
  rcases α with _ | (a | b)
  · exact LftValidV_ofOpt.mpr (hg none h)
  · exact LftValidV_ofOpt.mpr (hg (some a) (LftValid_some.mpr (LftValidV_free.mp h)))
  · exact LftValidV_bound

/-! ### Every fresh choice of opening lifetimes -/

/-- Two fresh choices of opening lifetimes for a function pointer are exchanged
    by a permutation fixing the context and the pointer. -/
theorem fnPtr_fresh_swap {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} {βs βs' : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).fullLifetimes))
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).fullLifetimes)) :
    ∃ ρ : Equiv.Perm Lifetime, βs.map ρ = βs' ∧ Γ.substLifetimes ρ = Γ ∧
      LftVarConstraint.substLifetimes ρ C = C ∧
      (∀ τ' ∈ τs, τ'.substLifetimes ρ = τ') ∧ τ.substLifetimes ρ = τ := by
  obtain ⟨ρ, hβ, hfix⟩ := hfr.exists_perm hfr'
  obtain ⟨hC, hτs, hτ⟩ := Ty.fullLifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  refine ⟨ρ, hβ, LftCtx.substLifetimes_eq_self ρ fun x hx => hfix x (Finset.mem_union_left _ hx),
    LftVarConstraint.substLifetimes_eq_self fun x hx =>
      hfix x (Finset.mem_union_right _ (hC x hx)),
    fun τ' hτ' => Ty.substLifetimes_eq_self fun x hx =>
      hfix x (Finset.mem_union_right _ (hτs τ' hτ' x hx)),
    Ty.substLifetimes_eq_self fun x hx => hfix x (Finset.mem_union_right _ (hτ x hx))⟩

/-- Transporting an opened component of a function pointer along the permutation
    exchanging two fresh choices. -/
theorem fnPtr_fresh_swap_open {ρ : Equiv.Perm Lifetime} {Γ : LftCtx} {βs βs' : List Lifetime}
    {τ : Ty} (hβ : βs.map ρ = βs') (hΓ : Γ.substLifetimes ρ = Γ) (hτ : τ.substLifetimes ρ = τ) :
    (Γ.addLives βs).substLifetimes ρ = Γ.addLives βs' ∧
      (τ.open (βs.map some)).substLifetimes ρ = τ.open (βs'.map some) := by
  rw [LftCtx.addLives_substLifetimes, Ty.substLifetimes_openBody, hΓ, hτ, hβ]
  exact ⟨rfl, rfl⟩

/-- Transporting the opened constraints of a function pointer along the
    permutation exchanging two fresh choices. -/
theorem fnPtr_fresh_swap_constraints {ρ : Equiv.Perm Lifetime} {βs βs' : List Lifetime}
    {C : List LftVarConstraint} (hβ : βs.map ρ = βs') (hC : LftVarConstraint.substLifetimes ρ C = C) :
    LftVarConstraint.substLifetimes ρ (LftVarConstraint.open (βs.map some) 0 C) =
      LftVarConstraint.open (βs'.map some) 0 C := by
  rw [LftVarConstraint.substLifetimes_openBody, hC, hβ]

/-! ### Predicates ignoring the layout annotations -/

/-- `no_lifetime_for(Γ, τ)` ignores the layout annotations. -/
theorem Ty.noLifetimeFor_eraseLayout_iff :
    ∀ (τ : Ty) {Γ : LftCtx}, τ.eraseLayout.NoLifetimeFor Γ ↔ τ.NoLifetimeFor Γ := by
  refine Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intros; simp only [Ty.eraseLayout]
  case var => intros; simp only [Ty.eraseLayout]
  case symbolic => intros; simp only [Ty.eraseLayout]
  case bot => intros; simp only [Ty.eraseLayout, Ty.noLifetimeFor_bot]
  case tuple =>
    intro τs ih Γ
    simp only [Ty.eraseLayout, Ty.noLifetimeFor_tuple,
      List.forall_mem_map]
    exact forall₂_congr fun τ hτ => ih τ hτ
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ
    simp only [Ty.eraseLayout, Ty.noLifetimeFor_mutBorrow, ihp, ihc]
  case shrBorrow =>
    intro α τ ih Γ; simp only [Ty.eraseLayout, Ty.noLifetimeFor_shrBorrow, ih]
  case mutLoan =>
    intro α τ ih Γ; simp only [Ty.eraseLayout, Ty.noLifetimeFor_mutLoan, ih]
  case shrLoan =>
    intro α τ ih Γ; simp only [Ty.eraseLayout, Ty.noLifetimeFor_shrLoan, ih]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ
    simp only [Ty.eraseLayout, Ty.noLifetimeFor_resLoan, ihp, ihc, ihf]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ
    simp only [Ty.eraseLayout, Ty.noLifetimeFor_resBorrow, ihp, ihf]
  case box => intro τ ih Γ; simp only [Ty.eraseLayout, Ty.noLifetimeFor_box, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ; simp only [Ty.eraseLayout, Ty.noLifetimeFor_ifThenElse, ih₀, ih₁]
  case adt =>
    intro T αs τs ih Γ
    simp only [Ty.eraseLayout, Ty.noLifetimeFor_adt,
      List.forall_mem_map]
    exact and_congr_right' (forall₂_congr fun τ hτ => ih τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ
    simp only [Ty.eraseLayout, Ty.noLifetimeFor_cons,
      List.forall_mem_map]
    exact forall₂_congr fun υ hυ => ihυ υ hυ
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ
    have hlft : (Ty.fnPtr n C (τs.map Ty.eraseLayout) τ.eraseLayout).lifetimes =
        (Ty.fnPtr n C τs τ).lifetimes := by
      have := Ty.lifetimes_eraseLayout_eq (.fnPtr n C τs τ)
      simpa only [Ty.eraseLayout] using this
    simp only [Ty.eraseLayout]
    rw [Ty.noLifetimeFor_fnPtr, Ty.noLifetimeFor_fnPtr, hlft]
    constructor
    · rintro ⟨βs, hfr, hC, hτs, hτ⟩
      refine ⟨βs, hfr, hC, fun τ' hτ' => ?_, ?_⟩
      · exact ((ihop 0 (βs.map some)).1 τ' hτ').mp
          (by rw [Ty.eraseLayout_openLft]; exact hτs _ (List.mem_map_of_mem hτ'))
      · exact ((ihop 0 (βs.map some)).2).mp (by rw [Ty.eraseLayout_openLft]; exact hτ)
    · rintro ⟨βs, hfr, hC, hτs, hτ⟩
      refine ⟨βs, hfr, hC, fun x hx => ?_, ?_⟩
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hx
        rw [← Ty.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).1 τ₀ hτ₀).mpr (hτs τ₀ hτ₀)
      · rw [← Ty.eraseLayout_openLft]
        exact ((ihop 0 (βs.map some)).2).mpr hτ
  case variants =>
    intro T τs V _ ihV Γ
    rw [Ty.eraseLayout_variants, Ty.noLifetimeFor_variants, Ty.noLifetimeFor_variants]
    constructor
    · intro h n υs hυs υ hυ
      have := h n (υs.map Ty.eraseLayout) (by rw [Variants.lookup_map_optMap, hυs]; rfl)
        υ.eraseLayout (List.mem_map_of_mem hυ)
      exact (ihV υs (Variants.lookup_mem hυs) υ hυ).mp this
    · intro h n υs hυs υ hυ
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hυs
      obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
      exact (ihV υs₀ (Variants.lookup_mem h₀) υ₀ hυ₀).mpr (h n υs₀ h₀ υ₀ hυ₀)

/-- `Γ ⊢ valid(τ)` ignores the layout annotations. -/
theorem Ty.allValid_eraseLayout_iff :
    ∀ (τ : Ty) {Γ : LftCtx}, τ.eraseLayout.ValidLifetimes Γ ↔ τ.ValidLifetimes Γ := by
  refine Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intros; simp only [Ty.eraseLayout]
  case var => intros; simp only [Ty.eraseLayout]
  case symbolic => intros; simp only [Ty.eraseLayout]
  case bot => intros; simp only [Ty.eraseLayout, Ty.ValidLifetimes_bot]
  case tuple =>
    intro τs ih Γ
    simp only [Ty.eraseLayout, Ty.ValidLifetimes_tuple,
      List.forall_mem_map]
    exact forall₂_congr fun τ hτ => ih τ hτ
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ
    simp only [Ty.eraseLayout, Ty.ValidLifetimes_mutBorrow, ihp, ihc]
  case shrBorrow =>
    intro α τ ih Γ; simp only [Ty.eraseLayout, Ty.ValidLifetimes_shrBorrow, ih]
  case mutLoan =>
    intro α τ ih Γ; simp only [Ty.eraseLayout, Ty.ValidLifetimes_mutLoan, ih]
  case shrLoan =>
    intro α τ ih Γ; simp only [Ty.eraseLayout, Ty.ValidLifetimes_shrLoan, ih]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ
    simp only [Ty.eraseLayout, Ty.ValidLifetimes_resLoan, ihp, ihc, ihf]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ
    simp only [Ty.eraseLayout, Ty.ValidLifetimes_resBorrow, ihp, ihf]
  case box => intro τ ih Γ; simp only [Ty.eraseLayout, Ty.ValidLifetimes_box, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ; simp only [Ty.eraseLayout, Ty.ValidLifetimes_ifThenElse, ih₀, ih₁]
  case adt =>
    intro T αs τs ih Γ
    simp only [Ty.eraseLayout, Ty.ValidLifetimes_adt,
      List.forall_mem_map]
    exact and_congr_right' (forall₂_congr fun τ hτ => ih τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ
    simp only [Ty.eraseLayout, Ty.ValidLifetimes_cons,
      List.forall_mem_map]
    exact forall₂_congr fun υ hυ => ihυ υ hυ
  case fnPtr =>
    intro n C τs τ ihs ih _ Γ
    simp only [Ty.eraseLayout, Ty.ValidLifetimes_fnPtr, List.forall_mem_map, ih]
    exact and_congr_right' (and_congr_left' (forall₂_congr fun τ' hτ' => ihs τ' hτ'))
  case variants =>
    intro T τs V _ ihV Γ
    rw [Ty.eraseLayout_variants, Ty.ValidLifetimes_variants, Ty.ValidLifetimes_variants,
        Variants.forall_mem_map_optMap]
    exact forall_congr' fun υs => imp_congr_right fun hυs =>
      forall_congr' fun υ => imp_congr_right fun hυ => ihV υs hυs υ hυ

/-- `Γ ⊢ live(τ)` ignores the layout annotations. -/
theorem Ty.allLive_eraseLayout_iff :
    ∀ (τ : Ty) {Γ : LftCtx}, τ.eraseLayout.LiveLifetimes Γ ↔ τ.LiveLifetimes Γ := by
  refine Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intros; simp only [Ty.eraseLayout]
  case var => intros; simp only [Ty.eraseLayout]
  case symbolic => intros; simp only [Ty.eraseLayout]
  case bot => intros; simp only [Ty.eraseLayout, Ty.LiveLifetimes_bot]
  case tuple =>
    intro τs ih Γ
    simp only [Ty.eraseLayout, Ty.LiveLifetimes_tuple,
      List.forall_mem_map]
    exact forall₂_congr fun τ hτ => ih τ hτ
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ
    simp only [Ty.eraseLayout, Ty.LiveLifetimes_mutBorrow, ihp, ihc]
  case shrBorrow =>
    intro α τ ih Γ; simp only [Ty.eraseLayout, Ty.LiveLifetimes_shrBorrow, ih]
  case mutLoan =>
    intro α τ ih Γ; simp only [Ty.eraseLayout, Ty.LiveLifetimes_mutLoan, ih]
  case shrLoan =>
    intro α τ ih Γ; simp only [Ty.eraseLayout, Ty.LiveLifetimes_shrLoan, ih]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ
    simp only [Ty.eraseLayout, Ty.LiveLifetimes_resLoan, ihp, ihc, ihf]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ
    simp only [Ty.eraseLayout, Ty.LiveLifetimes_resBorrow, ihp, ihf]
  case box => intro τ ih Γ; simp only [Ty.eraseLayout, Ty.LiveLifetimes_box, ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ; simp only [Ty.eraseLayout, Ty.LiveLifetimes_ifThenElse, ih₀, ih₁]
  case adt =>
    intro T αs τs ih Γ
    simp only [Ty.eraseLayout, Ty.LiveLifetimes_adt,
      List.forall_mem_map]
    exact and_congr_right' (forall₂_congr fun τ hτ => ih τ hτ)
  case cons =>
    intro T n τs υs _ ihυ Γ
    simp only [Ty.eraseLayout, Ty.LiveLifetimes_cons,
      List.forall_mem_map]
    exact forall₂_congr fun υ hυ => ihυ υ hυ
  case fnPtr =>
    intro n C τs τ ihs ih _ Γ
    simp only [Ty.eraseLayout, Ty.LiveLifetimes_fnPtr, List.forall_mem_map, ih]
    exact and_congr_right' (and_congr_left' (forall₂_congr fun τ' hτ' => ihs τ' hτ'))
  case variants =>
    intro T τs V _ ihV Γ
    rw [Ty.eraseLayout_variants, Ty.LiveLifetimes_variants, Ty.LiveLifetimes_variants,
        Variants.forall_mem_map_optMap]
    exact forall_congr' fun υs => imp_congr_right fun hυs =>
      forall_congr' fun υ => imp_congr_right fun hυ => ihV υs hυs υ hυ

/-- Two fresh choices of opening lifetimes for a function pointer are exchanged
    by a permutation fixing the context and the pointer up to its layout
    annotations: the freshness only avoids `lifetimes(fn …)`, which ignores them. -/
theorem fnPtr_fresh_swap_eraseLayout {Γ : LftCtx} {n : Nat} {C : List LftVarConstraint}
    {τs : List Ty} {τ : Ty} {βs βs' : List Lifetime}
    (hfr : Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes))
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes)) :
    ∃ ρ : Equiv.Perm Lifetime, βs.map ρ = βs' ∧ Γ.substLifetimes ρ = Γ ∧
      LftVarConstraint.substLifetimes ρ C = C ∧
      (∀ τ' ∈ τs, (τ'.substLifetimes ρ).eraseLayout = τ'.eraseLayout) ∧
      (τ.substLifetimes ρ).eraseLayout = τ.eraseLayout := by
  obtain ⟨ρ, hβ, hfix⟩ := hfr.exists_perm hfr'
  obtain ⟨hC, hτs, hτ⟩ := Ty.lifetimes_fnPtr_components (n := n) (C := C) (τs := τs)
    (τ := τ)
  refine ⟨ρ, hβ, LftCtx.substLifetimes_eq_self ρ fun x hx => hfix x (Finset.mem_union_left _ hx),
    LftVarConstraint.substLifetimes_eq_self fun x hx =>
      hfix x (Finset.mem_union_right _ (hC x hx)),
    fun τ' hτ' => Ty.eraseLayout_substLifetimes_eq_self fun x hx =>
      hfix x (Finset.mem_union_right _ (hτs τ' hτ' x hx)),
    Ty.eraseLayout_substLifetimes_eq_self fun x hx =>
      hfix x (Finset.mem_union_right _ (hτ x hx))⟩

/-- `Γ ⊢ valid(fn …)` holds after opening the binder at any lifetimes valid in
    the extended context. -/
theorem Ty.ValidLifetimes.fnPtr_forall {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (h : (Ty.fnPtr n C τs τ).ValidLifetimes Γ) (βs' : List Lifetime) :
    (∀ c ∈ LftVarConstraint.open (βs'.map some) 0 C,
        LftValidV (Γ.addLives βs') c.shorter ∧ LftValidV (Γ.addLives βs') c.longer) ∧
      (∀ τ' ∈ τs, (τ'.open (βs'.map some)).ValidLifetimes (Γ.addLives βs')) ∧
      (τ.open (βs'.map some)).ValidLifetimes (Γ.addLives βs') := by
  have hP : ∀ α, LftValidV Γ α → LftValidV (Γ.addLives βs') α := by
    intro α hα
    rcases α with _ | (a | b)
    · exact LftValidV_none
    · exact LftValidV_free.mpr (LftLive.addLives_iff.mpr (Or.inl (LftValidV_free.mp hα)))
    · exact LftValidV_bound
  have hβ : ∀ β ∈ βs'.map some, LftValidV (Γ.addLives βs') (LftVar.ofOpt β) := by
    intro β hβ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
    exact LftValidV_free.mpr (LftLive.addLives_iff.mpr (Or.inr hb))
  obtain ⟨hC, hτs, hτ⟩ := Ty.ValidLifetimes_fnPtr.mp h
  refine ⟨fun c hc => ?_, fun τ' hτ' => Ty.allLifetimes_openLft hP hβ τ' (hτs τ' hτ') 0,
    Ty.allLifetimes_openLft hP hβ τ hτ 0⟩
  have hα : ∀ α, LftValidV Γ α →
      LftValidV (Γ.addLives βs') (α.bind (LftVar.open (βs'.map some) 0)) := by
    intro α hα
    rcases LftVar.bind_openLft_cases 0 (βs'.map some) α with he | ⟨β, hβm, he⟩
    · rw [he]
      exact hP α hα
    · rw [he]
      exact hβ β hβm
  simp only [LftVarConstraint.open, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  exact ⟨hα _ (hC c₀ hc₀).1, hα _ (hC c₀ hc₀).2⟩

/-- `Γ ⊢ live(fn …)` holds after opening the binder at lifetimes made live in
    the extended context. -/
theorem Ty.LiveLifetimes.fnPtr_forall {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (h : (Ty.fnPtr n C τs τ).LiveLifetimes Γ) (βs' : List Lifetime) :
    (∀ c ∈ LftVarConstraint.open (βs'.map some) 0 C,
        LftLiveOptV (Γ.addLives βs') c.shorter ∧
          LftLiveOptV (Γ.addLives βs') c.longer) ∧
      (∀ τ' ∈ τs, (τ'.open (βs'.map some)).LiveLifetimes (Γ.addLives βs')) ∧
      (τ.open (βs'.map some)).LiveLifetimes (Γ.addLives βs') := by
  have hP : ∀ α, LftLiveOptV Γ α → LftLiveOptV (Γ.addLives βs') α := by
    intro α hα
    rcases α with _ | (a | b)
    · exact absurd hα LftLiveOptV_none
    · exact LftLiveOptV_free.mpr
        (LftLive.addLives_iff.mpr (Or.inl (LftLiveOptV_free.mp hα)))
    · exact LftLiveOptV_bound
  have hβ : ∀ β ∈ βs'.map some, LftLiveOptV (Γ.addLives βs') (LftVar.ofOpt β) := by
    intro β hβ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hβ
    exact LftLiveOptV_free.mpr (LftLive.addLives_iff.mpr (Or.inr hb))
  obtain ⟨hC, hτs, hτ⟩ := Ty.LiveLifetimes_fnPtr.mp h
  refine ⟨fun c hc => ?_, fun τ' hτ' => Ty.allLifetimes_openLft hP hβ τ' (hτs τ' hτ') 0,
    Ty.allLifetimes_openLft hP hβ τ hτ 0⟩
  have hα : ∀ α, LftLiveOptV Γ α →
      LftLiveOptV (Γ.addLives βs') (α.bind (LftVar.open (βs'.map some) 0)) := by
    intro α hα
    rcases LftVar.bind_openLft_cases 0 (βs'.map some) α with he | ⟨β, hβm, he⟩
    · rw [he]
      exact hP α hα
    · rw [he]
      exact hβ β hβm
  simp only [LftVarConstraint.open, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  exact ⟨hα _ (hC c₀ hc₀).1, hα _ (hC c₀ hc₀).2⟩

/-- `no_lifetime_for(Γ, fn …)` holds at every fresh choice of opening lifetimes. -/
theorem Ty.NoLifetimeFor.fnPtr_forall {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (h : (Ty.fnPtr n C τs τ).NoLifetimeFor Γ) {βs' : List Lifetime}
    (hfr' : Fresh n βs' (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes)) :
    LftVarConstraint.AllValid (Γ.addLives βs') (LftVarConstraint.open (βs'.map some) 0 C) ∧
      (∀ τ' ∈ τs, (τ'.open (βs'.map some)).NoLifetimeFor (Γ.addLives βs')) ∧
      (τ.open (βs'.map some)).NoLifetimeFor (Γ.addLives βs') := by
  obtain ⟨βs, hfr, hC, hτs, hτ⟩ := Ty.noLifetimeFor_fnPtr.mp h
  obtain ⟨ρ, hβ, hΓ, hCρ, hτsρ, hτρ⟩ := fnPtr_fresh_swap_eraseLayout hfr hfr'
  have hopen : ∀ x : Ty, (x.substLifetimes ρ).eraseLayout = x.eraseLayout →
      (x.open (βs.map some)).NoLifetimeFor (Γ.addLives βs) →
      (x.open (βs'.map some)).NoLifetimeFor (Γ.addLives βs') := by
    intro x hx hv
    have := Ty.NoLifetimeFor.substLifetimes ρ _ hv
    rw [LftCtx.addLives_substLifetimes, Ty.substLifetimes_openBody, hΓ, hβ] at this
    rw [← Ty.noLifetimeFor_eraseLayout_iff] at this ⊢
    rwa [Ty.eraseLayout_openBody_congr _ hx] at this
  refine ⟨?_, fun τ' hτ' => hopen τ' (hτsρ τ' hτ') (hτs τ' hτ'), hopen τ hτρ hτ⟩
  have := LftVarConstraint.forall_substLifetimes ρ
    (fun _ h => (LftValid.substLifetimes_iff ρ).mpr h) hC
  rwa [fnPtr_fresh_swap_constraints hβ hCρ, LftCtx.addLives_substLifetimes, hΓ, hβ] at this


end BorrowCheck.BC

end
