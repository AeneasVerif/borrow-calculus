/-
  BorrowCheck.BC.Proofs.ExtRename — renaming the lifetimes of an extended subtyping or
  extended forgettability derivation along a permutation (equivariance), in any extended
  lifetime context: the bindable and consumed lifetimes, the enclosing shared-loan set and the
  lifetime of a `shared-exists` mode are renamed with the types. The counterpart of
  `subtypeMBlock_substLifetimes` for `ExtSubtype` / `ExtSubtypeV` / `ExtForgettable`.
  Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.BC.Proofs.SubtypingRename

@[expose] public section

namespace BorrowCheck.BC

/-! ### Renaming extended contexts and modes -/

/-- `σ(Γ)`: an extended lifetime context renamed along `σ`. Proof-only. -/
def ExtLftCtx.substLifetimes (σ : Lifetime → Lifetime) (Γ : ExtLftCtx) : ExtLftCtx :=
  ⟨LftCtx.substLifetimes σ Γ.ctx, Γ.exists.image σ, Γ.consumed.image σ⟩

/-- `σ(m)`: the renaming of the lifetime of a `shared-exists` mode. Proof-only. -/
def ExtSubtypeMode.substLifetimes (σ : Lifetime → Lifetime) :
    ExtSubtypeMode → ExtSubtypeMode
  | .sharedExists ρ => .sharedExists (ρ.map σ)
  | .regular => .regular
  | .fnptr => .fnptr
  | .sharedStrict => .sharedStrict

section perm

variable (ρ : Equiv.Perm Lifetime)

@[simp] theorem ExtLftCtx.substLifetimes_ctx (Γ : ExtLftCtx) :
    (Γ.substLifetimes ρ).ctx = LftCtx.substLifetimes ρ Γ.ctx := rfl

@[simp] theorem ExtLftCtx.substLifetimes_exists (Γ : ExtLftCtx) :
    (Γ.substLifetimes ρ).exists = Γ.exists.image ρ := rfl

@[simp] theorem ExtLftCtx.substLifetimes_consumed (Γ : ExtLftCtx) :
    (Γ.substLifetimes ρ).consumed = Γ.consumed.image ρ := rfl

theorem ExtLftCtx.substLifetimes_forbidden (Γ : ExtLftCtx) :
    (Γ.substLifetimes ρ).forbidden = Γ.forbidden.image ρ := by
  simp only [ExtLftCtx.forbidden, ExtLftCtx.substLifetimes, Finset.image_union]

theorem ExtLftCtx.substLifetimes_seal (Γ : ExtLftCtx) :
    Γ.seal.substLifetimes ρ = (Γ.substLifetimes ρ).seal := by
  simp only [ExtLftCtx.seal, ExtLftCtx.substLifetimes, ExtLftCtx.forbidden, Finset.image_union,
    Finset.image_empty]

theorem ExtLftCtx.substLifetimes_withExists (Γ : ExtLftCtx) (X : Finset Lifetime) :
    (Γ.withExists X).substLifetimes ρ = (Γ.substLifetimes ρ).withExists (X.image ρ) := rfl

theorem ExtLftCtx.substLifetimes_restrict (Γ : ExtLftCtx) (α : Option Lifetime) :
    (Γ.restrict α).substLifetimes ρ = (Γ.substLifetimes ρ).restrict (α.map ρ) := by
  classical
  have hle : ∀ γ : Lifetime, LftLe (LftCtx.substLifetimes ρ Γ.ctx) (α.map ρ) (some (ρ γ)) ↔
      LftLe Γ.ctx α (some γ) := fun γ => LftLe.substLifetimes_iff ρ (a := α) (b := some γ)
  simp only [ExtLftCtx.restrict, ExtLftCtx.substLifetimes, ExtLftCtx.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hp⟩, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ρ hy, (hle y).mpr hp⟩
    · intro h
      obtain ⟨hmem, hq⟩ := Finset.mem_filter.mp h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨y, ⟨hy, (hle y).mp hq⟩, rfl⟩
  · ext x
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨y, hy | ⟨hy, hp⟩, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem ρ hy, fun h => hp ((hle y).mp h)⟩)
    · rintro (⟨y, hy, rfl⟩ | h)
      · exact ⟨y, Or.inl hy, rfl⟩
      · obtain ⟨hmem, hq⟩ := Finset.mem_filter.mp h
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
        exact ⟨y, Or.inr ⟨hy, fun h => hq ((hle y).mpr h)⟩, rfl⟩

theorem ExtLftCtx.substLifetimes_kill (Γ : ExtLftCtx) (α : Option Lifetime) :
    (Γ.kill α).substLifetimes ρ = (Γ.substLifetimes ρ).kill (α.map ρ) := by
  simp only [ExtLftCtx.kill, ExtLftCtx.substLifetimes, ← LftCtx.kill_substLifetimes,
    LftCtx.substLifetimes_live', Finset.image_inter _ _ ρ.injective]

theorem LftOptConstraint.substLifetimes_leEach (α : Option Lifetime) (γs : List Lifetime) :
    LftOptConstraint.substLifetimes ρ (LftOptConstraint.leEach α γs) =
      LftOptConstraint.leEach (α.map ρ) (γs.map ρ) := by
  simp only [LftOptConstraint.substLifetimes, LftOptConstraint.leEach, List.map_map,
    Function.comp_def, Option.map_some]

theorem ExtLftCtx.substLifetimes_extendC (Γ : ExtLftCtx) (C : List LftOptConstraint) :
    (Γ.extendC C).substLifetimes ρ =
      (Γ.substLifetimes ρ).extendC (LftOptConstraint.substLifetimes ρ C) := by
  have hext := LftCtx.extend_substLifetimes ρ Γ.ctx [] C
  rw [List.map_nil] at hext
  simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.substLifetimes, ← hext,
    LftCtx.substLifetimes_live', Finset.image_inter _ _ ρ.injective]

theorem ExtLftCtx.substLifetimes_extend (Γ : ExtLftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) :
    (Γ.extend βs C).substLifetimes ρ =
      (Γ.substLifetimes ρ).extend (βs.map ρ) (LftOptConstraint.substLifetimes ρ C) := by
  have hext := LftCtx.extend_substLifetimes ρ Γ.ctx βs C
  simp only [ExtLftCtx.extend, ExtLftCtx.substLifetimes, ← hext,
    LftCtx.substLifetimes_live', Finset.image_inter _ _ ρ.injective]

theorem ExtLftCtx.substLifetimes_freshBelow (Γ : ExtLftCtx) (γ : Lifetime) :
    (Γ.freshBelow γ).substLifetimes ρ = (Γ.substLifetimes ρ).freshBelow (ρ γ) := by
  simp only [ExtLftCtx.freshBelow, ExtLftCtx.substLifetimes,
    LftCtx.freshBelow_substLifetimesR]

theorem Lifetime.not_mem_image_perm {x : Lifetime} {S : Finset Lifetime} (h : x ∉ S) :
    ρ x ∉ S.image ρ := by
  intro hx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
  exact h (ρ.injective hyx ▸ hy)

theorem Lifetime.toFinset_map_perm (γs : List Lifetime) :
    (γs.map ρ).toFinset = γs.toFinset.image ρ := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

theorem ExtLftCtx.substLifetimes_lifetimes (Γ : ExtLftCtx) :
    (Γ.substLifetimes ρ).lifetimes = Γ.lifetimes.image ρ := by
  simp only [ExtLftCtx.lifetimes, ExtLftCtx.substLifetimes, LftCtx.lifetimes_substLifetimes,
    Finset.image_union]

theorem ExtLftCtx.NotForbidden.substLifetimes {Γ : ExtLftCtx} {α : Option Lifetime}
    (h : Γ.NotForbidden α) : (Γ.substLifetimes ρ).NotForbidden (α.map ρ) := by
  intro a ha
  rcases α with _ | α
  · cases ha
  · cases ha
    rw [ExtLftCtx.substLifetimes_forbidden]
    intro hmem
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
    exact h α rfl (ρ.injective hyx ▸ hy)

theorem ExtLftCtx.NoForbidden.substLifetimes {Γ : ExtLftCtx} {τ : Value}
    (h : Γ.NoForbidden τ) : (Γ.substLifetimes ρ).NoForbidden (τ.substLifetimes ρ) := by
  unfold ExtLftCtx.NoForbidden at h ⊢
  rw [Value.lifetimes_substLifetimes, ExtLftCtx.substLifetimes_forbidden,
    ← Finset.image_inter _ _ ρ.injective, h, Finset.image_empty]

theorem ExtLftCtx.Split.substLifetimes {Γ : ExtLftCtx} {Γs : List ExtLftCtx}
    (h : Γ.Split Γs) :
    (Γ.substLifetimes ρ).Split (Γs.map (ExtLftCtx.substLifetimes ρ)) := by
  obtain ⟨hctx, hsub, hdisj, hcons⟩ := h
  refine ⟨fun k => ?_, ?_, fun k j hkj => ?_, fun k => ?_⟩
  · have hk : k.1 < Γs.length := by simpa using k.2
    have := hctx ⟨k.1, hk⟩
    simp only [Fin.getElem_fin, List.getElem_map, ExtLftCtx.substLifetimes_ctx] at this ⊢
    rw [this]
  · intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.getElem_fin,
      List.getElem_map, ExtLftCtx.substLifetimes_exists, Finset.mem_image] at hx
    obtain ⟨k, y, hy, rfl⟩ := hx
    have hk : k.1 < Γs.length := by simpa using k.2
    refine Finset.mem_image_of_mem ρ (hsub ?_)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.getElem_fin]
    exact ⟨⟨k.1, hk⟩, hy⟩
  · have hk : k.1 < Γs.length := by simpa using k.2
    have hj : j.1 < Γs.length := by simpa using j.2
    have hne : (⟨k.1, hk⟩ : Fin Γs.length) ≠ ⟨j.1, hj⟩ := fun h =>
      hkj (Fin.ext (by simpa using congrArg Fin.val h))
    have := hdisj ⟨k.1, hk⟩ ⟨j.1, hj⟩ hne
    simp only [Fin.getElem_fin, List.getElem_map, ExtLftCtx.substLifetimes_exists] at this ⊢
    rw [← Finset.image_inter _ _ ρ.injective, this, Finset.image_empty]
  · have hk : k.1 < Γs.length := by simpa using k.2
    have := hcons ⟨k.1, hk⟩
    simp only [Fin.getElem_fin, List.getElem_map, ExtLftCtx.substLifetimes_consumed,
      ExtLftCtx.substLifetimes_exists] at this ⊢
    rw [this, Finset.image_union, Finset.image_sdiff _ _ ρ.injective]

/-- The filter `filter_{Γ,μ}(Α)` commutes with a permutation of the lifetimes. -/
theorem LftSet.filterLe_image_perm {Γ : LftCtx} {μ : Option Lifetime} {Α : LftSet} :
    (LftSet.filterLe Γ μ Α).image (Option.map ρ) =
      LftSet.filterLe (LftCtx.substLifetimes ρ Γ) (μ.map ρ) (Α.image (Option.map ρ)) := by
  refine Finset.Subset.antisymm (LftSet.filterLe_image_subset ρ) ?_
  have h := LftSet.filterLe_image_subset (⇑ρ.symm) (Γ := LftCtx.substLifetimes ρ Γ)
    (μ := μ.map ρ) (Α := Α.image (Option.map ρ))
  have hΓ : LftCtx.substLifetimes (⇑ρ.symm) (LftCtx.substLifetimes ρ Γ) = Γ :=
    LftCtx.substLifetimes_symm ρ Γ
  have hμ : (μ.map ρ).map ρ.symm = μ := by simp [Option.map_map]
  have hΑ : (Α.image (Option.map ρ)).image (Option.map ρ.symm) = Α := by
    rw [Finset.image_image]
    convert Finset.image_id (s := Α) using 2
    funext a
    simp [Option.map_map]
  rw [hΓ, hμ, hΑ] at h
  intro x hx
  have hx' := h (Finset.mem_image_of_mem (Option.map ρ.symm) hx)
  have := Finset.mem_image_of_mem (Option.map ρ) hx'
  simpa [Option.map_map] using this

theorem ExtAdtLftForgettable.substLifetimes {D : DeclCtx} {Γ : ExtLftCtx} {T : String}
    {αs : List (Option Lifetime)} (h : ExtAdtLftForgettable D Γ T αs) :
    ExtAdtLftForgettable D (Γ.substLifetimes ρ) T (αs.map (Option.map ρ)) := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, hnf, hcons⟩ := h
  refine ⟨T_d, hd, αs'.map (Option.map ρ), by simpa only [List.length_map] using hlen,
    fun i hi => ?_, fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map, ExtLftCtx.substLifetimes_ctx] using
      LftComp.substLifetimesR ρ (hcomp i hi)
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using (hnf i hi).substLifetimes ρ
  · simpa only [← TypeDecl.lftArg_map (f := Option.map ρ) rfl,
      ExtLftCtx.substLifetimes_ctx] using
      LftLe.substLifetimesR ρ (hcons c hc)

@[simp] theorem ExtSubtypeMode.substLifetimes_strict (m : ExtSubtypeMode) :
    (m.strict).substLifetimes ρ = (m.substLifetimes ρ).strict := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists r => rfl

@[simp] theorem ExtSubtypeMode.substLifetimes_regular :
    ExtSubtypeMode.regular.substLifetimes ρ = .regular := rfl

@[simp] theorem ExtSubtypeMode.substLifetimes_fnptr :
    ExtSubtypeMode.fnptr.substLifetimes ρ = .fnptr := rfl

@[simp] theorem ExtSubtypeMode.substLifetimes_sharedStrict :
    ExtSubtypeMode.sharedStrict.substLifetimes ρ = .sharedStrict := rfl

theorem ExtSubtypeMode.substLifetimes_eq_fnptr {m : ExtSubtypeMode} :
    m.substLifetimes ρ = .fnptr ↔ m = .fnptr := by
  cases m with
  | regular => simp [ExtSubtypeMode.substLifetimes]
  | fnptr => simp [ExtSubtypeMode.substLifetimes]
  | sharedStrict => simp [ExtSubtypeMode.substLifetimes]
  | sharedExists r => simp [ExtSubtypeMode.substLifetimes]

theorem ExtSubtypeMode.substLifetimes_share (m : ExtSubtypeMode) (β : Option Lifetime) :
    (m.share β).substLifetimes ρ = (m.substLifetimes ρ).share (β.map ρ) := by
  unfold ExtSubtypeMode.share
  by_cases hm : m = .fnptr
  · subst hm
    rfl
  · rw [if_neg hm, if_neg (fun h => hm ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp h))]
    rfl

theorem ExtSubtypeMode.substLifetimes_cross (Γ : LftCtx) (m : ExtSubtypeMode)
    (β : Option Lifetime) :
    (ExtSubtypeMode.cross Γ m β).substLifetimes ρ =
      ExtSubtypeMode.cross (LftCtx.substLifetimes ρ Γ) (m.substLifetimes ρ) (β.map ρ) := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists r =>
      by_cases h₁ : LftLe Γ r β
      · simp only [ExtSubtypeMode.cross, LftLe.substLifetimes_iff, h₁, if_true,
          ExtSubtypeMode.substLifetimes]
      · by_cases h₂ : LftLe Γ β r
        · simp only [ExtSubtypeMode.cross, LftLe.substLifetimes_iff, h₁, h₂, if_true,
            if_false, ExtSubtypeMode.substLifetimes]
        · simp only [ExtSubtypeMode.cross, LftLe.substLifetimes_iff, h₁, h₂, if_false,
            ExtSubtypeMode.substLifetimes]

theorem TypeDecl.extAdtMode_substLifetimes (T_d : TypeDecl) (j : Nat) (m : ExtSubtypeMode) :
    (T_d.extAdtMode j m).substLifetimes ρ = T_d.extAdtMode j (m.substLifetimes ρ) := by
  unfold TypeDecl.extAdtMode
  split
  · rfl
  · rfl

theorem ExtSubtypeMode.IsShared.substLifetimes {m : ExtSubtypeMode} (h : m.IsShared) :
    (m.substLifetimes ρ).IsShared := by
  rcases h with rfl | ⟨r, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨r.map ρ, rfl⟩

theorem TypeDecl.existsArgs_substLifetimes (T_d : TypeDecl) (n : Nat) (r : Option Lifetime) :
    (T_d.existsArgs n r).map (Option.map ρ) = T_d.existsArgs n (r.map ρ) := by
  simp only [TypeDecl.existsArgs, List.map_replicate]

/-! ### Equivariance -/

/-- **Renaming the lifetimes of extended subtyping and extended forgettability along a
    permutation** (equivariance): the contexts (lifetime context, bindable and consumed
    lifetimes), the enclosing shared-loan set, the innermost forgotten borrow, the mode and the
    types are renamed together. -/
theorem ExtSubtype.substLifetimes {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'),
      ExtSubtype D Δ (Γ.substLifetimes ρ) (Α.image (Option.map ρ)) (m.substLifetimes ρ)
        (τ.substLifetimes ρ) (τ'.substLifetimes ρ)) ∧
    (∀ {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ Γ μ Α inside τ),
      ExtForgettable D Δ (Γ.substLifetimes ρ) (μ.map ρ) (Α.image (Option.map ρ)) inside
        (τ.substLifetimes ρ)) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => ExtSubtype D Δ (Γ.substLifetimes ρ) (Α.image (Option.map ρ))
        (m.substLifetimes ρ) (τ.substLifetimes ρ) (τ'.substLifetimes ρ))
      (fun Γ m p τ τ' _ => ExtSubtypeV D Δ (Γ.substLifetimes ρ) (m.substLifetimes ρ) p
        (τ.substLifetimes ρ) (τ'.substLifetimes ρ))
      (fun Γ μ Α inside τ _ => ExtForgettable D Δ (Γ.substLifetimes ρ) (μ.map ρ)
        (Α.image (Option.map ρ)) inside (τ.substLifetimes ρ))
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse,
    @ExtForgettable.recAll D Δ
      (fun Γ Α m τ τ' _ => ExtSubtype D Δ (Γ.substLifetimes ρ) (Α.image (Option.map ρ))
        (m.substLifetimes ρ) (τ.substLifetimes ρ) (τ'.substLifetimes ρ))
      (fun Γ m p τ τ' _ => ExtSubtypeV D Δ (Γ.substLifetimes ρ) (m.substLifetimes ρ) p
        (τ.substLifetimes ρ) (τ'.substLifetimes ρ))
      (fun Γ μ Α inside τ _ => ExtForgettable D Δ (Γ.substLifetimes ρ) (μ.map ρ)
        (Α.image (Option.map ρ)) inside (τ.substLifetimes ρ))
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf
    subst he₀ he₁
    exact .refl rfl rfl (hnf.substLifetimes ρ)
  case literalValue =>
    intro _ _ _ _ _ lit he₀ he₁
    subst he₀ he₁
    simpa [Value.substLifetimes, Literal.Val.toType] using
      (ExtSubtype.literalValue (D := D) (Δ := Δ) (Γ := _) (Α := _) (m := _) (lit := lit) rfl rfl)
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁
    rw [ExtLftCtx.substLifetimes_seal] at ih₀ ih₁
    exact .transRule ih₀ ih₁
  case mutBorrow =>
    intro _ _ _ _ _ α _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_seal, Finset.image_empty,
      ExtSubtypeMode.substLifetimes_strict] at ihp
    rw [LftSet.filterLe_image_perm, ExtSubtypeMode.substLifetimes_strict] at ihc
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (LftLe.substLifetimesR ρ hge)
      ⟨hnf.1.substLifetimes ρ, hnf.2.substLifetimes ρ⟩ ihp ihc
  case shrBorrow =>
    intro _ _ _ _ _ _ β _ _ he₀ he₁ hge hnf _ ih
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_seal, Finset.image_empty,
      ExtSubtypeMode.substLifetimes_share] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (LftLe.substLifetimesR ρ hge)
      ⟨hnf.1.substLifetimes ρ, hnf.2.substLifetimes ρ⟩ ih
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_seal, ExtSubtypeMode.substLifetimes_strict] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (LftLe.substLifetimesR ρ hle)
      ⟨hnf.1.substLifetimes ρ, hnf.2.substLifetimes ρ⟩ ih
  case resBorrow =>
    intro _ _ _ _ _ _ _ β _ _ _ _ _ he₀ he₁ hle hge hnf _ _ ihp ihf
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_seal, LftSet.filterLe_image_perm,
      ExtSubtypeMode.substLifetimes_strict] at ihp
    rw [ExtLftCtx.substLifetimes_seal, Finset.image_empty,
      ExtSubtypeMode.substLifetimes_strict] at ihf
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (LftLe.substLifetimesR ρ hle) (LftLe.substLifetimesR ρ hge)
      ⟨hnf.1.substLifetimes ρ, hnf.2.1.substLifetimes ρ, hnf.2.2.1.substLifetimes ρ,
        hnf.2.2.2.substLifetimes ρ⟩ ihp ihf
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl
      (fun h => hne ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp h))
      (LftDead.substLifetimesR ρ hdead) (hnf.substLifetimes ρ)
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl ⟨hnf.1.substLifetimes ρ, hnf.2.substLifetimes ρ⟩
  case resLoan =>
    intro _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf _ _ _ ihp ihc ihf
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_seal, Finset.image_empty,
      ExtSubtypeMode.substLifetimes_strict] at ihp
    rw [LftSet.filterLe_image_perm, ExtSubtypeMode.substLifetimes_strict] at ihc
    rw [ExtLftCtx.substLifetimes_seal, ExtSubtypeMode.substLifetimes_strict] at ihf
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoan rfl rfl (LftLe.substLifetimesR ρ hge) (LftLe.substLifetimesR ρ hle)
      ⟨hnf.1.substLifetimes ρ, hnf.2.1.substLifetimes ρ, hnf.2.2.1.substLifetimes ρ,
        hnf.2.2.2.substLifetimes ρ⟩ ihp ihc ihf
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hle hnf hcf _ _ ihF ihf
    subst he₀ he₁
    rw [Finset.image_empty] at ihF
    rw [ExtLftCtx.substLifetimes_seal, ExtSubtypeMode.substLifetimes_strict] at ihf
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at ihF ⊢
    exact .resLoanActivate rfl rfl
      (fun h => hne ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp h))
      (LftDead.substLifetimesR ρ hdead) (LftLe.substLifetimesR ρ hle)
      ⟨hnf.1.substLifetimes ρ, hnf.2.substLifetimes ρ⟩ (Compat.substLifetimes ρ hcf) ihF ihf
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl
      (fun h => hne ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp h))
      (LftDead.substLifetimesR ρ hdead) (hnf.substLifetimes ρ) (hnfp.substLifetimes ρ)
      (hnfc.substLifetimes ρ) (Compat.substLifetimes ρ hpc) (Compat.substLifetimes ρ hcf)
  case shrLoan =>
    intro _ _ _ _ _ α _ _ _ he₀ he₁ hle hnf _ ih
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_restrict, Finset.image_insert] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (LftLe.substLifetimesR ρ hle)
      ⟨hnf.1.substLifetimes ρ, hnf.2.substLifetimes ρ⟩ ih
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hβ hle hnf _ ih
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_restrict] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoanSubsumed rfl rfl
      (fun h => hne ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp h))
      (Finset.mem_image_of_mem (Option.map ρ) hβ) (LftLe.substLifetimesR ρ hle)
      ⟨hnf.1.substLifetimes ρ, hnf.2.substLifetimes ρ⟩ ih
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih
    subst he₀ he₁
    simp only [Value.substLifetimes]
    exact .box rfl rfl ih
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc hfn ihF
    subst he₀ he₁
    simp only [Value.substLifetimes]
    refine .bot rfl rfl ihF (Compat.substLifetimes ρ hc) fun hm => ?_
    obtain ⟨τ'', rfl⟩ := hfn ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp hm)
    exact ⟨τ''.substLifetimes ρ, by simp only [Value.substLifetimes]⟩
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih
    subst he₀ he₁
    rw [ExtSubtypeMode.substLifetimes_strict] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl
      (fun h => hne ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp h))
      (LftDead.substLifetimesR ρ hdead) ih
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_restrict] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoanDeadLeft rfl rfl
      (fun h => hne ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp h))
      (LftDead.substLifetimesR ρ hdead) ih
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hnf _ _ ihs ihF
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_kill, ExtLftCtx.substLifetimes_seal,
      ExtSubtypeMode.substLifetimes_strict] at ihs
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanRight rfl rfl
      (fun h => hne ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp h))
      (hnf.substLifetimes ρ) ihs ihF
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_seal, ExtSubtypeMode.substLifetimes_strict] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoanSame rfl rfl (hnf.substLifetimes ρ) ih
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_restrict, Finset.image_insert] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl (hnf.substLifetimes ρ) ih
  case tuple =>
    intro _ _ _ _ _ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih
    subst he₀ he₁
    simp only [Value.substLifetimes]
    refine .tuple rfl rfl (by simpa using hlen) (hsplit.substLifetimes ρ)
      (by simpa using hlenΓ) (fun i hi => ?_)
    have hi' : i < τs.length := by simpa using hi
    have h := ih i hi'
    simpa only [List.getElem_map] using h
  case adt =>
    intro _ _ _ _ _ _ _ αs _ τs _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
      (fun i hi => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have hi' : i < αs.length := by simpa using hi
      simpa only [List.getElem_map, ExtLftCtx.substLifetimes_ctx] using
        LftComp.substLifetimesR ρ (hcomp i hi')
    · have hi' : i < αs.length := by simpa using hi
      simpa only [List.getElem_map] using
        And.intro ((hnfα i hi').1.substLifetimes ρ) ((hnfα i hi').2.substLifetimes ρ)
    · have hj' : j < τs.length := by simpa using hj
      simpa only [List.getElem_map] using
        And.intro ((hnfτ j hj').1.substLifetimes ρ) ((hnfτ j hj').2.substLifetimes ρ)
    · have hj' : j < τs.length := by simpa using hj
      have h := ih j hj'
      rw [ExtLftCtx.substLifetimes_seal, TypeDecl.extAdtMode_substLifetimes,
        ExtSubtypeMode.substLifetimes_strict] at h
      simpa only [List.getElem_map] using h
  case cons =>
    intro _ _ _ _ _ _ _ _ _ υs _ _ he₀ he₁ hlenτ hcompat hlenυ hsplit hlenΓ _ ih
    subst he₀ he₁
    simp only [Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
      (hsplit.substLifetimes ρ) (by simpa using hlenΓ) (fun k hk => ?_)
    · have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using Compat.substLifetimes ρ (hcompat j hj')
    · have hk' : k < υs.length := by simpa using hk
      have h := ih k hk'
      simpa only [List.getElem_map] using h
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ υs τf γs _ he₀ he₁ hd hlenα hlenτ hcompat hn hlenγ hγ hnd hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    have hsplit' := hsplit.substLifetimes ρ
    rw [ExtLftCtx.substLifetimes_withExists, Finset.image_sdiff _ _ ρ.injective,
      ← Lifetime.toFinset_map_perm] at hsplit'
    refine .consAdt (τf := τf.map (Value.substLifetimes ρ)) rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun j hj => ?_)
      hn (by simpa using hlenγ) ?_ (hnd.map ρ.injective) (fun i hi => ?_) (fun j hj => ?_)
      ?_ (by simpa using hlenυ) hsplit' (by simpa using hlenΓ) (fun k hk hk' => ?_)
    · have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using Compat.substLifetimes ρ (hcompat j hj')
    · rw [Lifetime.toFinset_map_perm]
      exact Finset.image_subset_image hγ
    · have hi' := hi
      simp only [List.length_map] at hi'
      simpa only [List.getElem_map] using (hnfα i hi').substLifetimes ρ
    · have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using (hnfτ j hj').substLifetimes ρ
    · have := TypeDecl.fieldTypes_substLifetimes (σ := ρ) hf
      simpa only [List.map_map, Function.comp_def, Option.map_some] using this
    · have hk₁ : k < υs.length := by simpa using hk
      have hk₂ := hk'
      simp only [List.length_map] at hk₂
      have h := ih k hk₁ hk₂
      simpa only [List.getElem_map] using h
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ υs τf γs _ he₀ he₁ hd hlenα hone hlenτ hcompat hlenγ hγ hnd hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    have hsplit' := hsplit.substLifetimes ρ
    rw [ExtLftCtx.substLifetimes_withExists, Finset.image_sdiff _ _ ρ.injective,
      ← Lifetime.toFinset_map_perm] at hsplit'
    refine .adtStruct (τf := τf.map (Value.substLifetimes ρ)) rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
      (fun j hj => ?_) (by simpa using hlenγ) ?_ (hnd.map ρ.injective) (fun i hi => ?_)
      (fun j hj => ?_) ?_ (by simpa using hlenυ) hsplit' (by simpa using hlenΓ)
      (fun k hk hk' => ?_)
    · have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using Compat.substLifetimes ρ (hcompat j hj')
    · rw [Lifetime.toFinset_map_perm]
      exact Finset.image_subset_image hγ
    · have hi' := hi
      simp only [List.length_map] at hi'
      simpa only [List.getElem_map] using (hnfα i hi').substLifetimes ρ
    · have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using (hnfτ j hj').substLifetimes ρ
    · have := TypeDecl.fieldTypes_substLifetimes (σ := ρ) hf
      simpa only [List.map_map, Function.comp_def, Option.map_some] using this
    · have hk₁ : k < υs.length := by simpa using hk
      have hk₂ := hk'
      simp only [List.length_map] at hk₂
      have h := ih k hk₁ hk₂
      simpa only [List.getElem_map] using h
  case fnPtr =>
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ δ _ _ _ C' τs _ _ _ βs ιs hnf hnf' hγ hΓ' hv hv' hlen hfr
      hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat _ _ ihargs ihret
    subst hΓ' hΓ'' hΓ'''
    unfold Value.replaceDead at hv hv'
    have hv₀ := Value.substLifetimes_mapOpt_substDead ρ Γ.ctx γ τ_fn
    have hv₁ := Value.substLifetimes_mapOpt_substDead ρ Γ.ctx γ τ'_fn
    rw [hv, Value.substLifetimes_fnPtr] at hv₀
    rw [hv', Value.substLifetimes_fnPtr] at hv₁
    have e₁ : (Γ.seal.freshBelow γ).substLifetimes ρ =
        (Γ.substLifetimes ρ).seal.freshBelow (ρ γ) := by
      rw [ExtLftCtx.substLifetimes_freshBelow, ExtLftCtx.substLifetimes_seal]
    have e₂ : ((Γ.seal.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) C')).substLifetimes ρ =
        ((Γ.substLifetimes ρ).seal.freshBelow (ρ γ)).extend (βs.map ρ)
          (LftVarConstraint.openFree ((βs.map ρ).map some)
            (LftVarConstraint.substLifetimes ρ C')) := by
      rw [ExtLftCtx.substLifetimes_extend, LftVarConstraint.substLifetimes_openFree, e₁]
    have e₃ : (((Γ.seal.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).substLifetimes ρ =
        (((Γ.substLifetimes ρ).seal.freshBelow (ρ γ)).extend (βs.map ρ)
          (LftVarConstraint.openFree ((βs.map ρ).map some)
            (LftVarConstraint.substLifetimes ρ C'))).freshBelow (ρ δ) := by
      rw [ExtLftCtx.substLifetimes_freshBelow, e₂]
    have hγ' : ρ γ ∉ (Γ.substLifetimes ρ).lifetimes ∪ (τ_fn.substLifetimes ρ).allLifetimes ∪
        (τ'_fn.substLifetimes ρ).allLifetimes := by
      rw [ExtLftCtx.substLifetimes_lifetimes, Value.allLifetimes_substLifetimes,
        Value.allLifetimes_substLifetimes, ← Finset.image_union, ← Finset.image_union]
      exact Lifetime.not_mem_image_perm ρ hγ
    have hfr' := Fresh.substLifetimes ρ hfr
    rw [Finset.image_union, Finset.image_union, ← ExtLftCtx.substLifetimes_lifetimes, e₁,
      ← Value.allLifetimes_substLifetimes, ← Value.allLifetimes_substLifetimes] at hfr'
    have hδ' := Lifetime.not_mem_image_perm ρ hδ
    rw [Finset.image_union, Finset.image_union, ← ExtLftCtx.substLifetimes_lifetimes, e₂,
      ← Value.allLifetimes_substLifetimes, ← Value.allLifetimes_substLifetimes] at hδ'
    refine .fnPtr (ιs := ιs.map ρ) (hnf.substLifetimes ρ) (hnf'.substLifetimes ρ) hγ' rfl
      hv₀.symm hv₁.symm (by simpa only [List.length_map] using hlen) hfr' ?_ rfl hδ' rfl
      (by simpa only [List.length_map] using hιlen) ?_ ?_ ?_ ?_ ?_
    · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
      exact hC'
    · intro ι hι
      obtain ⟨ι₀, hι₀, rfl⟩ := List.mem_map.mp hι
      rw [← e₃]
      exact LftLive.substLifetimesR ρ (hιlive ι₀ hι₀)
    · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
      exact hC
    · intro c hc
      rw [← LftVarConstraint.substLifetimes_openFree] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
      rw [← e₃]
      exact LftLe.substLifetimesR ρ (hsat c₀ hc₀)
    · intro k hk
      have hk' := hk
      simp only [List.length_map] at hk'
      have ih := ihargs k hk'
      rw [e₃, Value.substLifetimes_openBody, Value.substLifetimes_openBody,
        Finset.image_empty, ExtSubtypeMode.substLifetimes_fnptr] at ih
      simpa only [List.getElem_map] using ih
    · have ih := ihret
      rw [e₃, Value.substLifetimes_openBody, Value.substLifetimes_openBody,
        Finset.image_empty, ExtSubtypeMode.substLifetimes_fnptr] at ih
      exact ih
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne
    subst he₀ he₁
    simp only [Value.substLifetimes]
    exact .symbolicElim rfl rfl (fun h => hne ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp h))
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih
    subst he₀ he₁
    simp only [Value.substLifetimes] at ih ⊢
    exact .symbolicSubtype rfl rfl
      (fun h => hne ((ExtSubtypeMode.substLifetimes_eq_fnptr ρ).mp h)) ih
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁
    subst he₀ he₁
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl rfl ih₀ ih₁
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh _ ih
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_restrict] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedShrLoanLeft rfl rfl (hsh.substLifetimes ρ) ih
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hc
    subst he₀ he₁
    simp only [Value.substLifetimes]
    exact .sharedBot rfl rfl (hsh.substLifetimes ρ) (Compat.substLifetimes ρ hc)
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh hnf _ ih
    subst he₀ he₁
    rw [ExtLftCtx.substLifetimes_kill, ExtLftCtx.substLifetimes_seal,
      ExtSubtypeMode.substLifetimes_sharedStrict] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedMutLoanRight rfl rfl (hsh.substLifetimes ρ) (hnf.substLifetimes ρ) ih
  case sharedResLoan =>
    intro _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle hnf hp _ _ ihc ihf
    subst he₀ he₁
    rw [LftSet.filterLe_image_perm, ExtSubtypeMode.substLifetimes_sharedStrict] at ihc
    rw [ExtLftCtx.substLifetimes_seal, ExtSubtypeMode.substLifetimes_sharedStrict] at ihf
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedResLoan rfl rfl (hsh.substLifetimes ρ) (LftLe.substLifetimesR ρ hge)
      (LftLe.substLifetimesR ρ hle)
      ⟨hnf.1.substLifetimes ρ, hnf.2.1.substLifetimes ρ, hnf.2.2.1.substLifetimes ρ,
        hnf.2.2.2.substLifetimes ρ⟩ (Compat.substLifetimes ρ hp) ihc ihf
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf
    subst he₀ he₁
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedResLoanActivate rfl rfl (hsh.substLifetimes ρ) (LftDead.substLifetimesR ρ hdead)
      (hnf.substLifetimes ρ) (Compat.substLifetimes ρ hpc) (Compat.substLifetimes ρ hcf)
  case mutBorrowExists =>
    intro _ _ _ _ _ _ α β _ _ _ _ he₀ he₁ hm hge hnf hp _ ihc
    subst he₀ he₁ hm
    rw [LftSet.filterLe_image_perm, ExtSubtypeMode.substLifetimes_cross] at ihc
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrowExists rfl rfl rfl (LftLe.substLifetimesR ρ hge)
      ⟨hnf.1.substLifetimes ρ, hnf.2.substLifetimes ρ⟩ (Compat.substLifetimes ρ hp) ihc
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hm hle hnf _ ih
    subst he₀ he₁ hm
    rw [ExtLftCtx.substLifetimes_seal, ExtSubtypeMode.substLifetimes_sharedStrict] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedMutLoanExists rfl rfl rfl (LftLe.substLifetimesR ρ hle)
      ⟨hnf.1.substLifetimes ρ, hnf.2.1.substLifetimes ρ, hnf.2.2.substLifetimes ρ⟩ ih
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ α α' _ _ _ _ _ _ _ _ he₀ he₁ hm hge hle hnf hp _ _ ihc ihf
    subst he₀ he₁ hm
    rw [LftSet.filterLe_image_perm, ExtSubtypeMode.substLifetimes_cross] at ihc
    rw [ExtLftCtx.substLifetimes_seal, ExtSubtypeMode.substLifetimes_sharedStrict] at ihf
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedResLoanExists rfl rfl rfl (LftLe.substLifetimesR ρ hge)
      (LftLe.substLifetimesR ρ hle)
      ⟨hnf.1.substLifetimes ρ, hnf.2.1.substLifetimes ρ, hnf.2.2.1.substLifetimes ρ,
        hnf.2.2.2.1.substLifetimes ρ, hnf.2.2.2.2.substLifetimes ρ⟩
      (Compat.substLifetimes ρ hp) ihc ihf
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hm hle hge hnf hp hf
    subst he₀ he₁ hm
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .sharedResBorrowExists rfl rfl rfl (LftLe.substLifetimesR ρ hle)
      (LftLe.substLifetimesR ρ hge)
      ⟨hnf.1.substLifetimes ρ, hnf.2.1.substLifetimes ρ, hnf.2.2.1.substLifetimes ρ,
        hnf.2.2.2.1.substLifetimes ρ, hnf.2.2.2.2.substLifetimes ρ⟩
      (Compat.substLifetimes ρ hp) (Compat.substLifetimes ρ hf)
  case sharedAdtStructView =>
    intro _ _ _ _ _ r _ _ _ _ _ he₀ he₁ hm hd hone hsv hlenα hlenτ hnfα hnfτ hnfρ hf
    subst he₀ he₁ hm
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .sharedAdtStructView rfl rfl rfl hd hone hsv (by simpa using hlenα)
      (by simpa using hlenτ) (fun i hi => ?_) (fun j hj => ?_) (hnfρ.substLifetimes ρ) ?_
    · have hi' := hi
      simp only [List.length_map] at hi'
      simpa only [List.getElem_map] using (hnfα i hi').substLifetimes ρ
    · have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using (hnfτ j hj').substLifetimes ρ
    · have := TypeDecl.fieldTypes_substLifetimes (σ := ρ) hf
      rwa [TypeDecl.existsArgs_substLifetimes] at this
  case sharedConsAdtView =>
    intro _ _ _ _ _ r _ _ _ _ _ _ υs τf _ he₀ he₁ hm hd hn hlenα hlenτ hcompat hnfα hnfτ hnfρ hf
      hlenυ hsplit hlenΓ _ ih
    subst he₀ he₁ hm
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .sharedConsAdtView (τf := τf.map (Value.substLifetimes ρ)) rfl rfl rfl hd hn (by simpa using hlenα) (by simpa using hlenτ)
      (fun j hj => ?_) (fun i hi => ?_) (fun j hj => ?_) (hnfρ.substLifetimes ρ) ?_
      (by simpa using hlenυ) (hsplit.substLifetimes ρ) (by simpa using hlenΓ)
      (fun k hk hk' => ?_)
    · have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using Compat.substLifetimes ρ (hcompat j hj')
    · have hi' := hi
      simp only [List.length_map] at hi'
      simpa only [List.getElem_map] using (hnfα i hi').substLifetimes ρ
    · have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using (hnfτ j hj').substLifetimes ρ
    · have := TypeDecl.fieldTypes_substLifetimes (σ := ρ) hf
      rwa [TypeDecl.existsArgs_substLifetimes] at this
    · have hk₁ : k < υs.length := by simpa using hk
      have hk₂ := hk'
      simp only [List.length_map] at hk₂
      have h := ih k hk₁ hk₂
      simpa only [List.getElem_map] using h
  case covariant =>
    intro _ _ _ _ _ ih
    rw [Finset.image_empty] at ih
    exact .covariant ih
  case contravariant =>
    intro _ _ _ _ _ ih
    rw [Finset.image_empty] at ih
    exact .contravariant ih
  case invariant =>
    intro _ _ _ _ _ _ ih ih'
    rw [Finset.image_empty] at ih ih'
    exact .invariant ih ih'
  case fVar =>
    intro _ _ _ _ _ _ hv htv
    subst hv
    simp only [Value.substLifetimes]
    exact .var rfl htv
  case fBox =>
    intro _ _ _ _ _ _ hv _ ih
    subst hv
    simp only [Value.substLifetimes]
    exact .box rfl ih
  case fLit =>
    intro _ _ _ _ _ _ hv
    subst hv
    simp only [Value.substLifetimes]
    exact .lit rfl
  case fShrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf
    subst hv
    have h := hnf.substLifetimes ρ
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at h ⊢
    exact .shrBorrow rfl h
  case fBot =>
    intro _ _ _ _ _ _ hv
    subst hv
    simp only [Value.substLifetimes]
    exact .bot rfl
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf
    subst hv
    have h := hnf.substLifetimes ρ
    rw [Value.substLifetimes_fnPtr] at h ⊢
    exact .fnPtr rfl h
  case fTuple =>
    intro _ _ _ _ _ τs Γs hv hsplit hlenΓ _ ih
    subst hv
    simp only [Value.substLifetimes]
    refine .tuple rfl (hsplit.substLifetimes ρ) (by simpa using hlenΓ) (fun i hi => ?_)
    have hi' : i < τs.length := by simpa using hi
    have h := ih i hi'
    simpa only [List.getElem_map] using h
  case fMutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih
    subst hv
    rw [ExtLftCtx.substLifetimes_seal] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl (hnf.substLifetimes ρ) ih
      (hor.imp_right (LftDead.substLifetimesR ρ))
  case fShrLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih
    subst hv
    rw [ExtLftCtx.substLifetimes_restrict, Finset.image_insert] at ih
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    refine .shrLoan rfl (hnf.substLifetimes ρ) ih ?_
    rcases hor with hin | hdead | ⟨γ, hγ, hnfγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (LftDead.substLifetimesR ρ hdead))
    · exact Or.inr (Or.inr ⟨γ.map ρ, Finset.mem_image_of_mem (Option.map ρ) hγ,
        hnfγ.substLifetimes ρ, LftLe.substLifetimesR ρ hle⟩)
  case fMutBorrow =>
    intro _ _ _ _ _ β _ _ hv hnf _ _ ihs ihc
    subst hv
    rw [ExtLftCtx.substLifetimes_kill, Finset.image_empty,
      ExtSubtypeMode.substLifetimes_regular] at ihs
    rw [LftSet.filterLe_image_perm] at ihc
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl (hnf.substLifetimes ρ) ihs ihc
  case fResBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih
    subst hv
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at ih ⊢
    exact .resBorrow rfl ih
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ihb ihl
    subst hv
    simp only [Value.substLifetimes, LftVar.map_rename_bind] at ihb ihl ⊢
    exact .resLoan rfl ihb ihl
  case fAdt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft _ ih
    subst hv
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    refine .adt rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
      (fun j hj => ?_) (hlft.substLifetimes ρ) (fun j hj hC => ?_)
    · have hi' := hi
      simp only [List.length_map] at hi'
      simpa only [List.getElem_map] using (hnfα i hi').substLifetimes ρ
    · have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using (hnfτ j hj').substLifetimes ρ
    · have hj' := hj
      simp only [List.length_map] at hj'
      have h := ih j hj' hC
      rw [ExtLftCtx.substLifetimes_seal, Finset.image_empty] at h
      simpa only [List.getElem_map, Option.map_none] using h
  case fCons =>
    intro _ _ _ _ _ _ _ _ _ υs _ hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih
    subst hv
    simp only [Value.substLifetimes]
    refine .cons rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ)
      (hsplit.substLifetimes ρ) (by simpa using hlenΓ) (fun k hk => ?_)
    have hk' : k < υs.length := by simpa using hk
    have h := ih k hk'
    simpa only [List.getElem_map] using h
  case fConsExists =>
    intro Γ _ μ _ _ _ _ _ _ _ υs γs _ hv hd hlenτ hn hlenυ hlenγ hγ hnd hΓ' hsplit hlenΓ _ ih
    subst hv hΓ'
    have hsplit' := hsplit.substLifetimes ρ
    rw [ExtLftCtx.substLifetimes_extendC, ExtLftCtx.substLifetimes_withExists,
      Finset.image_sdiff _ _ ρ.injective, ← Lifetime.toFinset_map_perm,
      LftOptConstraint.substLifetimes_leEach] at hsplit'
    simp only [Value.substLifetimes]
    refine .consExists rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ)
      (by simpa using hlenγ) ?_ (hnd.map ρ.injective) rfl hsplit' (by simpa using hlenΓ)
      (fun k hk => ?_)
    · rw [Lifetime.toFinset_map_perm]
      exact Finset.image_subset_image hγ
    · have hk' : k < υs.length := by simpa using hk
      have h := ih k hk'
      simpa only [List.getElem_map] using h
  case fStruct =>
    intro _ _ _ _ _ _ _ _ _ τf _ hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih
    subst hv
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    have hf' := TypeDecl.fieldTypes_substLifetimes (σ := ρ) hf
    rw [List.map_nil] at hf'
    refine .struct rfl hd (by simpa using hlenα) (by simpa using hlenτ) hone hnoex
      (fun i hi => ?_) (fun j hj => ?_) hf' (hsplit.substLifetimes ρ) (by simpa using hlenΓ)
      (fun k hk hk' => ?_)
    · have hi' := hi
      simp only [List.length_map] at hi'
      simpa only [List.getElem_map] using (hnfα i hi').substLifetimes ρ
    · have hj' := hj
      simp only [List.length_map] at hj'
      simpa only [List.getElem_map] using (hnfτ j hj').substLifetimes ρ
    · have hk₁ := hk
      simp only [List.length_map] at hk₁
      have hk₂ : k < τf.length := by simpa using hk'
      have h := ih k hk₁ hk₂
      simpa only [List.getElem_map] using h
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv
    subst hv
    simp only [Value.substLifetimes]
    exact .symbolic rfl
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁
    subst hv
    simp only [Value.substLifetimes]
    exact .ifThenElse rfl ih₀ ih₁

end perm

end BorrowCheck.BC

end
