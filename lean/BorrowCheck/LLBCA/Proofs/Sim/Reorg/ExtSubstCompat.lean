/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExtSubstCompat — extended subtyping in `ext(Γ)` along a
  compatible lifetime substitution `σ` (`LftSubstCompat σ Γ`: `σ` identifies only equivalent
  lifetimes), in every mode. This covers the collapse of Reorg-CollapseLifetimes, which is not
  injective: `σ` is only required to move finitely many lifetimes, so that it is a collapse
  morphism (`LftMorph`) for the function-pointer premises.

  The induction is the one of `BC.ExtSubtype.endTransport` (contexts binding and consuming
  nothing); the compatibility makes `σ` preserve *and reflect* the ordering, so `cross` and
  `kill` commute with `σ`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtend
public import BorrowCheck.BC.Proofs.ExtRename
public import BorrowCheck.BC.Proofs.ExtSubstDecl
public import BorrowCheck.BC.Proofs.ExtEndLifetimes
public import BorrowCheck.BC.Proofs.SubtypingCollapse
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.ExtLftCtx

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

variable {σ : Lifetime → Lifetime}

/-! ### Orderings and modes along a compatible substitution -/

/-- A compatible substitution reflects the ordering of optional lifetimes. -/
theorem BC.LftLe.substLifetimesTight_inv_opt {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ]
    {a b : Option Lifetime}
    (h : BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ) (a.map σ) (b.map σ)) :
    BC.LftLe Γ a b := by
  rcases a with _ | x
  · exact .deadLe .empty
  · rcases b with _ | y
    · by_cases hx : BC.LftLive Γ x
      · exact absurd h (fun h' => BC.LftLe.not_le_none (BC.LftLive.substLifetimesTight hc hx) h')
      · exact .deadLe (.mem hx)
    · exact BC.LftLe.substLifetimesTight_inv h

/-- A compatible substitution preserves and reflects the ordering of optional lifetimes. -/
theorem BC.LftLe.substLifetimesTight_iff {Γ : BC.LftCtx} [LftSubstCompat σ Γ]
    {a b : Option Lifetime} :
    BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ) (a.map σ) (b.map σ) ↔ BC.LftLe Γ a b :=
  ⟨BC.LftLe.substLifetimesTight_inv_opt, BC.LftLe.substLifetimesTight σ⟩

theorem BC.ExtSubtypeMode.substLifetimes_strict' (m : BC.ExtSubtypeMode) :
    (m.substLifetimes σ).strict = m.strict.substLifetimes σ := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ => rfl

theorem BC.ExtSubtypeMode.substLifetimes_share' (m : BC.ExtSubtypeMode) (β : Option Lifetime) :
    (m.substLifetimes σ).share (β.map σ) = (m.share β).substLifetimes σ := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ => rfl

theorem BC.ExtSubtypeMode.substLifetimes_ne_fnptr {m : BC.ExtSubtypeMode} (hm : m ≠ .fnptr) :
    m.substLifetimes σ ≠ .fnptr := by
  cases m with
  | regular => exact nofun
  | fnptr => exact absurd rfl hm
  | sharedStrict => exact nofun
  | sharedExists ρ => exact nofun

theorem BC.ExtSubtypeMode.substLifetimes_fnptr_imp {m : BC.ExtSubtypeMode} {P : Prop}
    (h : m = .fnptr → P) : m.substLifetimes σ = .fnptr → P := by
  cases m with
  | regular => exact nofun
  | fnptr => exact fun _ => h rfl
  | sharedStrict => exact nofun
  | sharedExists ρ => exact nofun

theorem BC.ExtSubtypeMode.IsShared.substCompat {m : BC.ExtSubtypeMode} (hm : m.IsShared) :
    (m.substLifetimes σ).IsShared := by
  rcases hm with rfl | ⟨ρ, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

theorem BC.TypeDecl.extAdtMode_strict_substLifetimes (T_d : BC.TypeDecl) (j : Nat)
    (m : BC.ExtSubtypeMode) :
    (T_d.extAdtMode j m.strict).substLifetimes σ =
      T_d.extAdtMode j (m.substLifetimes σ).strict := by
  rw [BC.ExtSubtypeMode.substLifetimes_strict']
  unfold BC.TypeDecl.extAdtMode
  split
  · rfl
  · rfl

/-- `cross` commutes with a compatible substitution. -/
theorem BC.ExtSubtypeMode.cross_substCompat {Γ : BC.LftCtx} [LftSubstCompat σ Γ]
    (m : BC.ExtSubtypeMode) (β : Option Lifetime) :
    (BC.ExtSubtypeMode.cross Γ m β).substLifetimes σ =
      BC.ExtSubtypeMode.cross (BC.LftCtx.substLifetimesTight σ Γ) (m.substLifetimes σ)
        (β.map σ) := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ =>
      simp only [BC.ExtSubtypeMode.cross, BC.ExtSubtypeMode.substLifetimes]
      by_cases h₁ : BC.LftLe Γ ρ β
      · rw [if_pos h₁, if_pos (BC.LftLe.substLifetimesTight_iff.mpr h₁)]
      · rw [if_neg h₁, if_neg (fun h => h₁ (BC.LftLe.substLifetimesTight_iff.mp h))]
        by_cases h₂ : BC.LftLe Γ β ρ
        · rw [if_pos h₂, if_pos (BC.LftLe.substLifetimesTight_iff.mpr h₂)]
        · rw [if_neg h₂, if_neg (fun h => h₂ (BC.LftLe.substLifetimesTight_iff.mp h))]

/-- The image of a filtered set is kept, up to dead lifetimes, in the filter of the image. -/
theorem BC.LftSet.filterLe_image_substCompat {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ]
    {μ : Option Lifetime} {Α : BC.LftSet} :
    ∀ β ∈ (BC.LftSet.filterLe Γ μ Α).image (Option.map σ),
      β ∈ BC.LftSet.filterLe (BC.LftCtx.substLifetimesTight σ Γ) (μ.map σ)
        (Α.image (Option.map σ)) ∨
      BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) β := by
  intro β hβ
  obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ₀
  have hv' : BC.LftLiveNonempty (BC.LftCtx.substLifetimesTight σ Γ) (β₀.map σ) := by
    rcases β₀ with _ | b
    · exact hv.elim
    · exact BC.LftLive.substLifetimesTight hc hv
  exact Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hv', BC.LftLe.substLifetimesTight σ hle,
    γ.map σ, Finset.mem_image_of_mem _ hγ, BC.LftLe.substLifetimesTight σ hβγ⟩)

/-- A compatible substitution moving finitely many lifetimes is a collapse morphism. -/
theorem LftSubstCompat.lftMorph {Γ : BC.LftCtx} (hc : LftSubstCompat σ Γ)
    (hcof : ∃ S : Finset Lifetime, ∀ x, x ∉ S → BC.LftMorph.FreshFor (Option.map σ) x) :
    BC.LftMorph (Option.map σ) Γ (BC.LftCtx.substLifetimesTight σ Γ (hc := hc)) where
  le := fun _ hk => BC.LftLe.substLifetimesTight σ (hc := hc) (.assum hk)
  dead := fun _ hx => BC.LftDead.substLifetimesTight σ (hc := hc) (.mem hx)
  none := rfl
  cofin := hcof

/-- A substitution fixing every lifetime but one (a collapse) moves finitely many lifetimes. -/
theorem LftSubstCompat.cofin_of_fixed {α : Lifetime} (hfixed : ∀ α' ≠ α, σ α' = α') :
    ∃ S : Finset Lifetime, ∀ x, x ∉ S → BC.LftMorph.FreshFor (Option.map σ) x := by
  refine ⟨{α, σ α}, fun x hx => ⟨?_, fun a ha => ?_⟩⟩
  · have hxα : x ≠ α := fun h => hx (by simp [h])
    simp only [Option.map_some, hfixed x hxα]
  · rcases a with _ | y
    · cases ha
    · simp only [Option.map_some, Option.some.injEq] at ha
      by_cases hy : y = α
      · subst hy
        exact absurd (by simp [ha]) hx
      · rw [hfixed y hy] at ha
        rw [ha]

/-- `ext_adt_lft_forgettable` along a compatible substitution, in `ext(Γ)`. -/
theorem BC.ExtAdtLftForgettable.substCompat_ext {D : BC.DeclCtx} {Γ : BC.LftCtx}
    [LftSubstCompat σ Γ] {T : String} {αs : List (Option Lifetime)}
    (h : BC.ExtAdtLftForgettable D (.ext Γ) T αs) :
    BC.ExtAdtLftForgettable D (.ext (BC.LftCtx.substLifetimesTight σ Γ)) T
      (αs.map (Option.map σ)) := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, _, hcons⟩ := h
  refine ⟨T_d, hd, αs'.map (Option.map σ), by simpa only [List.length_map] using hlen,
    fun i hi => ?_, fun i _ => BC.ExtLftCtx.notForbidden_ext _ _, fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map, BC.ExtLftCtx.ext] using
      BC.LftComp.substLifetimesTight σ (Γ := Γ) (hcomp i hi)
  · simpa only [← BC.TypeDecl.lftArg_map (f := Option.map σ) rfl, BC.ExtLftCtx.ext] using
      BC.LftLe.substLifetimesTight σ (Γ := Γ) (hcons c hc)

/-! ### The transport -/

/-- The transport of extended subtyping along `σ`, in a context `ext(Γ.ctx)`. Proof-only. -/
private def CompatT (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (σ : Lifetime → Lifetime)
    (Γ : BC.ExtLftCtx) (Α : BC.LftSet) (m : BC.ExtSubtypeMode) (v w : BC.Value) : Prop :=
  Γ.Plain → ∀ [LftSubstCompat σ Γ.ctx],
    BC.ExtSubtype D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ.ctx)) (Α.image (Option.map σ))
      (m.substLifetimes σ) (v.substLifetimes σ) (w.substLifetimes σ)

/-- The transport of variance-indexed extended subtyping along `σ`. Proof-only. -/
private def CompatTV (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (σ : Lifetime → Lifetime)
    (Γ : BC.ExtLftCtx) (m : BC.ExtSubtypeMode) (p : BC.Variance) (v w : BC.Value) : Prop :=
  Γ.Plain → ∀ [LftSubstCompat σ Γ.ctx],
    BC.ExtSubtypeV D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ.ctx)) (m.substLifetimes σ) p
      (v.substLifetimes σ) (w.substLifetimes σ)

/-- The transport of extended forgettability along `σ` (the innermost borrow is irrelevant in
    `ext(Γ.ctx)`, where nothing is bound). Proof-only. -/
private def CompatF (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (σ : Lifetime → Lifetime)
    (Γ : BC.ExtLftCtx) (Α : BC.LftSet) (inside : Bool) (v : BC.Value) : Prop :=
  Γ.Plain → ∀ [LftSubstCompat σ Γ.ctx], ∀ μ : Option Lifetime,
    BC.ExtForgettable D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ.ctx)) μ
      (Α.image (Option.map σ)) inside (v.substLifetimes σ)

private theorem nfE {Γ₀ : BC.LftCtx} {α : Option Lifetime} :
    (BC.ExtLftCtx.ext Γ₀).NotForbidden α :=
  BC.ExtLftCtx.notForbidden_ext Γ₀ α

private theorem noE {Γ₀ : BC.LftCtx} {τ : BC.Value} : (BC.ExtLftCtx.ext Γ₀).NoForbidden τ :=
  BC.ExtLftCtx.noForbidden_ext Γ₀ τ

/-- Compatibility transported along an equality of lifetime contexts. -/
private theorem compat_transport {Γ₀ Γ₁ : BC.LftCtx} (he : Γ₁ = Γ₀) [hc : LftSubstCompat σ Γ₀] :
    ∃ hc' : LftSubstCompat σ Γ₁,
      BC.LftCtx.substLifetimesTight σ Γ₁ (hc := hc') = BC.LftCtx.substLifetimesTight σ Γ₀ := by
  subst he
  exact ⟨hc, rfl⟩

private theorem kill_tight (Γ₀ : BC.LftCtx) [LftSubstCompat σ Γ₀] (α : Option Lifetime) :
    BC.LftCtx.substLifetimesTight σ (Γ₀.kill α) (hc := LftSubstCompat.kill (Γ := Γ₀) α) =
      (BC.LftCtx.substLifetimesTight σ Γ₀).kill (α.map σ) :=
  BC.LftCtx.substLifetimesTight_kill σ Γ₀ α

theorem BC.TypeDecl.existsArgs_substCompat (T_d : BC.TypeDecl) (n : Nat) (r : Option Lifetime) :
    (T_d.existsArgs n r).map (Option.map σ) = T_d.existsArgs n (r.map σ) := by
  simp only [BC.TypeDecl.existsArgs, List.map_replicate]

/-- **Extended subtyping and forgettability in `ext(Γ)` along a compatible substitution**
    (`LftSubstCompat σ Γ`) which moves finitely many lifetimes, in every mode: the enclosing
    shared-loan set is substituted with the types, and so is the lifetime of a mode
    `shared-exists(ρ^?)`. -/
private theorem BC.ExtSubtype.substCompat_all {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hcof : ∃ S : Finset Lifetime, ∀ x, x ∉ S → BC.LftMorph.FreshFor (Option.map σ) x) :
    (∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
      (_ : BC.ExtSubtype D Δ Γ Α m τ τ'), CompatT D Δ σ Γ Α m τ τ') ∧
    (∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
      (_ : BC.ExtForgettable D Δ Γ μ Α inside τ), CompatF D Δ σ Γ Α inside τ) := by
  refine ⟨@BC.ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => CompatT D Δ σ Γ Α m τ τ')
      (fun Γ m p τ τ' _ => CompatTV D Δ σ Γ m p τ τ')
      (fun Γ _ Α inside τ _ => CompatF D Δ σ Γ Α inside τ)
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
    @BC.ExtForgettable.recAll D Δ
      (fun Γ Α m τ τ' _ => CompatT D Δ σ Γ Α m τ τ')
      (fun Γ m p τ τ' _ => CompatTV D Δ σ Γ m p τ τ')
      (fun Γ _ Α inside τ _ => CompatF D Δ σ Γ Α inside τ)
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
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ hP hc
    subst he₀ he₁
    exact .refl rfl rfl noE
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀ he₁ hP hc
    subst he₀ he₁
    simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
      (BC.ExtSubtype.literalValue (D := D) (Δ := Δ) (Γ := .ext _) (Α := _) (m := _) (lit := lit)
        rfl rfl)
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hP hc
    exact BC.ExtSubtype.trans_ext (@ih₀ hP.sealed hc) (@ih₁ hP.sealed hc)
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge _ _ _ ihp ihc hP hc
    subst he₀ he₁
    have hsp := @ihp hP.sealed hc
    have hsc := @ihc hP hc
    rw [Finset.image_empty, ← BC.ExtSubtypeMode.substLifetimes_strict'] at hsp
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hsc
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (BC.LftLe.substLifetimesTight σ hge) ⟨nfE, nfE⟩
      (by rwa [BC.ExtLftCtx.seal_ext])
      (hsc.change_alpha_ext BC.LftSet.filterLe_image_substCompat)
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hge _ _ ih hP hc
    subst he₀ he₁
    have hs := @ih hP.sealed hc
    rw [Finset.image_empty, ← BC.ExtSubtypeMode.substLifetimes_share'] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (BC.LftLe.substLifetimesTight σ hge) ⟨nfE, nfE⟩
      (by rwa [BC.ExtLftCtx.seal_ext])
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hP hc
    subst he₀ he₁
    have hs := @ih hP.sealed hc
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (BC.LftLe.substLifetimesTight σ hle) ⟨nfE, nfE⟩
      (by rwa [BC.ExtLftCtx.seal_ext])
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hα hβ _ _ _ ihp ihf hP hc
    subst he₀ he₁
    have hsp := @ihp hP.sealed hc
    have hsf := @ihf hP.sealed hc
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hsp
    rw [Finset.image_empty, ← BC.ExtSubtypeMode.substLifetimes_strict'] at hsf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (BC.LftLe.substLifetimesTight σ hα)
      (BC.LftLe.substLifetimesTight σ hβ) ⟨nfE, nfE, nfE, nfE⟩
      (by
        rw [BC.ExtLftCtx.seal_ext]
        exact hsp.change_alpha_ext BC.LftSet.filterLe_image_substCompat)
      (by rwa [BC.ExtLftCtx.seal_ext])
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hm hd _ hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (BC.LftDead.substLifetimesTight σ hd) nfE
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl ⟨nfE, nfE⟩
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hα hβ _ _ _ _ ihp ihc ihf
      hP hc
    subst he₀ he₁
    have hsp := @ihp hP.sealed hc
    have hsc := @ihc hP hc
    have hsf := @ihf hP.sealed hc
    rw [Finset.image_empty, ← BC.ExtSubtypeMode.substLifetimes_strict'] at hsp
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hsc hsf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoan rfl rfl (BC.LftLe.substLifetimesTight σ hα)
      (BC.LftLe.substLifetimesTight σ hβ) ⟨nfE, nfE, nfE, nfE⟩
      (by rwa [BC.ExtLftCtx.seal_ext])
      (hsc.change_alpha_ext BC.LftSet.filterLe_image_substCompat)
      (by rwa [BC.ExtLftCtx.seal_ext])
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ hm hd hle _ hcf _ _ ih ihf hP hc
    subst he₀ he₁
    have hfg := @ih hP hc none
    have hfut := @ihf hP.sealed hc
    rw [Finset.image_empty] at hfg
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hfut
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at hfg ⊢
    exact .resLoanActivate rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (BC.LftDead.substLifetimesTight σ hd) (BC.LftLe.substLifetimesTight σ hle) ⟨nfE, nfE⟩
      (BC.Compat.substLifetimes σ hcf) hfg (by rwa [BC.ExtLftCtx.seal_ext])
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ hm hd _ _ _ hpc hcf hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (BC.LftDead.substLifetimesTight σ hd) nfE noE noE (BC.Compat.substLifetimes σ hpc)
      (BC.Compat.substLifetimes σ hcf)
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle _ _ ih hP hc
    subst he₀ he₁
    have hin := @ih (hP.restrict α) hc
    rw [Finset.image_insert] at hin
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoan rfl rfl (BC.LftLe.substLifetimesTight σ hle) ⟨nfE, nfE⟩
      (by rwa [BC.ExtLftCtx.restrict_ext])
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hm hmem hle _ _ ih hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanSubsumed rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (Finset.mem_image_of_mem _ hmem) (BC.LftLe.substLifetimesTight σ hle) ⟨nfE, nfE⟩
      (by
        rw [BC.ExtLftCtx.restrict_ext]
        exact @ih (hP.restrict α) hc)
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ _ ih hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    exact .box rfl rfl (@ih hP hc)
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ he₁ _ hcb hfn ihforget hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    refine .bot rfl rfl (@ihforget hP hc none) (BC.Compat.substLifetimes σ hcb)
      (BC.ExtSubtypeMode.substLifetimes_fnptr_imp (fun hm => ?_))
    obtain ⟨τ'', rfl⟩ := hfn hm
    exact ⟨τ''.substLifetimes σ, by simp only [BC.Value.substLifetimes]⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm hdead _ ih hP hc
    subst he₀ he₁
    have hs := @ih hP hc
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (BC.LftDead.substLifetimesTight σ hdead) hs
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm hdead _ ih hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanDeadLeft rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (BC.LftDead.substLifetimesTight σ hdead)
      (by
        rw [BC.ExtLftCtx.restrict_ext]
        exact @ih (hP.restrict α) hc)
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm _ _ _ ih ihforget hP hc
    subst he₀ he₁
    have hs := @ih (hP.sealed.kill α) (LftSubstCompat.kill (Γ := Γ.ctx) α)
    change BC.ExtSubtype D Δ (.ext (BC.LftCtx.substLifetimesTight σ (Γ.ctx.kill α)
      (hc := LftSubstCompat.kill (Γ := Γ.ctx) α))) _ _ _ _ at hs
    rw [kill_tight, ← BC.ExtSubtypeMode.substLifetimes_strict'] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanRight rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm) nfE
      (by rwa [BC.ExtLftCtx.seal_kill_ext]) (@ihforget hP hc none)
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hc
    subst he₀ he₁
    have hs := @ih hP.sealed hc
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanSame rfl rfl nfE (by rwa [BC.ExtLftCtx.seal_ext])
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hP hc
    subst he₀ he₁
    have hin := @ih (hP.restrict α) hc
    rw [Finset.image_insert] at hin
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrLoanRight rfl rfl nfE (by rwa [BC.ExtLftCtx.restrict_ext])
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    refine .tuple rfl rfl (by simpa using hlen)
      (BC.ExtLftCtx.split_ext_replicate _ (τs.map (BC.Value.substLifetimes σ)).length)
      (by simp) (fun i hi => ?_)
    rw [List.getElem_replicate]
    have hi₀ : i < τs.length := by simpa using hi
    obtain ⟨hc', he⟩ := compat_transport (σ := σ) (hsplit.ctx_eq i (by omega))
    have hs := @ih i hi₀ (hP.split hsplit i (by omega)) hc'
    rw [he] at hs
    simpa only [List.getElem_map] using hs
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ hlft _ _ _ ih hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
      (fun _ _ => ⟨nfE, nfE⟩) (fun _ _ => ⟨noE, noE⟩) (fun j hj => ?_)
    · have hi₀ : i < αs.length := by simpa using hi
      simpa only [List.getElem_map, BC.ExtLftCtx.ext] using
        BC.LftComp.substLifetimesTight σ (Γ := Γ.ctx) (hlft i hi₀)
    · have hj₀ : j < τs.length := by simpa using hj
      have hs := @ih j hj₀ hP.sealed hc
      rw [BC.TypeDecl.extAdtMode_strict_substLifetimes] at hs
      rw [BC.ExtLftCtx.seal_ext, List.getElem_map, List.getElem_map]
      exact hs
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' Γs he₀ he₁ hlenτ hcompat hlenυ hsplit hlenΓ _ ih hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
      (BC.ExtLftCtx.split_ext_replicate _ (υs.map (BC.Value.substLifetimes σ)).length)
      (by simp) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hcompat j (by simpa using hj))
    · rw [List.getElem_replicate]
      have hk₀ : k < υs.length := by simpa using hk
      obtain ⟨hc', he⟩ := compat_transport (σ := σ) (hsplit.ctx_eq k (by omega))
      have hs := @ih k hk₀ (hP.split hsplit k (by omega)) hc'
      rw [he] at hs
      simpa only [List.getElem_map] using hs
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hd hlenα hlenτ hcompat hn hex
      hγ _ _ _ hf hlenυ hsplit hlenΓ _ ih hP hc
    subst he₀ he₁ hf
    obtain rfl := hP.nil_of_subset hγ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    have hτf : T_d.fieldTypes n (αs'.map (Option.map σ)) (τs'.map (BC.Value.substLifetimes σ))
        (([] : List Lifetime).map some) =
        (T_d.fieldTypes n αs' τs' (([] : List Lifetime).map some)).map
          (BC.Value.substLifetimes σ) := by
      simpa using BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) (n := n) (αs := αs')
        (τs := τs') (γs := []) rfl
    refine .consAdt (γs := []) rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
      (fun j hj => ?_) hn hex (by simp) List.nodup_nil (fun _ _ => nfE) (fun _ _ => noE)
      hτf (by simpa using hlenυ)
      (by
        rw [BC.ExtLftCtx.ext_withExists_nil]
        exact BC.ExtLftCtx.split_ext_replicate _ (υs.map (BC.Value.substLifetimes σ)).length)
      (by simp) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hcompat j (by simpa using hj))
    · rw [List.getElem_replicate]
      have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < (T_d.fieldTypes n αs' τs' (([] : List Lifetime).map some)).length := by
        simpa using hk'
      obtain ⟨hc', he⟩ := compat_transport (σ := σ) (Γ₀ := Γ.ctx) (hc := hc)
        (hsplit.ctx_eq k (by omega))
      have hs := @ih k hk₀ hk₁ ((hP.withExists_diff _).split hsplit k (by omega)) hc'
      rw [he] at hs
      simpa only [List.getElem_map] using hs
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hd hlenα hone hlenτ hcompat hex hγ _
      _ _ hf hlenυ hsplit hlenΓ _ ih hP hc
    subst he₀ he₁ hf
    obtain rfl := hP.nil_of_subset hγ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    have hτf : T_d.fieldTypes 0 (αs.map (Option.map σ)) (τs.map (BC.Value.substLifetimes σ))
        (([] : List Lifetime).map some) =
        (T_d.fieldTypes 0 αs τs (([] : List Lifetime).map some)).map
          (BC.Value.substLifetimes σ) := by
      simpa using BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) (n := 0) (αs := αs)
        (τs := τs) (γs := []) rfl
    refine .adtStruct (γs := []) rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
      (fun j hj => ?_) hex (by simp) List.nodup_nil (fun _ _ => nfE) (fun _ _ => noE)
      hτf (by simpa using hlenυ)
      (by
        rw [BC.ExtLftCtx.ext_withExists_nil]
        exact BC.ExtLftCtx.split_ext_replicate _ (υs.map (BC.Value.substLifetimes σ)).length)
      (by simp) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hcompat j (by simpa using hj))
    · rw [List.getElem_replicate]
      have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < (T_d.fieldTypes 0 αs τs (([] : List Lifetime).map some)).length := by
        simpa using hk'
      obtain ⟨hc', he⟩ := compat_transport (σ := σ) (Γ₀ := Γ.ctx) (hc := hc)
        (hsplit.ctx_eq k (by omega))
      have hs := @ih k hk₀ hk₁ ((hP.withExists_diff _).split hsplit k (by omega)) hc'
      rw [he] at hs
      simpa only [List.getElem_map] using hs
  case fnPtr =>
    intro Γ Γ₁ Γ₂ Γ₃ Α m τ_fn τ'_fn γ δ n n' C C' τs τs' τ τ' βs ιs _ _ hγ hΓ₁ hr₀ hr₁ hlen hfr
      hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ hP hc
    -- The premises are plain `fnptr` derivations: rebuild the plain Subtype-FnPtr at the
    -- plain mode of `m` and collapse it (`SubtypeM.collapse`).
    have hP₁ : Γ₁.Plain := hΓ₁ ▸ ⟨hP.sealed.1, hP.sealed.2⟩
    have hP₂ : Γ₂.Plain := hΓ₂ ▸ ⟨by simp [BC.ExtLftCtx.extend, hP₁.1],
      by simp [BC.ExtLftCtx.extend, hP₁.2]⟩
    have hP₃ : Γ₃.Plain := hΓ₃ ▸ ⟨hP₂.1, hP₂.2⟩
    have hlt : ∀ {Γx : BC.ExtLftCtx}, Γx.Plain → Γx.lifetimes = Γx.ctx.lifetimes := fun hx => by
      simp [BC.ExtLftCtx.lifetimes, hx.2]
    have hsrc : ∀ (mp : BC.SubtypeMode) (Α₀ : BC.LftSet),
        BC.SubtypeM D Δ Γ.ctx Α₀ mp τ_fn τ'_fn :=
      fun mp Α₀ => BC.SubtypeM.fnPtr (Γ' := Γ₁.ctx) (Γ'' := Γ₂.ctx) (Γ''' := Γ₃.ctx)
        (by rwa [hlt hP] at hγ) (by rw [hΓ₁]; rfl) hr₀ hr₁ hlen (by rwa [hlt hP₁] at hfr) hC'
        (by rw [hΓ₂]; rfl) (by rwa [hlt hP₂] at hδ) (by rw [hΓ₃]; rfl) hιlen hιlive hC hsat
        (fun k hk => (hargs k hk).fnptr_toPlain hP₃ rfl) (hret.fnptr_toPlain hP₃ rfl)
    have hmorph := LftSubstCompat.lftMorph hc hcof
    cases m with
    | regular => exact (BC.SubtypeM.collapse (hsrc .regular Α) hmorph).toExt
    | fnptr => exact (BC.SubtypeM.collapse (hsrc .fnptr Α) hmorph).toExt
    | sharedStrict =>
        exact (BC.SharedSubtype.toExt BC.ExtSubtypeMode.isShared_sharedStrict
          (BC.SharedSubtype.collapse (hsrc .shared ∅) hmorph)).of_empty_alpha_ext
    | sharedExists ρ =>
        exact (BC.SharedSubtype.toExt (BC.ExtSubtypeMode.isShared_sharedExists _)
          (BC.SharedSubtype.collapse (hsrc .shared ∅) hmorph)).of_empty_alpha_ext
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀ he₁ hm hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    exact .symbolicElim rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀ he₁ hm _ ih hP hc
    subst he₀ he₁
    have hs := @ih hP hc
    simp only [BC.Value.substLifetimes] at hs ⊢
    exact .symbolicSubtype rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm) hs
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl rfl (@ih₀ hP hc) (@ih₁ hP hc)
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm _ ih hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedShrLoanLeft rfl rfl (BC.ExtSubtypeMode.IsShared.substCompat hm)
      (by
        rw [BC.ExtLftCtx.restrict_ext]
        exact @ih (hP.restrict α) hc)
  case sharedBot =>
    intro Γ Α m v₀ v₁ τ τ_p he₀ he₁ hm hcb hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    exact .sharedBot rfl rfl (BC.ExtSubtypeMode.IsShared.substCompat hm) (BC.Compat.substLifetimes σ hcb)
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm _ _ ih hP hc
    subst he₀ he₁
    have hs := @ih (hP.sealed.kill α) (LftSubstCompat.kill (Γ := Γ.ctx) α)
    change BC.ExtSubtype D Δ (.ext (BC.LftCtx.substLifetimesTight σ (Γ.ctx.kill α)
      (hc := LftSubstCompat.kill (Γ := Γ.ctx) α))) _ _ _ _ at hs
    rw [kill_tight] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedMutLoanRight rfl rfl (BC.ExtSubtypeMode.IsShared.substCompat hm) nfE
      (by rwa [BC.ExtLftCtx.seal_kill_ext])
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm hα hβ _ hpc _ _ ihc ihf
      hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedResLoan rfl rfl (BC.ExtSubtypeMode.IsShared.substCompat hm) (BC.LftLe.substLifetimesTight σ hα)
      (BC.LftLe.substLifetimesTight σ hβ) ⟨nfE, nfE, nfE, nfE⟩
      (BC.Compat.substLifetimes σ hpc)
      ((@ihc hP hc).change_alpha_ext BC.LftSet.filterLe_image_substCompat)
      (by
        rw [BC.ExtLftCtx.seal_ext]
        exact @ihf hP.sealed hc)
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ hm hd _ hpc hcf hP hc
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedResLoanActivate rfl rfl (BC.ExtSubtypeMode.IsShared.substCompat hm) (BC.LftDead.substLifetimesTight σ hd)
      nfE (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case mutBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hm hle _ hcp _ ih hP hc
    subst he₀ he₁ hm
    have hsc := @ih hP hc
    rw [BC.ExtSubtypeMode.cross_substCompat] at hsc
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrowExists rfl rfl rfl (BC.LftLe.substLifetimesTight σ hle) ⟨nfE, nfE⟩
      (BC.Compat.substLifetimes σ hcp)
      (hsc.change_alpha_ext BC.LftSet.filterLe_image_substCompat)
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hm hle _ _ ih hP hc
    subst he₀ he₁ hm
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedMutLoanExists rfl rfl rfl (BC.LftLe.substLifetimesTight σ hle)
      ⟨nfE, nfE, nfE⟩
      (by
        rw [BC.ExtLftCtx.seal_ext]
        exact @ih hP.sealed hc)
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm hα hρβ _ hcp _ _ ihc
      ihf hP hc
    subst he₀ he₁ hm
    have hsc := @ihc hP hc
    rw [BC.ExtSubtypeMode.cross_substCompat] at hsc
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedResLoanExists rfl rfl rfl (BC.LftLe.substLifetimesTight σ hα)
      (BC.LftLe.substLifetimesTight σ hρβ) ⟨nfE, nfE, nfE, nfE, nfE⟩
      (BC.Compat.substLifetimes σ hcp)
      (hsc.change_alpha_ext BC.LftSet.filterLe_image_substCompat)
      (by
        rw [BC.ExtLftCtx.seal_ext]
        exact @ihf hP.sealed hc)
  case sharedResBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hm hρα hβ _ hcp hcf hP hc
    subst he₀ he₁ hm
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedResBorrowExists rfl rfl rfl (BC.LftLe.substLifetimesTight σ hρα)
      (BC.LftLe.substLifetimesTight σ hβ) ⟨nfE, nfE, nfE, nfE, nfE⟩
      (BC.Compat.substLifetimes σ hcp) (BC.Compat.substLifetimes σ hcf)
  case sharedAdtStructView =>
    intro Γ Α m v₀ v₁ ρ T T_d αs τs τf he₀ he₁ hm hd hone hlenα hlenτ _ _ _ hf hP hc
    subst he₀ he₁ hm hf
    have hτf : T_d.fieldTypes 0 (αs.map (Option.map σ)) (τs.map (BC.Value.substLifetimes σ))
        (T_d.existsArgs 0 (ρ.map σ)) =
        (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).map (BC.Value.substLifetimes σ) := by
      rw [← BC.TypeDecl.existsArgs_substCompat]
      exact BC.TypeDecl.fieldTypes_substLifetimes rfl
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    exact .sharedAdtStructView rfl rfl rfl hd hone (by simpa using hlenα) (by simpa using hlenτ)
      (fun _ _ => nfE) (fun _ _ => noE) nfE hτf
  case sharedConsAdtView =>
    intro Γ Α m v₀ v₁ ρ T T_d n αs' τs τs' υs τf Γs he₀ he₁ hm hd hn hlenα hlenτ hcompat _ _ _
      hf hlenυ hsplit hlenΓ _ ih hP hc
    subst he₀ he₁ hm hf
    have hτf : T_d.fieldTypes n (αs'.map (Option.map σ)) (τs'.map (BC.Value.substLifetimes σ))
        (T_d.existsArgs n (ρ.map σ)) =
        (T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ)).map (BC.Value.substLifetimes σ) := by
      rw [← BC.TypeDecl.existsArgs_substCompat]
      exact BC.TypeDecl.fieldTypes_substLifetimes rfl
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .sharedConsAdtView rfl rfl rfl hd hn (by simpa using hlenα) (by simpa using hlenτ)
      (fun j hj => ?_) (fun _ _ => nfE) (fun _ _ => noE) nfE hτf
      (by simpa using hlenυ)
      (BC.ExtLftCtx.split_ext_replicate _ (υs.map (BC.Value.substLifetimes σ)).length)
      (by simp) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hcompat j (by simpa using hj))
    · rw [List.getElem_replicate]
      have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < (T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ)).length := by
        simpa using hk'
      obtain ⟨hc', he⟩ := compat_transport (σ := σ) (hsplit.ctx_eq k (by omega))
      have hs := @ih k hk₀ hk₁ (hP.split hsplit k (by omega)) hc'
      rw [he] at hs
      simpa only [List.getElem_map] using hs
  case covariant =>
    intro Γ m τ τ' _ ih hP hc
    have hs := @ih hP hc
    rw [Finset.image_empty] at hs
    exact .covariant hs
  case contravariant =>
    intro Γ m τ τ' _ ih hP hc
    have hs := @ih hP hc
    rw [Finset.image_empty] at hs
    exact .contravariant hs
  case invariant =>
    intro Γ m τ τ' _ _ ih ih' hP hc
    have hs := @ih hP hc
    have hs' := @ih' hP hc
    rw [Finset.image_empty] at hs hs'
    exact .invariant hs hs'
  case fVar =>
    intro Γ α Α inside v a hv hforget hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .var rfl hforget
  case fBox =>
    intro Γ α Α inside v τ hv _ ih hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .box rfl (@ih hP hc μ)
  case fLit =>
    intro Γ α Α inside v τ_lit hv hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .lit rfl
  case fShrBorrow =>
    intro Γ α Α inside v β τ hv _ hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl noE
  case fBot =>
    intro Γ α Α inside v τ hv hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .bot rfl
  case fFnPtr =>
    intro Γ α Α inside v n C τs τ hv _ hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .fnPtr rfl noE
  case fTuple =>
    intro Γ α Α inside v τs Γs hv hsplit hlenΓ _ ih hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes]
    refine .tuple rfl
      (BC.ExtLftCtx.split_ext_replicate _ (τs.map (BC.Value.substLifetimes σ)).length) (by simp)
      (fun i hi => ?_)
    rw [List.getElem_replicate]
    have hi₀ : i < τs.length := by simpa using hi
    obtain ⟨hc', he⟩ := compat_transport (σ := σ) (hsplit.ctx_eq i (by omega))
    have hs := @ih i hi₀ (hP.split hsplit i (by omega)) hc' μ
    rw [he] at hs
    simpa only [List.getElem_map] using hs
  case fMutLoan =>
    intro Γ α Α inside v β τ hv _ _ hallow ih hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl nfE
      (by
        rw [BC.ExtLftCtx.seal_ext]
        exact @ih hP.sealed hc μ)
      (hallow.imp_right (BC.LftDead.substLifetimesTight σ))
  case fShrLoan =>
    intro Γ α Α inside v β τ hv _ _ hallow ih hP hc μ
    subst hv
    have hin := @ih (hP.restrict β) hc μ
    rw [Finset.image_insert] at hin
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .shrLoan rfl nfE (by rwa [BC.ExtLftCtx.restrict_ext]) ?_
    rcases hallow with hins | hdead | ⟨γ, hγ, _, hle⟩
    · exact Or.inl hins
    · exact Or.inr (Or.inl (BC.LftDead.substLifetimesTight σ hdead))
    · exact Or.inr (Or.inr ⟨γ.map σ, Finset.mem_image_of_mem _ hγ, nfE,
        BC.LftLe.substLifetimesTight σ hle⟩)
  case fMutBorrow =>
    intro Γ α Α inside v β τ_p τ_c hv _ _ _ ihsub ihcur hP hc μ
    subst hv
    have hs := @ihsub (hP.kill β) (LftSubstCompat.kill (Γ := Γ.ctx) β)
    rw [Finset.image_empty] at hs
    change BC.ExtSubtype D Δ (.ext (BC.LftCtx.substLifetimesTight σ (Γ.ctx.kill β)
      (hc := LftSubstCompat.kill (Γ := Γ.ctx) β))) ∅ _ _ _ at hs
    rw [kill_tight] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl nfE (by rwa [BC.ExtLftCtx.kill_ext])
      (@ihcur hP hc (β.map σ)).change_alpha_inside
  case fResBorrow =>
    intro Γ α Α inside v α' β τ_p τ_f hv _ ih hP hc μ
    subst hv
    have hs := @ih hP hc μ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at hs ⊢
    exact .resBorrow rfl hs
  case fResLoan =>
    intro Γ α Α inside v α' β τ_p τ_c τ_f hv _ _ ihc ihf hP hc μ
    subst hv
    have hs₁ := @ihc hP hc μ
    have hs₂ := @ihf hP hc μ
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at hs₁ hs₂ ⊢
    exact .resLoan rfl hs₁ hs₂
  case fAdt =>
    intro Γ α Α inside v T T_d αs' τs hv hd hlenα hlenτ _ _ hlft _ ih hP hc μ
    subst hv
    rw [hP.eq_ext] at hlft
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) (fun _ _ => nfE) (fun _ _ => noE)
      (BC.ExtAdtLftForgettable.substCompat_ext hlft) (fun j hj hC => ?_)
    have hj₀ : j < τs.length := by simpa using hj
    have hs := @ih j hj₀ (by simpa only [List.getElem_map] using hC) hP.sealed hc none
    rw [Finset.image_empty] at hs
    rw [BC.ExtLftCtx.seal_ext, List.getElem_map]
    exact hs
  case fCons =>
    intro Γ α Α inside v T T_d n τs υs Γs hv hd hlenτd hn hlenυd hsplit hlenΓ _ ih hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes]
    refine .cons rfl hd (by simpa only [List.length_map] using hlenτd) hn
      (by simpa only [List.length_map] using hlenυd)
      (BC.ExtLftCtx.split_ext_replicate _ (υs.map (BC.Value.substLifetimes σ)).length)
      (by simp) (fun k hk => ?_)
    rw [List.getElem_replicate]
    have hk₀ : k < υs.length := by simpa using hk
    obtain ⟨hc', he⟩ := compat_transport (σ := σ) (hsplit.ctx_eq k (by omega))
    have hs := @ih k hk₀ (hP.split hsplit k (by omega)) hc' μ
    rw [he] at hs
    simpa only [List.getElem_map] using hs
  case fConsExists =>
    intro Γ Γ₁ α Α inside v T T_d n τs υs γs Γs hv hd hlenτd hn hlenυd _ hγ _ hΓ₁ hsplit hlenΓ
      _ ih hP hc μ
    subst hv
    obtain rfl := hP.nil_of_subset hγ
    have hP₁ : Γ₁.Plain := hΓ₁ ▸ (hP.withExists_diff _).extendC _
    have hctx₁ : Γ₁.ctx = Γ.ctx := by
      rw [hΓ₁]
      exact BC.LftCtx.extend_nil_leEach_none Γ.ctx []
    simp only [BC.Value.substLifetimes]
    refine .cons rfl hd (by simpa only [List.length_map] using hlenτd) hn
      (by simpa only [List.length_map] using hlenυd)
      (BC.ExtLftCtx.split_ext_replicate _ (υs.map (BC.Value.substLifetimes σ)).length)
      (by simp) (fun k hk => ?_)
    rw [List.getElem_replicate]
    have hk₀ : k < υs.length := by simpa using hk
    obtain ⟨hc', he⟩ := compat_transport (σ := σ)
      ((hsplit.ctx_eq k (by omega)).trans hctx₁)
    have hs := @ih k hk₀ (hP₁.split hsplit k (by omega)) hc' μ
    rw [he] at hs
    simpa only [List.getElem_map] using hs
  case fStruct =>
    intro Γ α Α inside v T T_d αs' τs τf Γs hv hd hlenα hlenτ hone hex _ _ hτf hsplit hlenΓ _ ih
      hP hc μ
    subst hv hτf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) hone hex (fun _ _ => nfE) (fun _ _ => noE)
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) (γs := []) rfl)
      (BC.ExtLftCtx.split_ext_replicate _ Γs.length) (by simpa using hlenΓ)
      (fun k hk hk' => ?_)
    rw [List.getElem_replicate]
    have hk₀ : k < Γs.length := by simpa using hk
    have hk₁ : k < (T_d.fieldTypes 0 αs' τs []).length := by simpa using hk'
    obtain ⟨hc', he⟩ := compat_transport (σ := σ) (hsplit.ctx_eq k hk₀)
    have hs := @ih k hk₀ hk₁ (hP.split hsplit k hk₀) hc' μ
    rw [he] at hs
    simpa only [List.getElem_map] using hs
  case fSymbolic =>
    intro Γ α Α inside v s τ_lit hv hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ α Α inside v τ₀ τ₁ s hv _ _ ih₀ ih₁ hP hc μ
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl (@ih₀ hP hc μ) (@ih₁ hP hc μ)

/-- **Extended subtyping in `ext(Γ)` along a compatible substitution moving finitely many
    lifetimes**, in every mode. -/
theorem BC.ExtSubtype.substCompat_ext {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    [hc : LftSubstCompat σ Γ]
    (hcof : ∃ S : Finset Lifetime, ∀ x, x ∉ S → BC.LftMorph.FreshFor (Option.map σ) x)
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (h : BC.ExtSubtype D Δ (.ext Γ) Α m τ τ') :
    BC.ExtSubtype D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ)) (Α.image (Option.map σ))
      (m.substLifetimes σ) (τ.substLifetimes σ) (τ'.substLifetimes σ) :=
  by
    have h' := (BC.ExtSubtype.substCompat_all (D := D) (Δ := Δ) hcof).1 h
    exact @h' ⟨rfl, rfl⟩ hc

/-- **Extended forgettability in `ext(Γ)` along a compatible substitution moving finitely
    many lifetimes.** -/
theorem BC.ExtForgettable.substCompat_ext {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    [hc : LftSubstCompat σ Γ]
    (hcof : ∃ S : Finset Lifetime, ∀ x, x ∉ S → BC.LftMorph.FreshFor (Option.map σ) x)
    {μ μ' : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ (.ext Γ) μ Α inside τ) :
    BC.ExtForgettable D Δ (.ext (BC.LftCtx.substLifetimesTight σ Γ)) μ'
      (Α.image (Option.map σ)) inside (τ.substLifetimes σ) :=
  by
    have h' := (BC.ExtSubtype.substCompat_all (D := D) (Δ := Δ) hcof).2 h
    exact @h' ⟨rfl, rfl⟩ hc μ'

end BorrowCheck.LLBCA

end
