module

public import BorrowCheck.BC.ExtSubtyping
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.ExtModes
public import BorrowCheck.Tactics.RestrictRec
import all BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

/-!
# Extended subtyping: basic metatheory

Elementary facts about extended lifetime contexts and extended subtyping
(`doc/BC/07-extended-subtyping.typ`): sealing, reflexivity and transitivity in
contexts without forbidden lifetimes, and the structural properties of extended
subtyping that mirror those of `Subtype` (context weakening, retargeting of the
enclosing shared-loan set, preservation of well-formedness and closedness).
-/

namespace BorrowCheck.BC

-- The recursor of extended subtyping and its variance-indexed form, without extended
-- forgettability.
derive_restricted_rec ExtSubtype.recSV from ExtSubtype.rec keeping [1, 2]
-- The recursor of the whole extended subtyping block.
derive_restricted_rec ExtSubtype.recAll from ExtSubtype.rec keeping [1, 2, 3] fprefixing [3]

-- The recursor of extended forgettability alone.
derive_restricted_rec ExtForgettable.recF from ExtForgettable.rec keeping [3]
-- The recursor of the whole extended subtyping block, at an extended forgettability derivation.
derive_restricted_rec ExtForgettable.recAll from ExtForgettable.rec keeping [1, 2, 3] fprefixing [3]

@[simp] theorem ExtLftCtx.ext_ctx (Γ₀ : LftCtx) : (ExtLftCtx.ext Γ₀).ctx = Γ₀ := rfl

@[simp] theorem ExtLftCtx.ext_exists (Γ₀ : LftCtx) : (ExtLftCtx.ext Γ₀).exists = ∅ := rfl

@[simp] theorem ExtLftCtx.ext_consumed (Γ₀ : LftCtx) : (ExtLftCtx.ext Γ₀).consumed = ∅ := rfl

@[simp] theorem ExtLftCtx.seal_ctx (Γ : ExtLftCtx) : Γ.seal.ctx = Γ.ctx := rfl

@[simp] theorem ExtLftCtx.seal_exists (Γ : ExtLftCtx) : Γ.seal.exists = ∅ := rfl

/-- Sealing `ext(Γ₀)` gives back `ext(Γ₀)`. -/
@[simp] theorem ExtLftCtx.seal_ext (Γ₀ : LftCtx) : (ExtLftCtx.ext Γ₀).seal = .ext Γ₀ := by
  simp [ExtLftCtx.seal, ExtLftCtx.ext, ExtLftCtx.forbidden]

/-- Sealing is idempotent. -/
@[simp] theorem ExtLftCtx.seal_seal (Γ : ExtLftCtx) : Γ.seal.seal = Γ.seal := by
  simp [ExtLftCtx.seal, ExtLftCtx.forbidden]

/-- `ext(Γ₀)` has no forbidden lifetime. -/
theorem ExtLftCtx.noForbidden_ext (Γ₀ : LftCtx) (τ : Value) :
    (ExtLftCtx.ext Γ₀).NoForbidden τ := by
  simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden, ExtLftCtx.ext]

/-- No optional lifetime is forbidden in `ext(Γ₀)`. -/
theorem ExtLftCtx.notForbidden_ext (Γ₀ : LftCtx) (α : Option Lifetime) :
    (ExtLftCtx.ext Γ₀).NotForbidden α := by
  intro a _
  simp [ExtLftCtx.forbidden, ExtLftCtx.ext]

/-- Extended subtyping is reflexive in `ext(Γ₀)`. -/
theorem ExtSubtype.refl_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} (τ : Value) :
    ExtSubtype D Δ (.ext Γ₀) Α m τ τ :=
  .refl rfl rfl (ExtLftCtx.noForbidden_ext Γ₀ τ)

/-- Extended subtyping is transitive in `ext(Γ₀)` (ExtSubtype-Trans). -/
theorem ExtSubtype.trans_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ₀ τ₁ τ₂ : Value}
    (h₀₁ : ExtSubtype D Δ (.ext Γ₀) Α m τ₀ τ₁) (h₁₂ : ExtSubtype D Δ (.ext Γ₀) Α m τ₁ τ₂) :
    ExtSubtype D Δ (.ext Γ₀) Α m τ₀ τ₂ :=
  .transRule (by rwa [ExtLftCtx.seal_ext]) (by rwa [ExtLftCtx.seal_ext])

/-- Extended subtyping is transitive in a sealed context (ExtSubtype-Trans). -/
theorem ExtSubtype.trans_seal {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ₀ τ₁ τ₂ : Value}
    (h₀₁ : ExtSubtype D Δ Γ.seal Α m τ₀ τ₁) (h₁₂ : ExtSubtype D Δ Γ.seal Α m τ₁ τ₂) :
    ExtSubtype D Δ Γ.seal Α m τ₀ τ₂ :=
  .transRule (by rwa [ExtLftCtx.seal_seal]) (by rwa [ExtLftCtx.seal_seal])

/-- A shared mode is not `fnptr`. -/
theorem ExtSubtypeMode.IsShared.ne_fnptr {m : ExtSubtypeMode} (hm : m.IsShared) :
    m ≠ .fnptr := by
  rintro rfl
  rcases hm with h | ⟨ρ, h⟩
  · cases h
  · cases h

/-- The strict version of a shared mode is `shared-strict`. -/
theorem ExtSubtypeMode.IsShared.strict_eq {m : ExtSubtypeMode} (hm : m.IsShared) :
    m.strict = .sharedStrict := by
  rcases hm with rfl | ⟨ρ, rfl⟩
  · rfl
  · rfl

/-- **Context weakening for extended subtyping** with a fixed set of bindable
    lifetimes, provided the bindable lifetimes live in `Γ` stay live in `Γ'` and gain no
    new upper bound there.

    Both hypotheses are needed: `kill(Γ, β^?)` (ExtForgettable-MutableBorrow, below the
    `Γ` of ExtSubtype-Bot) keeps `Γ.exists ∩ kill(Γ.ctx, β^?).live`, which loses a bindable
    `γ` in the weaker context as soon as `γ` is killed there (`hlive`) or `Γ'.ctx ⊢ γ ≤ β`
    while `Γ.ctx ⊬ γ ≤ β` (`hle'`); the lifetime may then no longer be bound by a
    constructor below the forgotten borrow. -/
theorem ExtSubtype.mono_withExists {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (hle : Ctx.Le Γ.ctx Γ'.ctx) (hX : Γ'.exists = Γ.exists)
    (hY : Γ'.consumed = Γ.consumed)
    (hlive : ∀ γ ∈ Γ.exists, LftLive Γ.ctx γ → LftLive Γ'.ctx γ)
    (hle' : ∀ γ ∈ Γ.exists, ∀ β, LftLe Γ'.ctx (some γ) (some β) → LftLe Γ.ctx (some γ) (some β))
    (h : ExtSubtype D Δ Γ Α m τ τ') :
    ExtSubtype D Δ Γ' Α m τ τ' := by
  -- TODO(exadt-w3): induction on extended subtyping (mutually with extended
  -- forgettability), generalized to premise contexts whose bindable set grows and whose
  -- consumed set shrinks by the same lifetimes (the forbidden set is unchanged):
  -- `restrict(Γ, α^?)` keeps the `γ` with `Γ ⊢ α^? ≤ γ`, more of them in the weaker
  -- context; `kill(Γ, β^?)` keeps the same bindable lifetimes by `hlive` and `hle'`;
  -- `Split` distributes the larger set. Needs the mode-change lemmas of `ExtSubtype.mono`.
  sorry

/-- **Cut with binding on the left**: a derivation in `⟨Γ₀, X, ∅⟩`, which may bind
    the lifetimes of `X`, followed by a step in `ext(Γ₀)`, which binds nothing, whose
    target does not mention `X`. ExtSubtype-Trans seals both premises, so this is an
    admissibility property. -/
theorem ExtSubtype.trans_exists {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {X : Finset Lifetime} {Α : LftSet} {m : ExtSubtypeMode} {a b c : Value}
    (h₁ : ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m a b) (h₂ : ExtSubtype D Δ (.ext Γ₀) Α m b c)
    (hc : (⟨Γ₀, X, ∅⟩ : ExtLftCtx).NoForbidden c) :
    ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m a c := by
  -- TODO(exadt-w3): admissibility of the cut with binding on the left: induction on
  -- `h₁` (with ExtLftCtx.Split for the constructor rules: the bound lifetimes of `X`
  -- occur only in the source of `h₁`, the target `b` being compared in `ext(Γ₀)`);
  -- for `X = ∅` it is ExtSubtype-Trans (`ExtSubtype.trans_ext`).
  sorry

/-- **Context weakening for a pinned view**: a derivation in `⟨Γ₀, X, ∅⟩` with
    bindable lifetimes `X` has a counterpart in a weaker context `Γ₀'`, for some bindable
    set `X' ⊆ Γ₀'.live ∖ Γ₀'.frozen`, provided the lifetimes of `X` stay live and unfrozen
    in `Γ₀'` and gain no new upper bound there.

    Both hypotheses are needed: `Ctx.Le Γ₀ Γ₀'` may kill or freeze a lifetime of `X` that
    ExtSubtype-Cons-Adt binds (`hX'`), and `kill(Γ, β^?)` (ExtForgettable-MutableBorrow)
    keeps `Γ.exists ∩ kill(Γ.ctx, β^?).live`, which loses a lifetime `γ` of `X` as soon as
    `Γ₀' ⊢ γ ≤ β` while `Γ₀ ⊬ γ ≤ β` (`hle'`). -/
theorem ExtSubtype.mono_pinned {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ₀' : LftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} {X : Finset Lifetime} (hle : Ctx.Le Γ₀ Γ₀')
    (hX : X ⊆ Γ₀.live \ Γ₀.frozen) (hX' : X ⊆ Γ₀'.live \ Γ₀'.frozen)
    (hle' : ∀ γ ∈ X, ∀ β, LftLe Γ₀' (some γ) (some β) → LftLe Γ₀ (some γ) (some β))
    (h : ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m τ τ') :
    ∃ X' ⊆ Γ₀'.live \ Γ₀'.frozen, ExtSubtype D Δ ⟨Γ₀', X', ∅⟩ Α m τ τ' := by
  -- TODO(exadt-w3): take `X' = X` (`hX'`) and induct on extended subtyping (mutually with
  -- extended forgettability), as for `ExtSubtype.mono`, generalized to premise contexts
  -- whose bindable set grows and whose consumed set shrinks by the same lifetimes (the
  -- forbidden set is unchanged): `restrict(Γ, α^?)` keeps the `γ` with `Γ ⊢ α^? ≤ γ`, more
  -- of them in the weaker context; `kill(Γ, β^?)` keeps the same lifetimes of `X` by
  -- `hle'`. Needs the mode-change lemmas of `ExtSubtype.mono`.
  sorry

/-- **In a shared mode the enclosing shared-loan set is irrelevant**: the
    counterpart of `SubtypeM.shared_change_alpha`. The rules consulting `Α`
    (ExtSubtype-SharedLoan-Subsumed and the forgettability premises of ExtSubtype-Bot
    and ExtSubtype-MutableLoan-Right) are subsumed in a shared mode by
    ExtSubtype-Shared-SharedLoan-Left, ExtSubtype-Shared-Bot and
    ExtSubtype-Shared-MutableLoan-Right. -/
theorem ExtSubtype.shared_change_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value} (hm : m.IsShared)
    (h : ExtSubtype D Δ Γ Α m τ τ') (Α' : LftSet) :
    ExtSubtype D Δ Γ Α' m τ τ' := by
  suffices H : m.IsShared → ∀ Α' : LftSet, ExtSubtype D Δ Γ Α' m τ τ' from H hm Α'
  apply ExtSubtype.recSV
    (motive_1 := fun Γ Α m τ τ' _ => m.IsShared → ∀ Α' : LftSet, ExtSubtype D Δ Γ Α' m τ τ')
    (motive_2 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf _ _
    exact .refl he₀ he₁ hnf
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ hm₀ Α'
    exact .transRule (ih₀ hm₀ Α') (ih₁ hm₀ Α')
  case mutBorrow =>
    intro Γ _ _ _ _ α _ _ _ _ _ he₀ he₁ hge hnf hp _ _ ihc hm₀ Α'
    exact .mutBorrow he₀ he₁ hge hnf hp (ihc (ExtSubtypeMode.IsShared.strict_isShared hm₀) (LftSet.filterLe Γ.ctx α Α'))
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf hp _ _ _
    exact .shrBorrow he₀ he₁ hge hnf hp
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih hm₀ Α'
    exact .mutLoan he₀ he₁ hle hnf (ih (ExtSubtypeMode.IsShared.strict_isShared hm₀) Α')
  case resBorrow =>
    intro Γ _ _ _ _ _ _ β _ _ _ _ _ he₀ he₁ hle hge hnf _ hf ihp _ hm₀ Α'
    exact .resBorrow he₀ he₁ hle hge hnf (ihp (ExtSubtypeMode.IsShared.strict_isShared hm₀) (LftSet.filterLe Γ.ctx β Α')) hf
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf _ _
    exact .resBorrowActivate he₀ he₁ hne hdead hnf
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _ _
    exact .resBorrowRight he₀ he₁ hnf
  case resLoan =>
    intro Γ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf hp _ _ _ ihc ihf hm₀ Α'
    exact .resLoan he₀ he₁ hge hle hnf hp (ihc (ExtSubtypeMode.IsShared.strict_isShared hm₀) (LftSet.filterLe Γ.ctx α Α'))
      (ihf (ExtSubtypeMode.IsShared.strict_isShared hm₀) Α')
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hcf hforget _ _
    exact .resLoanActivate he₀ he₁ hne hdead hnf hcf hforget
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf _ _
    exact .resLoanDeadRight he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ _ β _ _ he₀ he₁ hle hnf _ ih hm₀ Α'
    exact .shrLoan he₀ he₁ hle hnf (ih hm₀ (insert β Α'))
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ih hm₀ Α'
    exact .sharedShrLoanLeft he₀ he₁ hm₀ (ih hm₀ Α')
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hm₀ Α'
    exact .box he₀ he₁ (ih hm₀ Α')
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc _ hm₀ _
    exact .sharedBot he₀ he₁ hm₀ (Compat.symm hc)
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih hm₀ Α'
    exact .mutLoanDeadLeft he₀ he₁ hne hdead (ih (ExtSubtypeMode.IsShared.strict_isShared hm₀) Α')
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih hm₀ Α'
    exact .shrLoanDeadLeft he₀ he₁ hne hdead (ih hm₀ Α')
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hnf _ _ ih hm₀ Α'
    have hp := ih (ExtSubtypeMode.IsShared.strict_isShared hm₀) Α'
    rw [(ExtSubtypeMode.IsShared.strict_eq hm₀)] at hp
    exact .sharedMutLoanRight he₀ he₁ hm₀ hnf hp
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hm₀ Α'
    exact .mutLoanSame he₀ he₁ hnf (ih (ExtSubtypeMode.IsShared.strict_isShared hm₀) Α')
  case shrLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hnf _ ih hm₀ Α'
    exact .shrLoanRight he₀ he₁ hnf (ih hm₀ (insert α Α'))
  case tuple =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlen hsplit hlenΓ _ ih hm₀ Α'
    exact .tuple he₀ he₁ hlen hsplit hlenΓ (fun i hi => ih i hi hm₀ Α')
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ hps _ _ _
    exact .adt he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ hps
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih hm₀ Α'
    exact .cons he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ (fun k hk => ih k hk hm₀ Α')
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hm₀ Α'
    exact .consAdt he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα hnfτ hf hlenυ hsplit
      hlenΓ (fun k hk hk' => ih k hk hk' hm₀ Α')
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hm₀ Α'
    exact .adtStruct he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα hnfτ hf hlenυ
      hsplit hlenΓ (fun k hk hk' => ih k hk hk' hm₀ Α')
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ''
      hδ hΓ''' hιlen hιlive hC hsat hargs hret _ _ _ _
    exact .fnPtr hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat
      hargs hret
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne _ _
    exact .symbolicElim he₀ he₁ hne
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih hm₀ Α'
    exact .symbolicSubtype he₀ he₁ hne (ih hm₀ Α')
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hm₀ Α'
    exact .ifThenElse he₀ he₁ (ih₀ hm₀ Α') (ih₁ hm₀ Α')
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh _ ih _ Α'
    exact .sharedShrLoanLeft he₀ he₁ hsh (ih hsh Α')
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hc _ _
    exact .sharedBot he₀ he₁ hsh hc
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh hnf _ ih _ Α'
    exact .sharedMutLoanRight he₀ he₁ hsh hnf (ih ExtSubtypeMode.isShared_sharedStrict Α')
  case sharedResLoan =>
    intro Γ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle hnf hp _ _ ihc ihf _ Α'
    exact .sharedResLoan he₀ he₁ hsh hge hle hnf hp
      (ihc ExtSubtypeMode.isShared_sharedStrict (LftSet.filterLe Γ.ctx α Α'))
      (ihf ExtSubtypeMode.isShared_sharedStrict Α')
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf _ _
    exact .sharedResLoanActivate he₀ he₁ hsh hdead hnf hpc hcf
  case mutBorrowExists =>
    intro Γ _ _ _ _ _ α β _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc hm₀ Α'
    exact .mutBorrowExists he₀ he₁ hmρ hge hnf hcp
      (ihc (ExtSubtypeMode.IsShared.cross_isShared hm₀ Γ.ctx β) (LftSet.filterLe Γ.ctx α Α'))
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hnf _ ih _ Α'
    exact .sharedMutLoanExists he₀ he₁ hmρ hle hnf (ih ExtSubtypeMode.isShared_sharedStrict Α')
  case sharedResLoanExists =>
    intro Γ _ _ _ _ _ α α' _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle hnf hcp _ _ ihc ihf hm₀ Α'
    exact .sharedResLoanExists he₀ he₁ hmρ hge hle hnf hcp
      (ihc (ExtSubtypeMode.IsShared.cross_isShared hm₀ Γ.ctx α') (LftSet.filterLe Γ.ctx α Α'))
      (ihf ExtSubtypeMode.isShared_sharedStrict Α')
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hge hnf hcp hcf _ _
    exact .sharedResBorrowExists he₀ he₁ hmρ hle hge hnf hcp hcf
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ hf _ _
    exact .sharedAdtStructView he₀ he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ hf
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ hnfρ hf hlenυ
      hsplit hlenΓ _ ih hm₀ Α'
    exact .sharedConsAdtView he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ hnfρ hf hlenυ hsplit
      hlenΓ (fun k hk hk' => ih k hk hk' hm₀ Α')
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial

private theorem toFree?_lift (a : Option Lifetime) :
    LftVar.toFree? (a >>= fun x => pure (LftVar.free x)) = a := by
  cases a with
  | none => rfl
  | some x => rfl

/-- The heads seen as a mutable borrow by an extended-subtyping target (proof-only, for
    `ExtSubtype.resBorrow_mutBorrow_dead`): a mutable borrow, a reserved borrow whose
    lifetime is dead, and loans (mutable or reserved: dead) or shared loans around such a head. -/
private def ResBorrowObs (Γ : LftCtx) : Value → Prop
  | .mutBorrow _ _ _ => True
  | .resBorrow α _ _ _ => LftDead Γ (LftVar.toFree? α)
  | .mutLoan α c => LftDead Γ (LftVar.toFree? α) ∧ ResBorrowObs Γ c
  | .shrLoan _ c => ResBorrowObs Γ c
  | .resLoan _ _ _ β f => LftDead Γ (LftVar.toFree? β) ∧ ResBorrowObs Γ f
  | _ => False

/-- `ResBorrowObs` is reflected by extended subtyping in the shared modes whose
    `shared-exists` lifetime is not dead. -/
private theorem ExtSubtype.resBorrowObs_backward {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {s t : Value} (h : ExtSubtype D Δ Γ Α m s t) :
    m.IsShared → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) →
    ResBorrowObs Γ.ctx t → ResBorrowObs Γ.ctx s := by
  apply ExtSubtype.recSV
    (motive_1 := fun Γ _ m s t _ => m.IsShared → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ.ctx ρ) →
      ResBorrowObs Γ.ctx t → ResBorrowObs Γ.ctx s)
    (motive_2 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _ hobs
    subst he₀ he₁
    exact hobs
  case literalValue =>
    intro _ _ _ _ _ _ _ he₁ _ _ hobs
    subst he₁
    simp only [Literal.Val.toType, ResBorrowObs] at hobs
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ hm hρ hobs
    exact ih₀ hm hρ (ih₁ hm hρ hobs)
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ _ _ _ _ _ _ _ _ _ _
    subst he₀
    trivial
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ _ ih hm _ hobs
    subst he₀ he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    exact ⟨hobs.1.leDead hle, ih (hm.strict_eq ▸ ExtSubtypeMode.isShared_sharedStrict)
      (fun ρ h => by rw [hm.strict_eq] at h; cases h) hobs.2⟩
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle _ _ _ _ _ _ _ _ hobs
    subst he₀ he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    exact hobs.leDead hle
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ _ _ hdead _ _ _ _
    subst he₀
    simp only [ResBorrowObs, toFree?_lift]
    exact hdead
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ _ _ _ _ _
    subst he₀
    trivial
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hle _ _ _ _ _ _ ihf hm _ hobs
    subst he₀ he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    exact ⟨hobs.1.leDead hle, ihf (hm.strict_eq ▸ ExtSubtypeMode.isShared_sharedStrict)
      (fun ρ h => by rw [hm.strict_eq] at h; cases h) hobs.2⟩
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ hobs
    subst he₀ he₁
    exact hobs
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _ hobs
    subst he₀ he₁
    exact hobs
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hm hρ hobs
    subst he₀ he₁
    exact ih hm hρ hobs
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ih hm hρ hobs
    subst he₀ he₁
    exact ih hm hρ hobs
  case box =>
    intro _ _ _ _ _ _ _ _ he₁ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case bot =>
    intro _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead _ ih hm _ hobs
    subst he₀ he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    exact ⟨hdead, ih (hm.strict_eq ▸ ExtSubtypeMode.isShared_sharedStrict)
      (fun ρ h => by rw [hm.strict_eq] at h; cases h) hobs⟩
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hm hρ hobs
    subst he₀ he₁
    exact ih hm hρ hobs
  case mutLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ _ _ _ ih hm _ hobs
    subst he₀ he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    have ih' := ih (hm.strict_eq ▸ ExtSubtypeMode.isShared_sharedStrict)
      (fun ρ h => by rw [hm.strict_eq] at h; cases h)
    rw [show (Γ.seal.kill α).ctx = Γ.ctx.kill α from rfl,
      LftCtx.kill_eq_of_dead hobs.1] at ih'
    exact ih' hobs.2
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm _ hobs
    subst he₀ he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    exact ih (hm.strict_eq ▸ ExtSubtypeMode.isShared_sharedStrict)
      (fun ρ h => by rw [hm.strict_eq] at h; cases h) hobs.2
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm hρ hobs
    subst he₀ he₁
    exact ih hm hρ hobs
  case tuple =>
    intro _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ hobs
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    simp only [ResBorrowObs] at hobs
  case symbolicElim =>
    intro _ _ _ _ _ _ _ _ he₁ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm hρ hobs
    subst he₀ he₁
    exact ih hm hρ hobs
  case sharedBot =>
    intro _ _ _ _ _ _ _ _ he₁ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case sharedMutLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ _ _ ih _ _ hobs
    subst he₀ he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    have ih' := ih (Or.inl rfl) (fun ρ h => by cases h)
    rw [show (Γ.seal.kill α).ctx = Γ.ctx.kill α from rfl,
      LftCtx.kill_eq_of_dead hobs.1] at ih'
    exact ih' hobs.2
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hle _ _ _ _ _ ihf _ _ hobs
    subst he₀ he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    exact ⟨hobs.1.leDead hle, ihf (Or.inl rfl) (fun ρ h => by cases h) hobs.2⟩
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ hobs
    subst he₀ he₁
    exact hobs
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ _ _ _ _ _ _ _ _ _ _
    subst he₀
    trivial
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₁ hmρ hle _ _ _ _ hρ hobs
    subst he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    exact absurd (hobs.1.leDead hle) (hρ _ hmρ)
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₁ hmρ _ hle _ _ _ _ _ _ _ hρ hobs
    subst he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    exact absurd (hobs.1.leDead hle) (hρ _ hmρ)
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₁ hmρ hle _ _ _ _ _ hρ hobs
    subst he₁
    simp only [ResBorrowObs, toFree?_lift] at hobs ⊢
    exact absurd (hobs.leDead hle) (hρ _ hmρ)
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hobs
    subst he₁
    simp only [ResBorrowObs] at hobs
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial

/-- **A reserved borrow is only seen as a mutable borrow once activated**: the
    counterpart of the first component of `SharedSubtype.resBorrow_view`, in the shared
    modes whose `shared-exists` lifetime is not dead (in `shared-exists(ρ^?)` with `ρ^?`
    dead, ExtSubtype-Shared-ReservedBorrow-Exists reaches a reserved borrow of any dead
    lifetime `ρ^? ≤ α'^?`, which ExtSubtype-ReservedBorrow-Activate then activates). -/
theorem ExtSubtype.resBorrow_mutBorrow_dead {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {α β : Option Lifetime} {γ : Lifetime}
    {p f promise current : Value} (hm : m.IsShared)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ₀ ρ)
    (h : ExtSubtype D Δ (.ext Γ₀) Α m (.resBorrow α p β f) (.mutBorrow (some γ) promise current)) :
    LftDead Γ₀ α := by
  have hobs := h.resBorrowObs_backward hm hρ trivial
  simp only [ResBorrowObs, toFree?_lift] at hobs
  exact hobs

private theorem Values.closed_congr' {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].Closed ↔ τs'[i].Closed) :
    Values.ClosedIn [] τs ↔ Values.ClosedIn [] τs' := by
  rw [Values.LC_iff, Values.LC_iff]
  constructor
  · intro hw w hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (h i (by omega)).mp (hw _ (List.getElem_mem (by omega)))
  · intro hw w hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (h i hi).mpr (hw _ (List.getElem_mem (by omega)))

private theorem Values.closed_congr_compat' {D : DeclCtx} (hD : D.WellFormed)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), Compat D τs[i] τs'[i]) :
    Values.ClosedIn [] τs ↔ Values.ClosedIn [] τs' :=
  Values.closed_congr' hlen (fun i hi => Compat.closed_iff hD (h i hi))

private theorem Values.closed_congr_fields {υs τf : List Value} (hlen : υs.length = τf.length)
    (h : ∀ k (hk : k < υs.length) (hk' : k < τf.length), υs[k].Closed ↔ τf[k].Closed) :
    Values.ClosedIn [] υs ↔ Values.ClosedIn [] τf :=
  Values.closed_congr' hlen (fun k hk => h k hk (by omega))

private theorem Values.closed_congr_fields' {τf υs : List Value} (hlen : τf.length = υs.length)
    (h : ∀ k (hk : k < υs.length) (hk' : k < τf.length), τf[k].Closed ↔ υs[k].Closed) :
    Values.ClosedIn [] τf ↔ Values.ClosedIn [] υs :=
  Values.closed_congr' hlen (fun k hk => h k (by omega) hk)

/-- The forgettability motive of `ExtSubtype.closed_iff`. -/
private def closedForgetMotive (v : Value) : Prop :=
  match v with
  | .mutBorrow _ τ_p τ_c => τ_c.Closed ↔ τ_p.Closed
  | _ => True

set_option hygiene false in
/-- Unfold the closedness of rule endpoints, whose lifetimes are free. -/
local macro "unfold_closed" : tactic => `(tactic|
  simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
    true_and, and_true] at *)

/-- **Extended subtyping preserves closedness**: the counterpart of
    `Subtype.closed_iff`. -/
theorem ExtSubtype.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') :
    τ.Closed ↔ τ'.Closed := by
  apply ExtSubtype.recAll (motive_1 := fun _ _ _ τ τ' _ => τ.Closed ↔ τ'.Closed)
    (motive_2 := fun _ _ _ τ τ' _ => τ.Closed ↔ τ'.Closed)
    (motive_3 := fun _ _ _ _ v _ => closedForgetMotive v) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _
    subst he₀ he₁
    exact Iff.rfl
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁
    subst he₀ he₁
    simp [Literal.Val.toType, Value.Closed, Value.ClosedIn]
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁
    exact ih₀.trans ih₁
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ihp ihc
    subst he₀ he₁
    unfold_closed
    exact and_congr ihp.symm ihc
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ihp ihf
    subst he₀ he₁
    unfold_closed
    exact and_congr ihp ihf.symm
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _
    subst he₀ he₁
    unfold_closed
    exact and_comm
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _
    subst he₀ he₁
    unfold_closed
    exact and_comm
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ ihp ihc ihf
    subst he₀ he₁
    unfold_closed
    exact and_congr ihp.symm (and_congr ihc ihf)
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ hcf _ ih
    subst he₀ he₁
    have hcf' := Compat.closed_iff hD hcf
    unfold_closed
    exact ⟨fun hw => hw.2.2, fun hw => ⟨ih.mp (hcf'.mpr hw), hcf'.mpr hw, hw⟩⟩
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ hpc hcf
    subst he₀ he₁
    have hp := Compat.closed_iff hD hpc
    have hc := Compat.closed_iff hD hcf
    unfold_closed
    exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc _ _
    subst he₀ he₁
    have hc' := Compat.closed_iff hD hc
    unfold_closed
    exact hc'.symm
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ih _
    subst he₀ he₁
    unfold_closed
    exact ih
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case tuple =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlen _ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact Values.closed_congr' hlen ih
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hlenτ _ _ _ _ ih
    subst he₀ he₁
    have hc := Values.closed_congr' hlenτ ih
    unfold_closed
    exact and_congr (iff_of_true (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)) hc
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hargs hlenυ _ _ _ ihf
    subst he₀ he₁
    have hargsIff := Values.closed_congr_compat' hD hlenτ hargs
    have hfieldsIff := Values.closed_congr' hlenυ ihf
    unfold_closed
    exact and_congr hargsIff hfieldsIff
  case consAdt =>
    intro _ _ _ _ _ T T_d n αs' τs τs' υs τf γs _ he₀ he₁ hd _ hlenτ hargs _ _ _ _ _ _ hf hlenυ
      _ _ _ ihf
    subst he₀ he₁
    have hlen : υs.length = τf.length := by
      rw [← hf]
      simpa [TypeDecl.fieldTypes] using hlenυ
    subst hf
    have hargsIff := Values.closed_congr_compat' hD hlenτ hargs
    have hfieldsIff := Values.closed_congr_fields hlen ihf
    unfold_closed
    exact ⟨fun h => ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, hargsIff.mp h.1⟩,
      fun h => ⟨hargsIff.mpr h.2, hfieldsIff.mpr
        (Values.LC_iff.mpr (TypeDecl.fieldTypes_closed hD hd (Values.LC_iff.mp h.2)))⟩⟩
  case adtStruct =>
    intro _ _ _ _ _ T T_d αs τs τs' υs τf γs _ he₀ he₁ hd _ _ hlenτ hargs _ _ _ _ _ hf hlenυ _ _
      _ ihf
    subst he₀ he₁
    have hlen : τf.length = υs.length := by
      rw [← hf]
      simpa [TypeDecl.fieldTypes] using hlenυ.symm
    subst hf
    have hargsIff := Values.closed_congr_compat' hD hlenτ hargs
    have hfieldsIff := Values.closed_congr_fields' hlen ihf
    unfold_closed
    exact ⟨fun h => ⟨hargsIff.mp h.2, hfieldsIff.mp
        (Values.LC_iff.mpr (TypeDecl.fieldTypes_closed hD hd (Values.LC_iff.mp h.2)))⟩,
      fun h => ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, hargsIff.mpr h.1⟩⟩
  case fnPtr =>
    intro _ _ _ _ _ _ τ_fn τ'_fn _ _ n n' _ _ τs τs' τ τ' _ _ _ _ _ _ hv₀ hv₁ hlen hfr hC' _ _ _
      hιlen _ hC _ _ _ ihargs ihret
    unfold Value.replaceDead at hv₀ hv₁
    simp only [Value.Closed]
    rw [← Value.closedIn_mapOptLifetimes_iff _ τ_fn, ← Value.closedIn_mapOptLifetimes_iff _ τ'_fn,
      hv₀, hv₁]
    have hγ := hfr.1
    have hCn := LftVarConstraint.closedIn_of_openBody hιlen hC
    have hCn' := LftVarConstraint.closedIn_of_openBody hγ hC'
    have hargs : Values.ClosedIn [n] τs ↔ Values.ClosedIn [n'] τs' := by
      rw [Values.LC_iff, Values.LC_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (Value.closedIn_iff_openBody hγ _).mpr ((ihargs i (by omega)).mpr
          ((Value.closedIn_iff_openBody hιlen _).mp (hw _ (List.getElem_mem (by omega)))))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (Value.closedIn_iff_openBody hιlen _).mpr ((ihargs i hi).mp
          ((Value.closedIn_iff_openBody hγ _).mp (hw _ (List.getElem_mem (by omega)))))
    have hret : τ.ClosedIn [n] ↔ τ'.ClosedIn [n'] :=
      (Value.closedIn_iff_openBody hιlen _).trans
        (ihret.trans (Value.closedIn_iff_openBody hγ _).symm)
    simp only [Value.ClosedIn]
    exact ⟨fun h => ⟨hCn', hargs.mp h.2.1, hret.mp h.2.2⟩,
      fun h => ⟨hCn, hargs.mpr h.2.1, hret.mpr h.2.2⟩⟩
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ _
    subst he₀ he₁
    simp [Value.Closed, Value.ClosedIn]
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _
    subst he₀ he₁
    exact Iff.rfl
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁
    subst he₀ he₁
    unfold_closed
    exact and_congr ih₀ ih₁
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc
    subst he₀ he₁
    have hc' := Compat.closed_iff hD hc
    unfold_closed
    exact hc'
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hp _ _ ihc ihf
    subst he₀ he₁
    have hp' := Compat.closed_iff hD hp
    unfold_closed
    exact and_congr hp' (and_congr ihc ihf)
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ hpc hcf
    subst he₀ he₁
    have hpc' := Compat.closed_iff hD hpc
    have hcf' := Compat.closed_iff hD hcf
    unfold_closed
    exact ⟨fun hw => hw.2.2, fun hf => ⟨hpc'.mpr (hcf'.mpr hf), hcf'.mpr hf, hf⟩⟩
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ hcp _ ihc
    subst he₀ he₁
    have hcp' := Compat.closed_iff hD hcp
    unfold_closed
    exact and_congr hcp' ihc
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ih
    subst he₀ he₁
    unfold_closed
    exact ih
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hcp _ _ ihc ihf
    subst he₀ he₁
    have hcp' := Compat.closed_iff hD hcp
    unfold_closed
    exact and_congr hcp' (and_congr ihc ihf)
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hcp hcf
    subst he₀ he₁
    have hcp' := Compat.closed_iff hD hcp
    have hcf' := Compat.closed_iff hD hcf
    unfold_closed
    exact and_congr hcp' hcf'
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hd _ _ _ _ _ _ hf
    subst he₀ he₁ hf
    unfold_closed
    exact ⟨fun h => ⟨h.2, Values.LC_iff.mpr (TypeDecl.fieldTypes_closed hD hd (Values.LC_iff.mp h.2))⟩,
      fun h => ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, h.1⟩⟩
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ T T_d n αs' τs τs' υs τf _ he₀ he₁ _ hd _ _ hlenτ hargs _ _ _ hf hlenυ _ _
      _ ihf
    subst he₀ he₁
    have hlen : υs.length = τf.length := by
      rw [← hf]
      simpa [TypeDecl.fieldTypes] using hlenυ
    subst hf
    have hargsIff := Values.closed_congr_compat' hD hlenτ hargs
    have hfieldsIff := Values.closed_congr_fields hlen ihf
    unfold_closed
    exact ⟨fun h => ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, hargsIff.mp h.1⟩,
      fun h => ⟨hargsIff.mpr h.2, hfieldsIff.mpr
        (Values.LC_iff.mpr (TypeDecl.fieldTypes_closed hD hd (Values.LC_iff.mp h.2)))⟩⟩
  case covariant =>
    intro _ _ _ _ _ ih
    exact ih
  case contravariant =>
    intro _ _ _ _ _ ih
    exact ih.symm
  case invariant =>
    intro _ _ _ _ _ _ ih _
    exact ih
  case fVar =>
    intros
    subst_vars
    trivial
  case fBox =>
    intros
    subst_vars
    trivial
  case fLit =>
    intros
    subst_vars
    trivial
  case fShrBorrow =>
    intros
    subst_vars
    trivial
  case fBot =>
    intros
    subst_vars
    trivial
  case fFnPtr =>
    intros
    subst_vars
    trivial
  case fTuple =>
    intros
    subst_vars
    trivial
  case fMutLoan =>
    intros
    subst_vars
    trivial
  case fShrLoan =>
    intros
    subst_vars
    trivial
  case fMutBorrow =>
    intro _ _ _ _ _ _ _ _ hv _ _ _ ih _
    subst hv
    exact ih
  case fResBorrow =>
    intros
    subst_vars
    trivial
  case fResLoan =>
    intros
    subst_vars
    trivial
  case fAdt =>
    intros
    subst_vars
    trivial
  case fCons =>
    intros
    subst_vars
    trivial
  case fConsExists =>
    intros
    subst_vars
    trivial
  case fStruct =>
    intros
    subst_vars
    trivial
  case fSymbolic =>
    intros
    subst_vars
    trivial
  case fIfThenElse =>
    intros
    subst_vars
    trivial

open private BorrowCheck.BC.wellFormedL_compat_of_both BorrowCheck.BC.resBorrow_wellFormedL_iff
  BorrowCheck.BC.resLoan_wellFormedL_compat BorrowCheck.BC.resBorrow_wellFormedL_compat
  BorrowCheck.BC.Compat.cons_of_wellFormedL BorrowCheck.BC.ifThenElse_wellFormedL_compat
  BorrowCheck.BC.wellFormedL_compat_of_mapOptLifetimes BorrowCheck.BC.fnPtr_wellFormedL_compat
  from BorrowCheck.BC.Proofs.SubstDecl

/-- The forgettability motive of `ExtSubtype.wellFormedL_compat`. -/
private def extWfForgetMotive (D : DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop :=
  match v with
  | .mutBorrow _ τ_p τ_c =>
      τ_c.Closed → τ_p.Closed →
      (τ_c.WellFormedL D Δ ↔ τ_p.WellFormedL D Δ) ∧
        (τ_c.WellFormedL D Δ → Compat D τ_c τ_p)
  | _ => True

/-- The field types of a constructor at two instantiations of its existential
    lifetimes are compatible, for well-formed closed type arguments. -/
private theorem fieldTypes_compat_exists {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d)
    {αs γs γs' : List (Option Lifetime)} {τs : List Value}
    (hlenτ : T_d.typeVars.length = τs.length)
    (hw : ∀ v ∈ τs, v.WellFormedL D Δ) (hc : ∀ v ∈ τs, v.Closed)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs γs).length)
    (hk' : k < (T_d.fieldTypes n αs τs γs').length) :
    Compat D (T_d.fieldTypes n αs τs γs)[k] (T_d.fieldTypes n αs τs γs')[k] :=
  TypeDecl.fieldTypes_compat_of_args hD hd hlenτ rfl
    (fun v hv => (hw v hv).toLayout (hc v hv)) (fun v hv => (hw v hv).toLayout (hc v hv))
    (fun _ _ => .refl rfl) k hk hk'

/-- The constructor-folding step of `ExtSubtype.wellFormedL_compat`: a constructor
    application and an ADT whose fields are related to the field types at some
    instantiation `γ?⃗` of the existential lifetimes. -/
private theorem consAdt_wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} {αs' γs : List (Option Lifetime)}
    {τs τs' υs : List Value} (hd : D.HasTypeDecl T T_d)
    (hlenα : αs'.length = T_d.lifetimes.length) (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length)
    (hlenυ : υs.length = (T_d.ctor n).fields.length)
    (hc₀ : (Value.cons T n τs υs).Closed)
    (hc₁ : (Value.adt T (αs'.map LftVar.ofOpt) τs').Closed)
    (ihf : ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes n αs' τs' γs).length),
      (υs[k].WellFormedL D Δ ↔ (T_d.fieldTypes n αs' τs' γs)[k].WellFormedL D Δ) ∧
        (υs[k].WellFormedL D Δ → Compat D υs[k] (T_d.fieldTypes n αs' τs' γs)[k])) :
    ((Value.cons T n τs υs).WellFormedL D Δ ↔
      (Value.adt T (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ) ∧
    ((Value.cons T n τs υs).WellFormedL D Δ →
      Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs')) := by
  have hτc : ∀ v ∈ τs, v.Closed := by
    have h := hc₀
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at h
    exact h.1
  have hτc' : ∀ v ∈ τs', v.Closed := by
    have h := hc₁
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at h
    exact h.2
  have hlenF : ∀ γs₀ : List (Option Lifetime),
      (T_d.fieldTypes n αs' τs' γs₀).length = υs.length := by
    intro γs₀
    simp [TypeDecl.fieldTypes, hlenυ]
  have build : (T_d.typeVars.length = τs'.length) → (∀ v ∈ τs', v.WellFormedL D Δ) →
      (∀ k (hk : k < υs.length), υs[k].WellFormedL D Δ) →
      Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
    intro hlenτ' hw' hυ
    refine .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl (hlenF _).symm (fun k hk => ?_)
    have hk' : k < (T_d.fieldTypes n αs' τs' γs).length := by rw [hlenF]; exact hk
    exact ((ihf k hk hk').2 (hυ k hk)).trans
      (fieldTypes_compat_exists hD hd hlenτ' hw' hτc' k hk' (by rw [hlenF]; exact hk))
  have fwd : (Value.cons T n τs υs).WellFormedL D Δ →
      Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
    intro hw
    obtain ⟨hτw, ⟨T_d', hd', hlenτd, -⟩, hυw⟩ := Value.WellFormedL.cons_iff.mp hw
    obtain rfl := hd.unique hd'
    refine build (hlenτd.trans hlenτ) (fun v hv => ?_) (fun k hk => hυw _ (List.getElem_mem hk))
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact (Compat.wellFormedL_iff hD (hargs j (by omega)) (hτc _ (List.getElem_mem (by omega)))).mp
      (hτw _ (List.getElem_mem (by omega)))
  have bwd : (Value.adt T (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ →
      Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
    intro hw
    obtain ⟨⟨T_d', hd', -, hlenτd⟩, hτw'⟩ := Value.WellFormedL.adt_iff.mp hw
    obtain rfl := hd.unique hd'
    refine build hlenτd hτw' (fun k hk => ?_)
    have hk' : k < (T_d.fieldTypes n αs' τs' γs).length := by rw [hlenF]; exact hk
    exact (ihf k hk hk').1.mpr (TypeDecl.fieldTypes_wellFormedL hD hd hw k hk'
      (Values.LC_iff.mpr hτc'))
  exact wellFormedL_compat_of_both hD hc₀ fwd bwd

/-- **Extended subtyping preserves well-formedness, and relates well-formed types to
    compatible ones** (closed world): the counterpart of `SubtypeM.wellFormedL_compat`. -/
theorem ExtSubtype.wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') (hc : τ.Closed := by lcv_close) :
    (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧ (τ.WellFormedL D Δ → Compat D τ τ') := by
  suffices H : τ.Closed → τ'.Closed →
      (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧ (τ.WellFormedL D Δ → Compat D τ τ') from
    H hc ((h.closed_iff hD).mp hc)
  apply ExtSubtype.recAll
    (motive_1 := fun _ _ _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧ (v₀.WellFormedL D Δ → Compat D v₀ v₁))
    (motive_2 := fun _ _ _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧ (v₀.WellFormedL D Δ → Compat D v₀ v₁))
    (motive_3 := fun _ _ _ _ v _ => extWfForgetMotive D Δ v) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _
    subst he₀ he₁
    exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ hc₀ _
    have hcl : Compat D _ _ := .literalValue he₀ he₁
    exact ⟨hcl.wellFormedL_iff hD hc₀, fun _ => hcl⟩
  case transRule =>
    intro _ _ _ _ _ _ h₀ _ ih₀ ih₁ hc₀ hc₁
    have hcm := (ExtSubtype.closed_iff hD h₀).mp hc₀
    have ih₀ := ih₀ hc₀ hcm
    have ih₁ := ih₁ hcm hc₁
    exact ⟨ih₀.1.trans ih₁.1, fun hw => (ih₀.2 hw).trans (ih₁.2 (ih₀.1.mp hw))⟩
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ihp ihc hc₀ hc₁
    subst he₀ he₁
    have ihp := ihp (by lcv_close) (by lcv_close)
    have ihc := ihc (by lcv_close) (by lcv_close)
    refine ⟨?_, fun hw => ?_⟩
    · simp only [Value.WellFormedL.mutBorrow_iff]
      constructor
      · intro hw
        have hp' := ihp.1.mpr hw.2.1
        exact ⟨(ihp.2 hp').trans (hw.1.trans (ihc.2 hw.2.2)), hp', ihc.1.mp hw.2.2⟩
      · intro hw
        have hpc := ihp.2 hw.2.1
        have hcc := ihc.2 (ihc.1.mpr hw.2.2)
        exact ⟨hpc.symm.trans (hw.1.trans hcc.symm), ihp.1.mp hw.2.1, ihc.1.mpr hw.2.2⟩
    · rw [Value.WellFormedL.mutBorrow_iff] at hw
      exact .mutBorrow rfl rfl (ihp.2 (ihp.1.mpr hw.2.1)).symm (ihc.2 hw.2.2)
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simpa only [Value.WellFormedL.shrBorrow_iff] using ih.1,
      fun hw => .shrBorrow rfl rfl (ih.2 (Value.WellFormedL.shrBorrow_iff.mp hw))⟩
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    refine ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1, fun hw => ?_⟩
    exact .mutLoan rfl ((ih.2 (Value.WellFormedL.mutLoan_iff.mp hw)).trans
      (Compat.mutLoan rfl (.refl rfl)).symm)
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ihp ihf hc₀ hc₁
    subst he₀ he₁
    have ihp := ihp (by lcv_close) (by lcv_close)
    have ihf := ihf (by lcv_close) (by lcv_close)
    exact resBorrow_wellFormedL_compat hD hc₀ ihp
      ⟨ihf.1.symm, fun hw => (ihf.2 (ihf.1.mpr hw)).symm⟩
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _
    subst he₀ he₁
    exact ⟨resBorrow_wellFormedL_iff, fun _ => .resBorrow rfl (.refl rfl)⟩
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _
    subst he₀ he₁
    exact ⟨resBorrow_wellFormedL_iff.symm, fun _ => .symm (.resBorrow rfl (.refl rfl))⟩
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ ihp ihc ihf hc₀ hc₁
    subst he₀ he₁
    have ihp := ihp (by lcv_close) (by lcv_close)
    have ihc := ihc (by lcv_close) (by lcv_close)
    have ihf := ihf (by lcv_close) (by lcv_close)
    exact resLoan_wellFormedL_compat
      ⟨ihp.1.symm, fun hw => (ihp.2 (ihp.1.mpr hw)).symm⟩ ihc ihf
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ hcf _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hw
      exact Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2
    · intro hw
      have hwf := Value.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf (by lcv_close)).mpr hwf
      have hpc := (ih.2 hwc).symm
      exact Value.WellFormedL.resLoan_iff.mpr ⟨hpc, hpc.trans hcf, ih.1.mp hwc, hwc, hwf⟩
    · intro hw
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .resLoan rfl hr.1 hcf (.trans (hr.1.symm.trans hr.2.1)
        (.symm (.mutLoan rfl (.refl rfl))))
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ hpc hcf hc₀ _
    subst he₀ he₁
    exact ⟨Compat.wellFormedL_iff hD (.mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))) hc₀,
      fun _ => .mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))⟩
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    refine ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1, fun hw => ?_⟩
    exact .shrLoan rfl ((ih.2 (Value.WellFormedL.shrLoan_iff.mp hw)).trans
      (Compat.shrLoan rfl (.refl rfl)).symm)
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
      fun hw => .shrLoan rfl (ih.2 (Value.WellFormedL.shrLoan_iff.mp hw))⟩
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simpa only [Value.WellFormedL.box_iff] using ih.1,
      fun hw => .box rfl rfl (ih.2 (Value.WellFormedL.box_iff.mp hw))⟩
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc _ _ hc₀ _
    subst he₀ he₁
    exact ⟨by simpa only [Value.WellFormedL.bot_iff]
        using (Compat.wellFormedL_iff hD hc (by lcv_close)).symm,
      fun _ => (Compat.bot rfl hc).symm⟩
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
      fun hw => .mutLoan rfl (ih.2 (Value.WellFormedL.mutLoan_iff.mp hw))⟩
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
      fun hw => .shrLoan rfl (ih.2 (Value.WellFormedL.shrLoan_iff.mp hw))⟩
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ih _ hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
      fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
      fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
      fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case tuple =>
    intro _ _ _ _ _ τs τs' _ he₀ he₁ hlen _ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := fun k hk => ih k hk (by lcv_close) (by lcv_close)
    refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
      (ih i hi).2 (Value.WellFormedL.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
    simp only [Value.WellFormedL.tuple_iff]
    constructor
    · intro hw w hw'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
      exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
    · intro hw w hw'
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
      exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  case adt =>
    intro _ _ _ _ _ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ _ _ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := fun k hk => ih k hk (by lcv_close) (by lcv_close)
    refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
      (ih j hj).2 ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj)))⟩
    simp only [Value.WellFormedL.adt_iff, List.length_map]
    constructor
    · rintro ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwf⟩
      obtain rfl := hd.unique hd'
      refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
      exact (ih j (by omega)).1.mp (hwf _ (List.getElem_mem (by omega)))
    · rintro ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwf⟩
      obtain rfl := hd.unique hd'
      refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
      exact (ih j hj).1.mpr (hwf _ (List.getElem_mem (by omega)))
  case cons =>
    intro _ _ _ _ _ T n τs τs' υs υs' _ he₀ he₁ hlenτ hargs hlenυ _ _ _ ihf hc₀ hc₁
    subst he₀ he₁
    have ihf := fun k hk => ihf k hk (by lcv_close) (by lcv_close)
    have fwd : (Value.cons T n τs υs).WellFormedL D Δ →
        Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
      intro hw
      exact Compat.cons_of_wellFormedL hw hlenτ hargs hlenυ (fun k hk =>
        (ihf k hk).2 ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
    have bwd : (Value.cons T n τs' υs').WellFormedL D Δ →
        Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
      intro hw
      apply Compat.symm
      refine Compat.cons_of_wellFormedL hw hlenτ.symm
        (fun j hj => (hargs j (by omega)).symm) hlenυ.symm ?_
      intro k hk
      have hwk := (ihf k (by omega)).1.mpr
        ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
      exact ((ihf k (by omega)).2 hwk).symm
    exact wellFormedL_compat_of_both hD hc₀ fwd bwd
  case consAdt =>
    intro _ _ _ _ _ T T_d n αs' τs τs' υs τf γs _ he₀ he₁ hd hlenα hlenτ hargs hn _ _ _ _ _
      hf hlenυ _ _ _ ihf hc₀ hc₁
    subst he₀ he₁ hf
    have hτc' : ∀ v ∈ τs', v.Closed := by
      have h := hc₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at h
      exact h.2
    exact consAdt_wellFormedL_compat hD hd hlenα hlenτ hargs hn hlenυ hc₀ hc₁
      (fun k hk hk' => ihf k hk hk' (by lcv_close)
        (TypeDecl.fieldTypes_closed hD hd hτc' _ (List.getElem_mem hk')))
  case adtStruct =>
    intro _ _ _ _ _ T T_d αs τs τs' υs τf γs _ he₀ he₁ hd hlenα hone hlenτ hargs _ _ _ _ _
      hf hlenυ _ _ _ ihf hc₀ hc₁
    subst he₀ he₁ hf
    have hτc : ∀ v ∈ τs, v.Closed := by
      have h := hc₀
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at h
      exact h.2
    have hsym := consAdt_wellFormedL_compat (Δ := Δ) (υs := υs) (γs := γs.map some) hD hd
      hlenα hlenτ.symm (fun j hj => (hargs j (by omega)).symm) (by omega) hlenυ hc₁ hc₀
      (fun k hk hk' => by
        have ih := ihf k hk hk' (TypeDecl.fieldTypes_closed hD hd hτc _ (List.getElem_mem hk'))
          (by lcv_close)
        exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩)
    exact ⟨hsym.1.symm, fun hw => (hsym.2 (hsym.1.mpr hw)).symm⟩
  case fnPtr =>
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ _ n n' C C' τs τs' τ τ' βs ιs _ _ _ _ hv₀ hv₁ hlen hfr hC' _ _
      _ hιlen _ hC _ _ _ ihargs ihret hc₀ hc₁
    unfold Value.replaceDead at hv₀ hv₁
    refine wellFormedL_compat_of_mapOptLifetimes (g := Γ.ctx.substDead γ) hD hc₀ hc₁ ?_
    have hm₀ : (Value.fnPtr n C τs τ).Closed := hv₀ ▸ Value.LC_mapOptLifetimes _ _ hc₀
    have hm₁ : (Value.fnPtr n' C' τs' τ').Closed := hv₁ ▸ Value.LC_mapOptLifetimes _ _ hc₁
    rw [hv₀, hv₁]
    have hγl : (βs.map some).length = n' := by simp [hfr.1]
    have hιl : (ιs.map some).length = n := by simp [hιlen]
    have hc₀' := hm₀
    have hc₁' := hm₁
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc₀' hc₁'
    have ihargs := fun k (hk : k < τs.length) => ihargs k hk
      (Value.LC_openLft hγl _ [] (hc₁'.2.1 _ (List.getElem_mem (by omega))))
      (Value.LC_openLft hιl _ [] (hc₀'.2.1 _ (List.getElem_mem hk)))
    have ihret := ihret (Value.LC_openLft hιl τ [] hc₀'.2.2) (Value.LC_openLft hγl τ' [] hc₁'.2.2)
    exact fnPtr_wellFormedL_compat hD hfr.1 hιlen hlen hm₀ hm₁ hC hC' ihargs ihret
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _
    subst he₀ he₁
    exact ⟨by simp, fun _ => .symbolic rfl (.refl rfl)⟩
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih _ _
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simp, fun _ => .symbolic rfl
      ((ih.2 (by simp)).trans (Compat.symbolic rfl (.refl rfl)).symm)⟩
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hc₀ hc₁
    subst he₀ he₁
    have ih₀ := ih₀ (by lcv_close) (by lcv_close)
    have ih₁ := ih₁ (by lcv_close) (by lcv_close)
    exact ifThenElse_wellFormedL_compat ih₀ ih₁
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
      fun hw => .shrLoan rfl (ih.2 (Value.WellFormedL.shrLoan_iff.mp hw))⟩
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc hc₀ _
    subst he₀ he₁
    exact ⟨by simpa only [Value.WellFormedL.bot_iff] using Compat.wellFormedL_iff hD hc hc₀,
      fun _ => (Compat.bot rfl hc.symm).symm⟩
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
      fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hp _ _ ihc ihf hc₀ hc₁
    subst he₀ he₁
    have ihc := ihc (by lcv_close) (by lcv_close)
    have ihf := ihf (by lcv_close) (by lcv_close)
    exact resLoan_wellFormedL_compat
      ⟨Compat.wellFormedL_iff hD hp (by lcv_close), fun _ => hp⟩ ihc ihf
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ hpc hcf hc₀ hc₁
    subst he₀ he₁
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hw
      exact Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2
    · intro hw
      have hwf := Value.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf (by lcv_close)).mpr hwf
      exact Value.WellFormedL.resLoan_iff.mpr
        ⟨hpc, hpc.trans hcf, (Compat.wellFormedL_iff hD hpc (by lcv_close)).mpr hwc, hwc, hwf⟩
    · intro hw
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .resLoan rfl hpc hcf (.trans (hr.1.symm.trans hr.2.1)
        (.symm (.mutLoan rfl (.refl rfl))))
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ hcp _ ihc hc₀ hc₁
    subst he₀ he₁
    have ihc := ihc (by lcv_close) (by lcv_close)
    have hcpw := Compat.wellFormedL_iff (Δ := Δ) hD hcp (by lcv_close)
    refine ⟨?_, fun hw => ?_⟩
    · simp only [Value.WellFormedL.mutBorrow_iff]
      constructor
      · intro hw
        exact ⟨hcp.symm.trans (hw.1.trans (ihc.2 hw.2.2)), hcpw.mp hw.2.1, ihc.1.mp hw.2.2⟩
      · intro hw
        have hcc := ihc.2 (ihc.1.mpr hw.2.2)
        exact ⟨hcp.trans (hw.1.trans hcc.symm), hcpw.mpr hw.2.1, ihc.1.mpr hw.2.2⟩
    · rw [Value.WellFormedL.mutBorrow_iff] at hw
      exact .mutBorrow rfl rfl hcp (ihc.2 hw.2.2)
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ih hc₀ hc₁
    subst he₀ he₁
    have ih := ih (by lcv_close) (by lcv_close)
    refine ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1, fun hw => ?_⟩
    exact .mutLoan rfl ((ih.2 (Value.WellFormedL.mutLoan_iff.mp hw)).trans
      (Compat.mutLoan rfl (.refl rfl)).symm)
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hcp _ _ ihc ihf hc₀ hc₁
    subst he₀ he₁
    have ihc := ihc (by lcv_close) (by lcv_close)
    have ihf := ihf (by lcv_close) (by lcv_close)
    exact resLoan_wellFormedL_compat
      ⟨Compat.wellFormedL_iff hD hcp (by lcv_close), fun _ => hcp⟩ ihc ihf
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hcp hcf hc₀ _
    subst he₀ he₁
    exact resBorrow_wellFormedL_compat hD hc₀
      ⟨Compat.wellFormedL_iff hD hcp (by lcv_close), fun _ => hcp⟩
      ⟨Compat.wellFormedL_iff hD hcf (by lcv_close), fun _ => hcf⟩
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ T T_d αs τs _ he₀ he₁ _ hd hone hlenα _ _ _ _ hf hc₀ hc₁
    subst he₀ he₁ hf
    have hτc : ∀ v ∈ τs, v.Closed := by
      have h := hc₀
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at h
      exact h.2
    have hsym := consAdt_wellFormedL_compat (Δ := Δ) (n := 0) (τs := τs) (γs := T_d.existsArgs 0 _)
      hD hd hlenα rfl (fun _ _ => .refl rfl) (by omega) (by simp [TypeDecl.fieldTypes]) hc₁ hc₀
      (fun k hk _ => ⟨Iff.rfl, fun _ => .refl rfl⟩)
    exact ⟨hsym.1.symm, fun hw => (hsym.2 (hsym.1.mpr hw)).symm⟩
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ T T_d n αs' τs τs' υs τf _ he₀ he₁ _ hd hn hlenα hlenτ hargs _ _ _ hf hlenυ
      _ _ _ ihf hc₀ hc₁
    subst he₀ he₁ hf
    have hτc' : ∀ v ∈ τs', v.Closed := by
      have h := hc₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at h
      exact h.2
    exact consAdt_wellFormedL_compat hD hd hlenα hlenτ hargs hn hlenυ hc₀ hc₁
      (fun k hk hk' => ihf k hk hk' (by lcv_close)
        (TypeDecl.fieldTypes_closed hD hd hτc' _ (List.getElem_mem hk')))
  case covariant =>
    intro _ _ _ _ _ ih
    exact ih
  case contravariant =>
    intro _ _ _ _ _ ih hc hc'
    have ih := ih hc' hc
    exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case invariant =>
    intro _ _ _ _ _ _ ih _
    exact ih
  case fVar =>
    intros
    subst_vars
    trivial
  case fBox =>
    intros
    subst_vars
    trivial
  case fLit =>
    intros
    subst_vars
    trivial
  case fShrBorrow =>
    intros
    subst_vars
    trivial
  case fBot =>
    intros
    subst_vars
    trivial
  case fFnPtr =>
    intros
    subst_vars
    trivial
  case fTuple =>
    intros
    subst_vars
    trivial
  case fMutLoan =>
    intros
    subst_vars
    trivial
  case fShrLoan =>
    intros
    subst_vars
    trivial
  case fMutBorrow =>
    intro _ _ _ _ _ _ _ _ hv _ _ _ ih _
    subst hv
    exact ih
  case fResBorrow =>
    intros
    subst_vars
    trivial
  case fResLoan =>
    intros
    subst_vars
    trivial
  case fAdt =>
    intros
    subst_vars
    trivial
  case fCons =>
    intros
    subst_vars
    trivial
  case fConsExists =>
    intros
    subst_vars
    trivial
  case fStruct =>
    intros
    subst_vars
    trivial
  case fSymbolic =>
    intros
    subst_vars
    trivial
  case fIfThenElse =>
    intros
    subst_vars
    trivial

/-- **Extended subtyping preserves well-formedness** (closed world): the
    counterpart of `Subtype.wellFormedL_iff`. -/
theorem ExtSubtype.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') (hc : τ.Closed := by lcv_close) :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ :=
  (h.wellFormedL_compat hD hc).1

/-- The extended mode corresponding to a mode of subtyping: `shared` is
    `shared-strict` (`doc/BC/07-extended-subtyping.typ`, § Modes). -/
def SubtypeMode.toExt : SubtypeMode → ExtSubtypeMode
  | .regular => .regular
  | .shared => .sharedStrict
  | .fnptr => .fnptr

/-- **The `shared-strict` mode is the most restrictive shared mode**: every
    derivation in `shared-strict` is a derivation in any shared mode. -/
theorem ExtSubtype.strict_to_shared {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value} (hm : m.IsShared)
    (h : ExtSubtype D Δ Γ Α .sharedStrict τ τ') :
    ExtSubtype D Δ Γ Α m τ τ' := by
  have hstr := hm.strict_eq
  have hS : ∀ {Γ : ExtLftCtx} {Α : LftSet} {a b : Value},
      ExtSubtype D Δ Γ Α .sharedStrict a b → ExtSubtype D Δ Γ Α m.strict a b := by
    intro _ _ _ _ hab
    rw [hstr]
    exact hab
  have hshare : ∀ β : Option Lifetime,
      ExtSubtypeMode.sharedStrict.share β = m.share β := by
    intro β
    rw [ExtSubtypeMode.isShared_sharedStrict.share_eq, hm.share_eq]
  have hne := hm.ne_fnptr
  suffices H : ExtSubtypeMode.sharedStrict = .sharedStrict → ExtSubtype D Δ Γ Α m τ τ' from
    H rfl
  apply ExtSubtype.recSV
    (motive_1 := fun Γ Α m₀ τ τ' _ => m₀ = .sharedStrict → ExtSubtype D Δ Γ Α m τ τ')
    (motive_2 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf _
    exact .refl he₀ he₁ hnf
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ hm₀
    exact .transRule (ih₀ hm₀) (ih₁ hm₀)
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf hp hc _ _ hm₀
    subst hm₀
    exact .mutBorrow he₀ he₁ hge hnf (hS hp) (hS hc)
  case shrBorrow =>
    intro _ _ _ _ _ _ β _ _ he₀ he₁ hge hnf hp _ hm₀
    subst hm₀
    exact .shrBorrow he₀ he₁ hge hnf (by rw [← hshare β]; exact hp)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf hp _ hm₀
    subst hm₀
    exact .mutLoan he₀ he₁ hle hnf (hS hp)
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hge hnf hp hf _ _ hm₀
    subst hm₀
    exact .resBorrow he₀ he₁ hle hge hnf (hS hp) (hS hf)
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf _
    exact .resBorrowActivate he₀ he₁ hne hdead hnf
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _
    exact .resBorrowRight he₀ he₁ hnf
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf hp hc hf _ _ _ hm₀
    subst hm₀
    exact .resLoan he₀ he₁ hge hle hnf (hS hp) (hS hc) (hS hf)
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf hcf hforget _
    exact .resLoanActivate he₀ he₁ hne hdead hnf hcf hforget
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf hnfp hnfc hpc hcf _
    exact .resLoanDeadRight he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih hm₀
    exact .shrLoan he₀ he₁ hle hnf (ih hm₀)
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ hβ hle hnf _ ih hm₀
    exact .shrLoanSubsumed he₀ he₁ hne hβ hle hnf (ih hm₀)
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hm₀
    exact .box he₀ he₁ (ih hm₀)
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hforget hc _ _
    exact .bot he₀ he₁ hforget hc (fun h => absurd h hne)
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hp _ hm₀
    subst hm₀
    exact .mutLoanDeadLeft he₀ he₁ hne hdead (hS hp)
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead _ ih hm₀
    exact .shrLoanDeadLeft he₀ he₁ hne hdead (ih hm₀)
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hnf hp hforget _ hm₀
    subst hm₀
    exact .mutLoanRight he₀ he₁ hne hnf (hS hp) hforget
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf hp _ hm₀
    subst hm₀
    exact .mutLoanSame he₀ he₁ hnf (hS hp)
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hm₀
    exact .shrLoanRight he₀ he₁ hnf (ih hm₀)
  case tuple =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlen hsplit hlenΓ _ ih hm₀
    exact .tuple he₀ he₁ hlen hsplit hlenΓ (fun i hi => ih i hi hm₀)
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ hps _ hm₀
    subst hm₀
    exact .adt he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ (by rw [hstr]; exact hps)
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih hm₀
    exact .cons he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ (fun k hk => ih k hk hm₀)
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hm₀
    exact .consAdt he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα hnfτ hf hlenυ hsplit
      hlenΓ (fun k hk hk' => ih k hk hk' hm₀)
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hm₀
    exact .adtStruct he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα hnfτ hf hlenυ
      hsplit hlenΓ (fun k hk hk' => ih k hk hk' hm₀)
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ''
      hδ hΓ''' hιlen hιlive hC hsat hargs hret _ _ _
    exact .fnPtr hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat
      hargs hret
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _
    exact .symbolicElim he₀ he₁ hne
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm₀
    exact .symbolicSubtype he₀ he₁ hne (ih hm₀)
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hm₀
    exact .ifThenElse he₀ he₁ (ih₀ hm₀) (ih₁ hm₀)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm₀
    exact .sharedShrLoanLeft he₀ he₁ hm (ih hm₀)
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc _
    exact .sharedBot he₀ he₁ hm hc
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hnf hp _ _
    exact .sharedMutLoanRight he₀ he₁ hm hnf hp
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hge hle hnf hp hc hf _ _ _
    exact .sharedResLoan he₀ he₁ hm hge hle hnf hp hc hf
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf hpc hcf _
    exact .sharedResLoanActivate he₀ he₁ hm hdead hnf hpc hcf
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial

/-- Killing a lifetime in `ext(Γ₀)` is `ext(kill(Γ₀, α))`. -/
theorem ExtLftCtx.kill_ext (Γ₀ : LftCtx) (α : Option Lifetime) :
    (ExtLftCtx.ext Γ₀).kill α = .ext (Γ₀.kill α) := by
  simp [ExtLftCtx.kill, ExtLftCtx.ext]

theorem ExtLftCtx.ext_lifetimes (Γ₀ : LftCtx) :
    (ExtLftCtx.ext Γ₀).lifetimes = Γ₀.lifetimes := by
  simp [ExtLftCtx.lifetimes, ExtLftCtx.ext]

theorem ExtLftCtx.freshBelow_ext (Γ₀ : LftCtx) (γ : Lifetime) :
    (ExtLftCtx.ext Γ₀).freshBelow γ = .ext (Γ₀.freshBelow γ) := rfl

theorem ExtLftCtx.extend_ext (Γ₀ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) :
    (ExtLftCtx.ext Γ₀).extend βs C = .ext (Γ₀.extend βs C) := by
  simp [ExtLftCtx.extend, ExtLftCtx.ext]

/-- A context in which no lifetime may be bound splits into copies of itself. -/
theorem ExtLftCtx.split_replicate {Γ : ExtLftCtx} (hX : Γ.exists = ∅) (n : Nat) :
    Γ.Split (List.replicate n Γ) := by
  refine ⟨fun k => by simp, ?_, fun k j _ => by simp [hX], fun k => by simp [hX]⟩
  ext x
  simp [hX]

/-- `ext(Γ₀)` with no lifetime bound by a constructor is `ext(Γ₀)`. -/
theorem ExtLftCtx.ext_withExists_nil (Γ₀ : LftCtx) :
    (ExtLftCtx.ext Γ₀).withExists ((ExtLftCtx.ext Γ₀).exists \ ([] : List Lifetime).toFinset) =
      .ext Γ₀ := by
  simp [ExtLftCtx.withExists, ExtLftCtx.ext]

/-- The extended modes of subtyping are their own strict versions. -/
theorem SubtypeMode.toExt_strict (m : SubtypeMode) : m.toExt.strict = m.toExt := by
  cases m with
  | regular => rfl
  | shared => rfl
  | fnptr => rfl

/-- The mode of an ADT argument commutes with the extension of modes. -/
theorem TypeDecl.adtMode_toExt (T_d : TypeDecl) (j : Nat) (m : SubtypeMode) :
    (T_d.adtMode j m).toExt = T_d.extAdtMode j m.toExt.strict := by
  rw [SubtypeMode.toExt_strict]
  unfold TypeDecl.adtMode TypeDecl.extAdtMode
  split_ifs
  · rfl
  · rfl

/-- Subtyping, its variance-indexed version and forgettability are their extended
    counterparts in `ext(Γ)` (forgettability for any forgotten lifetime `μ^?`: in
    `ext(Γ)` no constructor binds a lifetime, so `μ^?` is never read). -/
theorem subtypeBlock_toExt {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Value}
      (_ : SubtypeM D Δ Γ Α m τ τ'), ExtSubtype D Δ (.ext Γ) Α m.toExt τ τ') ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : Forgettable D Δ Γ Α inside τ),
      ∀ μ : Option Lifetime, ExtForgettable D Δ (.ext Γ) μ Α inside τ) := by
  have nf := ExtLftCtx.notForbidden_ext
  have nF := ExtLftCtx.noForbidden_ext
  refine ⟨@SubtypeM.recAll D Δ
      (fun Γ Α m τ τ' _ => ExtSubtype D Δ (.ext Γ) Α m.toExt τ τ')
      (fun Γ m v τ τ' _ => ExtSubtypeV D Δ (.ext Γ) m.toExt v τ τ')
      (fun Γ Α inside τ _ => ∀ μ : Option Lifetime, ExtForgettable D Δ (.ext Γ) μ Α inside τ)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse,
    @Forgettable.recAll D Δ
      (fun Γ Α m τ τ' _ => ExtSubtype D Δ (.ext Γ) Α m.toExt τ τ')
      (fun Γ m v τ τ' _ => ExtSubtypeV D Δ (.ext Γ) m.toExt v τ τ')
      (fun Γ Α inside τ _ => ∀ μ : Option Lifetime, ExtForgettable D Δ (.ext Γ) μ Α inside τ)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?sharedShrLoanLeft ?sharedBot ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fshrBorrow
      ?fmutLoan ?fshrLoan ?fresBorrow ?fresLoan ?fadt ?fcons ?fstruct ?fbot ?ffnPtr
      ?fsymbolic ?fifThenElse⟩
  case refl =>
    intro _ _ _ _ τ he
    exact .refl he rfl (nF _ τ)
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁
    exact ExtSubtype.trans_ext ih₀ ih₁
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁
    exact .literalValue he₀ he₁
  case mutBorrow =>
    intro Γ _ m _ _ α β _ _ _ _ he₀ he₁ hge _ _ ihp ihc
    refine .mutBorrow he₀ he₁ hge ⟨nf Γ α, nf Γ β⟩ ?_ ?_
    · rw [ExtLftCtx.seal_ext, SubtypeMode.toExt_strict]
      exact ihp
    · rw [SubtypeMode.toExt_strict]
      exact ihc
  case shrBorrow =>
    intro Γ _ m _ _ α β _ _ he₀ he₁ hge _ ih
    refine .shrBorrow he₀ he₁ hge ⟨nf Γ α, nf Γ β⟩ ?_
    rw [ExtLftCtx.seal_ext]
    cases m with
    | regular =>
      have e₁ : SubtypeMode.regular.share.toExt = .sharedStrict := by
        simp [SubtypeMode.share, SubtypeMode.toExt]
      have e₂ : SubtypeMode.regular.toExt.share β = .sharedExists β := by
        simp [SubtypeMode.toExt, ExtSubtypeMode.share]
      rw [e₁] at ih
      rw [e₂]
      exact ExtSubtype.strict_to_shared (ExtSubtypeMode.isShared_sharedExists β) ih
    | shared =>
      have e₁ : SubtypeMode.shared.share.toExt = .sharedStrict := by
        simp [SubtypeMode.share, SubtypeMode.toExt]
      have e₂ : SubtypeMode.shared.toExt.share β = .sharedExists β := by
        simp [SubtypeMode.toExt, ExtSubtypeMode.share]
      rw [e₁] at ih
      rw [e₂]
      exact ExtSubtype.strict_to_shared (ExtSubtypeMode.isShared_sharedExists β) ih
    | fnptr =>
      have e₁ : SubtypeMode.fnptr.share.toExt = .fnptr := by
        simp [SubtypeMode.share, SubtypeMode.toExt]
      have e₂ : SubtypeMode.fnptr.toExt.share β = .fnptr := by
        simp [SubtypeMode.toExt, ExtSubtypeMode.share]
      rw [e₁] at ih
      rw [e₂]
      exact ih
  case mutLoan =>
    intro Γ _ m _ _ α β _ _ he₀ he₁ hle _ ih
    refine .mutLoan he₀ he₁ hle ⟨nf Γ α, nf Γ β⟩ ?_
    rw [ExtLftCtx.seal_ext, SubtypeMode.toExt_strict]
    exact ih
  case shrLoan =>
    intro Γ _ _ _ _ α β _ _ he₀ he₁ hle _ ih
    refine .shrLoan he₀ he₁ hle ⟨nf Γ α, nf Γ β⟩ ?_
    rw [ExtLftCtx.restrict_ext]
    exact ih
  case resBorrow =>
    intro Γ _ m _ _ α α' β β' _ _ _ _ he₀ he₁ hle hge _ _ ihp ihf
    refine .resBorrow he₀ he₁ hle hge ⟨nf Γ α, nf Γ α', nf Γ β, nf Γ β'⟩ ?_ ?_
    · rw [ExtLftCtx.seal_ext, SubtypeMode.toExt_strict]
      exact ihp
    · rw [ExtLftCtx.seal_ext, SubtypeMode.toExt_strict]
      exact ihf
  case resBorrowActivate =>
    intro Γ _ m _ _ _ β _ _ he₀ he₁ hne hdead
    refine .resBorrowActivate he₀ he₁ ?_ hdead (nf Γ β)
    cases m with
    | regular => simp [SubtypeMode.toExt]
    | shared => simp [SubtypeMode.toExt]
    | fnptr => exact absurd rfl hne
  case resBorrowRight =>
    intro Γ _ _ _ _ α β _ _ he₀ he₁
    exact .resBorrowRight he₀ he₁ ⟨nf Γ α, nf Γ β⟩
  case resLoan =>
    intro Γ _ m _ _ α α' β β' _ _ _ _ _ _ he₀ he₁ hge hle _ _ _ ihp ihc ihf
    refine .resLoan he₀ he₁ hge hle ⟨nf Γ α, nf Γ α', nf Γ β, nf Γ β'⟩ ?_ ?_ ?_
    · rw [ExtLftCtx.seal_ext, SubtypeMode.toExt_strict]
      exact ihp
    · rw [SubtypeMode.toExt_strict]
      exact ihc
    · rw [ExtLftCtx.seal_ext, SubtypeMode.toExt_strict]
      exact ihf
  case resLoanActivate =>
    intro Γ _ m _ _ _ β _ _ _ he₀ he₁ hne hdead hcf _ ihf
    refine .resLoanActivate he₀ he₁ ?_ hdead (nf Γ β) hcf (ihf none)
    cases m with
    | regular => simp [SubtypeMode.toExt]
    | shared => simp [SubtypeMode.toExt]
    | fnptr => exact absurd rfl hne
  case resLoanDeadRight =>
    intro Γ _ m _ _ _ β τ_p τ_c _ he₀ he₁ hne hdead hpc hcf
    refine .resLoanDeadRight he₀ he₁ ?_ hdead (nf Γ β) (nF Γ τ_p) (nF Γ τ_c) hpc hcf
    cases m with
    | regular => simp [SubtypeMode.toExt]
    | shared => simp [SubtypeMode.toExt]
    | fnptr => exact absurd rfl hne
  case shrLoanSubsumed =>
    intro Γ _ m _ _ α β _ _ he₀ he₁ hne hβ hle _ ih
    refine .shrLoanSubsumed he₀ he₁ ?_ hβ hle ⟨nf Γ α, nf Γ β⟩ ?_
    · cases m with
      | regular => simp [SubtypeMode.toExt]
      | shared => simp [SubtypeMode.toExt]
      | fnptr => exact absurd rfl hne
    · rw [ExtLftCtx.restrict_ext]
      exact ih
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih
    exact .box he₀ he₁ ih
  case tuple =>
    intro Γ _ _ _ _ τs _ he₀ he₁ hlen _ ih
    refine .tuple he₀ he₁ hlen (ExtLftCtx.split_replicate rfl τs.length)
      List.length_replicate (fun i hi => ?_)
    rw [List.getElem_replicate]
    exact ih i hi
  case bot =>
    intro _ _ m _ _ _ _ he₀ he₁ _ hc hfn ihf
    refine .bot he₀ he₁ (ihf none) hc (fun h => hfn ?_)
    cases m with
    | regular => cases h
    | shared => cases h
    | fnptr => rfl
  case mutLoanDeadLeft =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hne hdead _ ih
    refine .mutLoanDeadLeft he₀ he₁ ?_ hdead ?_
    · cases m with
      | regular => simp [SubtypeMode.toExt]
      | shared => simp [SubtypeMode.toExt]
      | fnptr => exact absurd rfl hne
    · rw [SubtypeMode.toExt_strict]
      exact ih
  case shrLoanDeadLeft =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hne hdead _ ih
    refine .shrLoanDeadLeft he₀ he₁ ?_ hdead ?_
    · cases m with
      | regular => simp [SubtypeMode.toExt]
      | shared => simp [SubtypeMode.toExt]
      | fnptr => exact absurd rfl hne
    · rw [ExtLftCtx.restrict_ext]
      exact ih
  case mutLoanRight =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hne _ _ ih ihf
    refine .mutLoanRight he₀ he₁ ?_ (nf Γ α) ?_ (ihf none)
    · cases m with
      | regular => simp [SubtypeMode.toExt]
      | shared => simp [SubtypeMode.toExt]
      | fnptr => exact absurd rfl hne
    · rw [ExtLftCtx.seal_kill_ext, SubtypeMode.toExt_strict]
      exact ih
  case mutLoanSame =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ ih
    refine .mutLoanSame he₀ he₁ (nf Γ α) ?_
    rw [ExtLftCtx.seal_ext, SubtypeMode.toExt_strict]
    exact ih
  case shrLoanRight =>
    intro Γ _ _ _ _ α _ _ he₀ he₁ _ ih
    refine .shrLoanRight he₀ he₁ (nf Γ α) ?_
    rw [ExtLftCtx.restrict_ext]
    exact ih
  case adt =>
    intro Γ _ m _ _ _ T_d αs αs' τs τs' he₀ he₁ hd hlenα hcomp hlenτ _ ih
    refine .adt he₀ he₁ hd hlenα hlenτ hcomp (fun i _ => ⟨nf Γ αs[i], nf Γ _⟩)
      (fun j _ => ⟨nF Γ τs[j], nF Γ _⟩) (fun j hj => ?_)
    rw [ExtLftCtx.seal_ext, ← TypeDecl.adtMode_toExt]
    exact ih j hj
  case cons =>
    intro Γ _ _ _ _ _ _ _ _ υs _ he₀ he₁ hlenτ hc hlenυ _ ih
    refine .cons he₀ he₁ hlenτ hc hlenυ (ExtLftCtx.split_replicate rfl υs.length)
      List.length_replicate (fun k hk => ?_)
    rw [List.getElem_replicate]
    exact ih k hk
  case consAdt =>
    intro Γ _ _ _ _ _ T_d n αs' τs τs' υs τf he₀ he₁ hd hlenα hlenτ hc hn hex hf hlenυ _ ih
    refine .consAdt (γs := []) (Γs := List.replicate υs.length (.ext Γ)) he₀ he₁ hd hlenα
      hlenτ hc hn (by simp [hex]) (by simp) List.nodup_nil (fun i _ => nf Γ αs'[i])
      (fun j _ => nF Γ τs'[j]) hf ?_ ?_ List.length_replicate (fun k hk _ => ?_)
    · rw [hlenυ, ← hf]
      simp [TypeDecl.fieldTypes]
    · rw [ExtLftCtx.ext_withExists_nil]
      exact ExtLftCtx.split_replicate rfl υs.length
    · rw [List.getElem_replicate]
      exact ih k hk
  case adtStruct =>
    intro Γ _ _ _ _ _ T_d αs τs τs' υs τf he₀ he₁ hd hlenα hctor hex hlenτ hc hf hlenυ _ ih
    refine .adtStruct (γs := []) (Γs := List.replicate υs.length (.ext Γ)) he₀ he₁ hd hlenα
      hctor hlenτ hc (by simp [hex]) (by simp) List.nodup_nil (fun i _ => nf Γ αs[i])
      (fun j _ => nF Γ τs[j]) hf ?_ ?_ List.length_replicate (fun k _ hk' => ?_)
    · rw [← hlenυ, ← hf]
      simp [TypeDecl.fieldTypes]
    · rw [ExtLftCtx.ext_withExists_nil]
      exact ExtLftCtx.split_replicate rfl υs.length
    · rw [List.getElem_replicate]
      exact ih k hk'
  case fnPtr =>
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ δ _ _ _ _ _ _ _ _ βs _ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ
      hΓ''' hιlen hιlive hC hsat _ _ ihargs ihret
    subst hΓ' hΓ'' hΓ'''
    refine .fnPtr (δ := δ) (nF Γ τ_fn) (nF Γ τ'_fn) (by simpa [ExtLftCtx.ext_lifetimes] using hγ) rfl hv₀ hv₁ hlen ?_ hC'
      rfl ?_ rfl hιlen ?_ hC ?_ ?_ ?_
    · simpa [ExtLftCtx.ext_lifetimes, ExtLftCtx.freshBelow_ext] using hfr
    · simpa [ExtLftCtx.ext_lifetimes, ExtLftCtx.freshBelow_ext, ExtLftCtx.extend_ext] using hδ
    · simpa [ExtLftCtx.freshBelow_ext, ExtLftCtx.extend_ext] using hιlive
    · simpa [ExtLftCtx.freshBelow_ext, ExtLftCtx.extend_ext] using hsat
    · intro k hk
      simpa [SubtypeMode.toExt, ExtLftCtx.freshBelow_ext, ExtLftCtx.extend_ext] using ihargs k hk
    · simpa [SubtypeMode.toExt, ExtLftCtx.freshBelow_ext, ExtLftCtx.extend_ext] using ihret
  case symbolicElim =>
    intro _ _ m _ _ _ _ he₀ he₁ hne
    refine .symbolicElim he₀ he₁ ?_
    cases m with
    | regular => simp [SubtypeMode.toExt]
    | shared => simp [SubtypeMode.toExt]
    | fnptr => exact absurd rfl hne
  case symbolicSubtype =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hne _ ih
    refine .symbolicSubtype he₀ he₁ ?_ ih
    cases m with
    | regular => simp [SubtypeMode.toExt]
    | shared => simp [SubtypeMode.toExt]
    | fnptr => exact absurd rfl hne
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁
    exact .ifThenElse he₀ he₁ ih₀ ih₁
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ hm he₀ he₁ _ ih
    subst hm
    refine .sharedShrLoanLeft he₀ he₁ ExtSubtypeMode.isShared_sharedStrict ?_
    rw [ExtLftCtx.restrict_ext]
    exact ih
  case sharedBot =>
    intro _ _ _ _ _ _ _ hm he₀ he₁ hc
    subst hm
    exact .sharedBot he₀ he₁ ExtSubtypeMode.isShared_sharedStrict hc
  case sharedMutLoanRight =>
    intro Γ _ _ _ _ α _ _ hm he₀ he₁ _ ih
    subst hm
    refine .sharedMutLoanRight he₀ he₁ ExtSubtypeMode.isShared_sharedStrict (nf Γ α) ?_
    rw [ExtLftCtx.seal_kill_ext]
    exact ih
  case sharedResLoan =>
    intro Γ _ _ _ _ α α' β β' _ _ _ _ _ _ hm he₀ he₁ hge hle hpc _ _ ihc ihf
    subst hm
    refine .sharedResLoan he₀ he₁ ExtSubtypeMode.isShared_sharedStrict hge hle
      ⟨nf Γ α, nf Γ α', nf Γ β, nf Γ β'⟩ hpc ihc ?_
    rw [ExtLftCtx.seal_ext]
    exact ihf
  case sharedResLoanActivate =>
    intro Γ _ _ _ _ _ β _ _ _ hm he₀ he₁ hdead hpc hcf
    subst hm
    exact .sharedResLoanActivate he₀ he₁ ExtSubtypeMode.isShared_sharedStrict hdead (nf Γ β)
      hpc hcf
  case covariant =>
    intro _ _ _ _ _ ih
    exact .covariant ih
  case contravariant =>
    intro _ _ _ _ _ ih
    exact .contravariant ih
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂
    exact .invariant ih₁ ih₂
  case fvar =>
    intro _ _ _ _ _ hv ht μ
    exact .var hv ht
  case fbox =>
    intro _ _ _ _ _ hv _ ih μ
    exact .box hv (ih μ)
  case ftuple =>
    intro Γ _ _ _ τs hv _ ih μ
    refine .tuple hv (ExtLftCtx.split_replicate rfl τs.length) List.length_replicate
      (fun i hi => ?_)
    rw [List.getElem_replicate]
    exact ih i hi μ
  case flit =>
    intro _ _ _ _ _ hv μ
    exact .lit hv
  case fmutBorrow =>
    intro Γ _ _ _ β _ _ hv _ _ ihsub ihf μ
    refine .mutBorrow hv (nf Γ β) ?_ (ihf β)
    rw [ExtLftCtx.kill_ext]
    exact ihsub
  case fshrBorrow =>
    intro Γ _ _ _ β τ hv μ
    exact .shrBorrow hv (nF Γ (.shrBorrow β τ))
  case fmutLoan =>
    intro Γ _ _ _ β _ hv _ hcond ih μ
    refine .mutLoan hv (nf Γ β) ?_ hcond
    rw [ExtLftCtx.seal_ext]
    exact ih μ
  case fshrLoan =>
    intro Γ _ _ _ β _ hv _ hcond ih μ
    refine .shrLoan hv (nf Γ β) ?_ ?_
    · rw [ExtLftCtx.restrict_ext]
      exact ih μ
    · rcases hcond with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl hdead)
      · exact Or.inr (Or.inr ⟨γ, hγ, nf Γ γ, hle⟩)
  case fresBorrow =>
    intro _ _ _ _ _ _ _ _ hv _ ih μ
    exact .resBorrow hv (ih μ)
  case fresLoan =>
    intro _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ μ
    exact .resLoan hv (ih₁ μ) (ih₂ μ)
  case fadt =>
    intro Γ _ _ _ T _ αs τs hv hd hlenα hlenτ hlft _ ih μ
    refine .adt hv hd hlenα hlenτ (fun i _ => nf Γ αs[i]) (fun j _ => nF Γ τs[j]) ?_
      (fun j hj hfj => ?_)
    · obtain ⟨T_d', hd', αs', hlen', hcomp', hcons'⟩ := hlft
      exact ⟨T_d', hd', αs', hlen', hcomp', fun i _ => nf Γ _, hcons'⟩
    · rw [ExtLftCtx.seal_ext]
      exact ih j hj hfj none
  case fcons =>
    intro Γ _ _ _ _ _ _ _ υs hv hd hlenτ hn hlenυ _ ih μ
    refine .cons hv hd hlenτ hn hlenυ (ExtLftCtx.split_replicate rfl υs.length)
      List.length_replicate (fun k hk => ?_)
    rw [List.getElem_replicate]
    exact ih k hk μ
  case fstruct =>
    intro Γ _ _ _ _ T_d αs τs τf hv hd hlenα hlenτ hctor hex hf _ ih μ
    refine .struct hv hd hlenα hlenτ hctor hex (fun i _ => nf Γ αs[i]) (fun j _ => nF Γ τs[j]) hf
      (ExtLftCtx.split_replicate rfl (T_d.ctor 0).fields.length) List.length_replicate
      (fun k _ hk' => ?_)
    rw [List.getElem_replicate]
    exact ih k hk' μ
  case fbot =>
    intro _ _ _ _ _ hv μ
    exact .bot hv
  case ffnPtr =>
    intro Γ _ _ _ n C τs τ hv μ
    exact .fnPtr hv (nF Γ (.fnPtr n C τs τ))
  case fsymbolic =>
    intro _ _ _ _ _ _ hv μ
    exact .symbolic hv
  case fifThenElse =>
    intro _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ μ
    exact .ifThenElse hv (ih₀ μ) (ih₁ μ)

/-- **Subtyping is extended subtyping** in `ext(Γ)`, where no lifetime may be bound
    and none is consumed (the planned `Subtype.toExt`). -/
theorem SubtypeM.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value} (h : SubtypeM D Δ Γ Α m τ τ') :
    ExtSubtype D Δ (.ext Γ) Α m.toExt τ τ' :=
  subtypeBlock_toExt.1 h

/-- `Subtype.toExt` at the regular mode. -/
theorem Subtype.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') :
    ExtSubtype D Δ (.ext Γ) Α .regular τ τ' :=
  SubtypeM.toExt h

/-- Shared subtyping is extended subtyping in any shared mode of `ext(Γ)`. -/
theorem SharedSubtype.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : ExtSubtypeMode}
    {τ τ' : Value} (hm : m.IsShared) (h : SharedSubtype D Δ Γ τ τ') :
    ExtSubtype D Δ (.ext Γ) ∅ m τ τ' :=
  ExtSubtype.strict_to_shared hm (SubtypeM.toExt h)

/-- **Forgettability outside a borrow implies forgettability inside one**: the
    counterpart of `Forgettable.inside_true`. -/
theorem ExtForgettable.inside_true {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {τ : Value}
    (h : ExtForgettable D Δ Γ μ Α false τ) :
    ExtForgettable D Δ Γ μ Α true τ := by
  apply ExtForgettable.recF
    (motive_1 := fun Γ μ Α _ τ _ => ExtForgettable D Δ Γ μ Α true τ) (t := h)
  case var =>
    intro _ _ _ _ _ _ hv hforget
    exact .var hv hforget
  case box =>
    intro _ _ _ _ _ _ hv hf _
    exact .box hv hf
  case lit =>
    intro _ _ _ _ _ _ hv
    exact .lit hv
  case shrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf
    exact .shrBorrow hv hnf
  case bot =>
    intro _ _ _ _ _ _ hv
    exact .bot hv
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf
    exact .fnPtr hv hnf
  case tuple =>
    intro _ _ _ _ _ _ _ hv hsplit hlenΓ _ ih
    exact .tuple hv hsplit hlenΓ ih
  case mutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ _ ih
    exact .mutLoan hv hnf ih (Or.inl rfl)
  case shrLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ _ ih
    exact .shrLoan hv hnf ih (Or.inl rfl)
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ hv hnf hsub hf _
    exact .mutBorrow hv hnf hsub hf
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih
    exact .resBorrow hv ih
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁
    exact .resLoan hv ih₀ ih₁
  case adt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hα hτ hlft hforget _
    exact .adt hv hd hlenα hlenτ hα hτ hlft hforget
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih
    exact .cons hv hd hlenτ hn hlenυ hsplit hlenΓ ih
  case consExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hv hd hlenτ hn hlenυ hγ hsub hnd hΓ' hsplit hlenΓ _ ih
    exact .consExists hv hd hlenτ hn hlenυ hγ hsub hnd hΓ' hsplit hlenΓ ih
  case struct =>
    intro _ _ _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hone hex hα hτ hτf hsplit hlenΓ _ ih
    exact .struct hv hd hlenα hlenτ hone hex hα hτ hτf hsplit hlenΓ ih
  case symbolic =>
    intro _ _ _ _ _ _ _ hv
    exact .symbolic hv
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁
    exact .ifThenElse hv ih₀ ih₁

/-- **Plain forgettability is extended forgettability in `ext(Γ)`** (no enclosing
    mutable borrow being forgotten). -/
theorem Forgettable.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value} (h : Forgettable D Δ Γ Α inside τ) :
    ExtForgettable D Δ (.ext Γ) none Α inside τ :=
  subtypeBlock_toExt.2 h none

open Classical in
/-- Extending a context with constraints (and no lifetime) weakens it. -/
theorem Ctx.Le.self_extend_nil (Γ : LftCtx) (C : List LftOptConstraint) :
    Ctx.Le Γ (Γ.extend [] C) := by
  rw [LftCtx.extend_eq_killSet]
  refine (Ctx.Le.of_subset ?_ ?_).trans (Ctx.Le.killSet_self _ _)
  · intro c hc
    simp only [LftCtx.extendPre, Finset.mem_union]
    exact Or.inl hc
  · intro x hx
    refine .mem (fun hlive => hx ?_)
    rw [LftCtx.mem_extendPre_live] at hlive
    simpa [LftLive] using hlive

/-- `Γ ∪ C` weakens `Γ`. -/
theorem ExtLftCtx.ctxLe_extendC (Γ : ExtLftCtx) (C : List LftOptConstraint) :
    Ctx.Le Γ.ctx (Γ.extendC C).ctx :=
  Ctx.Le.self_extend_nil Γ.ctx C

/-- A lifetime that is not forbidden stays so in a context with fewer forbidden
    lifetimes. -/
theorem ExtLftCtx.NotForbidden.of_subset {Γ Γ' : ExtLftCtx} {α : Option Lifetime}
    (hsub : Γ'.forbidden ⊆ Γ.forbidden) (h : Γ.NotForbidden α) : Γ'.NotForbidden α :=
  fun a ha hmem => h a ha (hsub hmem)

theorem ExtLftCtx.forbidden_seal (Γ : ExtLftCtx) : Γ.seal.forbidden = Γ.forbidden := by
  simp [ExtLftCtx.seal, ExtLftCtx.forbidden]

theorem ExtLftCtx.forbidden_restrict (Γ : ExtLftCtx) (α : Option Lifetime) :
    (Γ.restrict α).forbidden = Γ.forbidden := by
  ext x
  simp only [ExtLftCtx.restrict, ExtLftCtx.forbidden, Finset.mem_union, Finset.mem_filter]
  tauto

theorem ExtLftCtx.Split.forbidden_subset {Γ : ExtLftCtx} {Γs : List ExtLftCtx}
    (h : Γ.Split Γs) (k : Nat) (hk : k < Γs.length) : Γs[k].forbidden ⊆ Γ.forbidden := by
  have hsub : ∀ j : Fin Γs.length, Γs[j].exists ⊆ Γ.exists := by
    intro j y hy
    rw [h.2.1]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩
  intro x hx
  have hcons : Γs[k].consumed = _ := h.2.2.2 ⟨k, hk⟩
  simp only [ExtLftCtx.forbidden, Finset.mem_union] at hx ⊢
  rw [hcons, Finset.mem_union] at hx
  rcases hx with hx | hx | hx
  · exact Or.inl (hsub ⟨k, hk⟩ hx)
  · exact Or.inr hx
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
    exact Or.inl (hsub j hj)

theorem ExtLftCtx.forbidden_withExists_extendC (Γ : ExtLftCtx) {X : Finset Lifetime}
    (hX : X ⊆ Γ.exists) (C : List LftOptConstraint) :
    ((Γ.withExists X).extendC C).forbidden ⊆ Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.forbidden, ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists,
    Finset.mem_union, Finset.mem_inter] at hx ⊢
  rcases hx with ⟨hx, -⟩ | hx
  · exact Or.inl (hX hx)
  · exact Or.inr hx

theorem ExtLftCtx.forbidden_extendC (Γ : ExtLftCtx) (C : List LftOptConstraint) :
    (Γ.extendC C).forbidden ⊆ Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.forbidden, ExtLftCtx.extendC, ExtLftCtx.extend,
    Finset.mem_union, Finset.mem_inter] at hx ⊢
  rcases hx with ⟨hx, -⟩ | hx
  · exact Or.inl hx
  · exact Or.inr hx

/-- The retargeting hypothesis of `ExtForgettable.change_alpha` transfers to a weaker
    context with fewer forbidden lifetimes. -/
theorem ExtLftCtx.alphaRetarget_transfer {Γ Γ' : ExtLftCtx} {Α Α' : LftSet} {inside : Bool}
    (hctx : Ctx.Le Γ.ctx Γ'.ctx) (hforb : Γ'.forbidden ⊆ Γ.forbidden)
    (hΑ : ∀ β ∈ Α, inside = true ∨ LftDead Γ.ctx β ∨ β ∈ Α' ∨
      ∃ γ ∈ Α', Γ.NotForbidden γ ∧ LftLe Γ.ctx β γ) :
    ∀ β ∈ Α, inside = true ∨ LftDead Γ'.ctx β ∨ β ∈ Α' ∨
      ∃ γ ∈ Α', Γ'.NotForbidden γ ∧ LftLe Γ'.ctx β γ := by
  intro β hβ
  rcases hΑ β hβ with hin | hd | hmem | ⟨γ, hγ, hnf, hle⟩
  · exact Or.inl hin
  · exact Or.inr (Or.inl (hctx.lftDead hd))
  · exact Or.inr (Or.inr (Or.inl hmem))
  · exact Or.inr (Or.inr (Or.inr ⟨γ, hγ, hnf.of_subset hforb, hctx.lftLe hle⟩))

/-- **Retargeting the enclosing shared-loan set** of an extended forgettability
    derivation: the counterpart of `Forgettable.change_alpha`. A lifetime of `Α`
    is kept (`β ∈ Α'`), dropped when dead or inside a borrow, or subsumed by a
    lifetime of `Α'` that is not forbidden (ExtForgettable-SharedLoan only accepts
    non-forbidden witnesses). -/
theorem ExtForgettable.change_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : LftSet} {inside : Bool} {τ : Value}
    (h : ExtForgettable D Δ Γ μ Α inside τ)
    (hΑ : ∀ β ∈ Α, inside = true ∨ LftDead Γ.ctx β ∨ β ∈ Α' ∨
      ∃ γ ∈ Α', Γ.NotForbidden γ ∧ LftLe Γ.ctx β γ) :
    ExtForgettable D Δ Γ μ Α' inside τ := by
  revert Α' hΑ
  apply ExtForgettable.recF
    (motive_1 := fun Γ μ Α inside τ _ => ∀ Α' : LftSet,
      (∀ β ∈ Α, inside = true ∨ LftDead Γ.ctx β ∨ β ∈ Α' ∨
        ∃ γ ∈ Α', Γ.NotForbidden γ ∧ LftLe Γ.ctx β γ) →
      ExtForgettable D Δ Γ μ Α' inside τ) (t := h)
  case var =>
    intro _ _ _ _ _ _ hv hforget _ _
    exact .var hv hforget
  case box =>
    intro _ _ _ _ _ _ hv _ ih Α' _
    exact .box hv (ih Α' (fun _ _ => Or.inl rfl))
  case lit =>
    intro _ _ _ _ _ _ hv _ _
    exact .lit hv
  case shrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _ _
    exact .shrBorrow hv hnf
  case bot =>
    intro _ _ _ _ _ _ hv _ _
    exact .bot hv
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _ _
    exact .fnPtr hv hnf
  case tuple =>
    intro Γ _ _ _ _ _ Γs hv hsplit hlenΓ _ ih Α' hΑ
    refine .tuple hv hsplit hlenΓ (fun i hi => ih i hi Α' ?_)
    have hk : i < Γs.length := by omega
    exact ExtLftCtx.alphaRetarget_transfer
      (by rw [show Γs[i].ctx = Γ.ctx from hsplit.1 ⟨i, hk⟩]; exact Ctx.Le.refl _)
      (hsplit.forbidden_subset i hk) hΑ
  case mutLoan =>
    intro Γ _ _ _ _ _ _ hv hnf _ hallow ih Α' hΑ
    exact .mutLoan hv hnf (ih Α' (ExtLftCtx.alphaRetarget_transfer (Ctx.Le.refl Γ.ctx)
      (by rw [ExtLftCtx.forbidden_seal]) hΑ)) hallow
  case shrLoan =>
    intro Γ _ _ _ _ β _ hv hnf _ hallow ih Α' hΑ
    refine .shrLoan hv hnf (ih (insert β Α') ?_) ?_
    · intro b hb
      rcases Finset.mem_insert.mp hb with hbeq | hbΑ
      · exact Or.inr (Or.inr (Or.inl (hbeq ▸ Finset.mem_insert_self _ _)))
      · rcases ExtLftCtx.alphaRetarget_transfer (Γ' := Γ.restrict β) (Ctx.Le.refl Γ.ctx)
          (by rw [ExtLftCtx.forbidden_restrict]) hΑ b hbΑ with hin | hd | hmem | ⟨γ, hγ, hnf', hle⟩
        · exact Or.inl hin
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem hmem)))
        · exact Or.inr (Or.inr (Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hnf', hle⟩))
    · rcases hallow with hin | hd | ⟨γ, hγ, hnfγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl hd)
      · rcases hΑ γ hγ with hin | hd | hmem | ⟨δ, hδ, hnfδ, hle'⟩
        · exact Or.inl hin
        · exact Or.inr (Or.inl (LftDead.leDead hd hle))
        · exact Or.inr (Or.inr ⟨γ, hmem, hnfγ, hle⟩)
        · exact Or.inr (Or.inr ⟨δ, hδ, hnfδ, LftLe.trans hle hle'⟩)
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ hv hnf hsub _ ih _ _
    exact .mutBorrow hv hnf hsub (ih _ (fun _ _ => Or.inl rfl))
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih Α' hΑ
    exact .resBorrow hv (ih Α' hΑ)
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ Α' hΑ
    exact .resLoan hv (ih₀ Α' hΑ) (ih₁ Α' hΑ)
  case adt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hα hτ hlft hforget _ _ _
    exact .adt hv hd hlenα hlenτ hα hτ hlft hforget
  case cons =>
    intro Γ _ _ _ _ _ _ _ _ _ Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih Α' hΑ
    refine .cons hv hd hlenτ hn hlenυ hsplit hlenΓ (fun k hk => ih k hk Α' ?_)
    have hk' : k < Γs.length := by omega
    exact ExtLftCtx.alphaRetarget_transfer
      (by rw [show Γs[k].ctx = Γ.ctx from hsplit.1 ⟨k, hk'⟩]; exact Ctx.Le.refl _)
      (hsplit.forbidden_subset k hk') hΑ
  case consExists =>
    intro Γ Γ' _ _ _ _ _ _ _ _ _ γs Γs hv hd hlenτ hn hlenυ hγ hsub hnd hΓ' hsplit hlenΓ _ ih
      Α' hΑ
    refine .consExists hv hd hlenτ hn hlenυ hγ hsub hnd hΓ' hsplit hlenΓ
      (fun k hk => ih k hk Α' ?_)
    have hk' : k < Γs.length := by omega
    subst hΓ'
    refine ExtLftCtx.alphaRetarget_transfer ?_
      ((hsplit.forbidden_subset k hk').trans
        (ExtLftCtx.forbidden_withExists_extendC Γ Finset.sdiff_subset _)) hΑ
    rw [show Γs[k].ctx = _ from hsplit.1 ⟨k, hk'⟩]
    exact ExtLftCtx.ctxLe_extendC _ _
  case struct =>
    intro Γ _ _ _ _ _ _ _ _ _ Γs hv hd hlenα hlenτ hone hex hα hτ hτf hsplit hlenΓ _ ih Α' hΑ
    refine .struct hv hd hlenα hlenτ hone hex hα hτ hτf hsplit hlenΓ
      (fun k hk hk' => ih k hk hk' Α' ?_)
    exact ExtLftCtx.alphaRetarget_transfer
      (by rw [show Γs[k].ctx = Γ.ctx from hsplit.1 ⟨k, hk⟩]; exact Ctx.Le.refl _)
      (hsplit.forbidden_subset k hk) hΑ
  case symbolic =>
    intro _ _ _ _ _ _ _ hv _ _
    exact .symbolic hv
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ Α' hΑ
    exact .ifThenElse hv (ih₀ Α' hΑ) (ih₁ Α' hΑ)

/-- Inside a mutable borrow the enclosing shared-loan set of an extended
    forgettability derivation is inert. -/
theorem ExtForgettable.change_alpha_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : LftSet} {τ : Value}
    (h : ExtForgettable D Δ Γ μ Α true τ) :
    ExtForgettable D Δ Γ μ Α' true τ :=
  h.change_alpha (fun _ _ => Or.inl rfl)

theorem ExtLftCtx.forbidden_withExists (Γ : ExtLftCtx) {X : Finset Lifetime}
    (hX : X ⊆ Γ.exists) : (Γ.withExists X).forbidden ⊆ Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.forbidden, ExtLftCtx.withExists, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (hX hx)
  · exact Or.inr hx

theorem ExtLftCtx.forbidden_kill (Γ : ExtLftCtx) (α : Option Lifetime) :
    (Γ.kill α).forbidden ⊆ Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.forbidden, ExtLftCtx.kill, Finset.mem_union, Finset.mem_inter] at hx ⊢
  rcases hx with ⟨hx, -⟩ | hx
  · exact Or.inl hx
  · exact Or.inr hx

/-- The retargeting hypothesis of `ExtSubtype.retarget_alpha`. -/
private def ExtAlphaRetarget (Γ : ExtLftCtx) (Α Α' : LftSet) : Prop :=
  ∀ β ∈ Α, LftDead Γ.ctx β ∨ β ∈ Α' ∨ ∃ γ ∈ Α', Γ.NotForbidden γ ∧ LftLe Γ.ctx β γ

private theorem ExtAlphaRetarget.transfer {Γ Γ' : ExtLftCtx} {Α Α' : LftSet}
    (h : ExtAlphaRetarget Γ Α Α') (hctx : Ctx.Le Γ.ctx Γ'.ctx)
    (hforb : Γ'.forbidden ⊆ Γ.forbidden) : ExtAlphaRetarget Γ' Α Α' := by
  intro β hβ
  rcases h β hβ with hd | hmem | ⟨γ, hγ, hnf, hle⟩
  · exact Or.inl (hctx.lftDead hd)
  · exact Or.inr (Or.inl hmem)
  · exact Or.inr (Or.inr ⟨γ, hγ, hnf.of_subset hforb, hctx.lftLe hle⟩)

private theorem ExtAlphaRetarget.seal {Γ : ExtLftCtx} {Α Α' : LftSet}
    (h : ExtAlphaRetarget Γ Α Α') : ExtAlphaRetarget Γ.seal Α Α' :=
  h.transfer (Ctx.Le.refl Γ.ctx) (by rw [ExtLftCtx.forbidden_seal])

private theorem ExtAlphaRetarget.restrict {Γ : ExtLftCtx} {Α Α' : LftSet}
    (h : ExtAlphaRetarget Γ Α Α') (α : Option Lifetime) :
    ExtAlphaRetarget (Γ.restrict α) Α Α' :=
  h.transfer (Ctx.Le.refl Γ.ctx) (by rw [ExtLftCtx.forbidden_restrict])

private theorem ExtAlphaRetarget.sealKill {Γ : ExtLftCtx} {Α Α' : LftSet}
    (h : ExtAlphaRetarget Γ Α Α') (α : Option Lifetime) :
    ExtAlphaRetarget (Γ.seal.kill α) Α Α' :=
  h.seal.transfer (Ctx.Le.kill_self Γ.ctx α) (ExtLftCtx.forbidden_kill _ α)

private theorem ExtAlphaRetarget.split {Γ : ExtLftCtx} {Γs : List ExtLftCtx} {Α Α' : LftSet}
    (h : ExtAlphaRetarget Γ Α Α') (hsplit : Γ.Split Γs) (k : Nat) (hk : k < Γs.length) :
    ExtAlphaRetarget Γs[k] Α Α' :=
  h.transfer (by rw [show Γs[k].ctx = Γ.ctx from hsplit.1 ⟨k, hk⟩]; exact Ctx.Le.refl _)
    (hsplit.forbidden_subset k hk)

private theorem ExtAlphaRetarget.insert {Γ : ExtLftCtx} {Α Α' : LftSet}
    (h : ExtAlphaRetarget Γ Α Α') (β : Option Lifetime) :
    ExtAlphaRetarget Γ (insert β Α) (insert β Α') := by
  intro b hb
  rcases Finset.mem_insert.mp hb with hbeq | hbΑ
  · exact Or.inr (Or.inl (hbeq ▸ Finset.mem_insert_self _ _))
  · rcases h b hbΑ with hd | hmem | ⟨γ, hγ, hnf, hle⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hmem))
    · exact Or.inr (Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hnf, hle⟩)

private theorem ExtAlphaRetarget.filterLe {Γ : ExtLftCtx} {Α Α' : LftSet}
    (h : ExtAlphaRetarget Γ Α Α') (μ : Option Lifetime) :
    ExtAlphaRetarget Γ (LftSet.filterLe Γ.ctx μ Α) (LftSet.filterLe Γ.ctx μ Α') := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hd | hmem | ⟨δ, hδ, -, hγδ⟩
  · exact Or.inl (hd.leDead hβγ)
  · exact Or.inr (Or.inl (LftSet.mem_filterLe.mpr ⟨hv, hle, γ, hmem, hβγ⟩))
  · exact Or.inr (Or.inl (LftSet.mem_filterLe.mpr ⟨hv, hle, δ, hδ, .trans hβγ hγδ⟩))

/-- **Retargeting the enclosing shared-loan set** of an extended subtyping
    derivation: the counterpart of `Subtype.retarget_alpha`. A lifetime of `Α` is
    kept (`β ∈ Α'`), dropped when dead, or subsumed by a lifetime of `Α'` that is not
    forbidden (ExtSubtype-SharedLoan-Subsumed and ExtForgettable-SharedLoan only
    accept non-forbidden witnesses). -/
theorem ExtSubtype.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α Α' : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ')
    (hΑ : ∀ β ∈ Α, LftDead Γ.ctx β ∨ β ∈ Α' ∨ ∃ γ ∈ Α', Γ.NotForbidden γ ∧ LftLe Γ.ctx β γ) :
    ExtSubtype D Δ Γ Α' m τ τ' := by
  suffices H : ∀ Α' : LftSet, ExtAlphaRetarget Γ Α Α' → ExtSubtype D Δ Γ Α' m τ τ' from
    H Α' hΑ
  apply ExtSubtype.recSV
    (motive_1 := fun Γ Α m τ τ' _ => ∀ Α' : LftSet, ExtAlphaRetarget Γ Α Α' →
      ExtSubtype D Δ Γ Α' m τ τ')
    (motive_2 := fun _ _ _ _ _ _ => True) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf _ _
    exact .refl he₀ he₁ hnf
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ Α' hΑ
    exact .transRule (ih₀ Α' hΑ.seal) (ih₁ Α' hΑ.seal)
  case mutBorrow =>
    intro Γ _ _ _ _ α _ _ _ _ _ he₀ he₁ hge hnf hp _ _ ihc Α' hΑ
    exact .mutBorrow he₀ he₁ hge hnf hp (ihc _ (hΑ.filterLe α))
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf hp _ _ _
    exact .shrBorrow he₀ he₁ hge hnf hp
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih Α' hΑ
    exact .mutLoan he₀ he₁ hle hnf (ih Α' hΑ.seal)
  case resBorrow =>
    intro Γ _ _ _ _ _ _ β _ _ _ _ _ he₀ he₁ hle hge hnf _ hf ihp _ Α' hΑ
    exact .resBorrow he₀ he₁ hle hge hnf (ihp _ (hΑ.filterLe β).seal) hf
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf _ _
    exact .resBorrowActivate he₀ he₁ hne hdead hnf
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _ _
    exact .resBorrowRight he₀ he₁ hnf
  case resLoan =>
    intro Γ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf hp _ _ _ ihc ihf Α' hΑ
    exact .resLoan he₀ he₁ hge hle hnf hp (ihc _ (hΑ.filterLe α)) (ihf Α' hΑ.seal)
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hcf hforget _ _
    exact .resLoanActivate he₀ he₁ hne hdead hnf hcf hforget
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf _ _
    exact .resLoanDeadRight he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ α β _ _ he₀ he₁ hle hnf _ ih Α' hΑ
    exact .shrLoan he₀ he₁ hle hnf (ih (insert β Α') ((hΑ.insert β).restrict α))
  case shrLoanSubsumed =>
    intro Γ _ _ _ _ α β _ _ he₀ he₁ hne hβ hle hnf _ ih Α' hΑ
    have hsub := ih Α' (hΑ.restrict α)
    rcases hΑ β hβ with hd | hmem | ⟨γ, hγ, hnfγ, hβγ⟩
    · exact .shrLoanDeadLeft he₀ he₁ hne (hd.leDead hle) hsub
    · exact .shrLoanSubsumed he₀ he₁ hne hmem hle hnf hsub
    · exact .shrLoanSubsumed he₀ he₁ hne hγ (.trans hle hβγ) ⟨hnf.1, hnfγ⟩ hsub
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih Α' hΑ
    exact .box he₀ he₁ (ih Α' hΑ)
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hf hc hfn Α' hΑ
    refine .bot he₀ he₁ (hf.change_alpha (fun β hβ => ?_)) hc hfn
    rcases hΑ β hβ with hd | hmem | hex
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr (Or.inl hmem))
    · exact Or.inr (Or.inr (Or.inr hex))
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih Α' hΑ
    exact .mutLoanDeadLeft he₀ he₁ hne hdead (ih Α' hΑ)
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hne hdead _ ih Α' hΑ
    exact .shrLoanDeadLeft he₀ he₁ hne hdead (ih Α' (hΑ.restrict α))
  case mutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hne hnf _ hf ih Α' hΑ
    exact .mutLoanRight he₀ he₁ hne hnf (ih Α' (hΑ.sealKill α)) hf.change_alpha_inside
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih Α' hΑ
    exact .mutLoanSame he₀ he₁ hnf (ih Α' hΑ.seal)
  case shrLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hnf _ ih Α' hΑ
    exact .shrLoanRight he₀ he₁ hnf (ih (insert α Α') ((hΑ.insert α).restrict α))
  case tuple =>
    intro _ _ _ _ _ _ _ Γs he₀ he₁ hlen hsplit hlenΓ _ ih Α' hΑ
    exact .tuple he₀ he₁ hlen hsplit hlenΓ
      (fun i hi => ih i hi Α' (hΑ.split hsplit i (by omega)))
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ hps _ _ _
    exact .adt he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ hps
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ Γs he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih Α' hΑ
    exact .cons he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ
      (fun k hk => ih k hk Α' (hΑ.split hsplit k (by omega)))
  case consAdt =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ _ γs Γs he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih Α' hΑ
    exact .consAdt he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα hnfτ hf hlenυ hsplit
      hlenΓ (fun k hk hk' => ih k hk hk' Α'
        ((hΑ.transfer (Γ' := Γ.withExists (Γ.exists \ γs.toFinset)) (Ctx.Le.refl Γ.ctx)
          (ExtLftCtx.forbidden_withExists Γ Finset.sdiff_subset)).split hsplit k (by omega)))
  case adtStruct =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ γs Γs he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih Α' hΑ
    exact .adtStruct he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα hnfτ hf hlenυ
      hsplit hlenΓ (fun k hk hk' => ih k hk hk' Α'
        ((hΑ.transfer (Γ' := Γ.withExists (Γ.exists \ γs.toFinset)) (Ctx.Le.refl Γ.ctx)
          (ExtLftCtx.forbidden_withExists Γ Finset.sdiff_subset)).split hsplit k (by omega)))
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ''
      hδ hΓ''' hιlen hιlive hC hsat hargs hret _ _ _ _
    exact .fnPtr hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat
      hargs hret
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne _ _
    exact .symbolicElim he₀ he₁ hne
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih Α' hΑ
    exact .symbolicSubtype he₀ he₁ hne (ih Α' hΑ)
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ Α' hΑ
    exact .ifThenElse he₀ he₁ (ih₀ Α' hΑ) (ih₁ Α' hΑ)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh _ ih Α' hΑ
    exact .sharedShrLoanLeft he₀ he₁ hsh (ih Α' (hΑ.restrict α))
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hc _ _
    exact .sharedBot he₀ he₁ hsh hc
  case sharedMutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh hnf _ ih Α' hΑ
    exact .sharedMutLoanRight he₀ he₁ hsh hnf (ih Α' (hΑ.sealKill α))
  case sharedResLoan =>
    intro Γ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle hnf hp _ _ ihc ihf Α' hΑ
    exact .sharedResLoan he₀ he₁ hsh hge hle hnf hp (ihc _ (hΑ.filterLe α)) (ihf Α' hΑ.seal)
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf _ _
    exact .sharedResLoanActivate he₀ he₁ hsh hdead hnf hpc hcf
  case mutBorrowExists =>
    intro Γ _ _ _ _ _ α _ _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc Α' hΑ
    exact .mutBorrowExists he₀ he₁ hmρ hge hnf hcp (ihc _ (hΑ.filterLe α))
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hnf _ ih Α' hΑ
    exact .sharedMutLoanExists he₀ he₁ hmρ hle hnf (ih Α' hΑ.seal)
  case sharedResLoanExists =>
    intro Γ _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle hnf hcp _ _ ihc ihf Α' hΑ
    exact .sharedResLoanExists he₀ he₁ hmρ hge hle hnf hcp (ihc _ (hΑ.filterLe α))
      (ihf Α' hΑ.seal)
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hge hnf hcp hcf _ _
    exact .sharedResBorrowExists he₀ he₁ hmρ hle hge hnf hcp hcf
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ hf _ _
    exact .sharedAdtStructView he₀ he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ hf
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γs he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ hnfρ hf
      hlenυ hsplit hlenΓ _ ih Α' hΑ
    exact .sharedConsAdtView he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ hnfρ hf hlenυ hsplit
      hlenΓ (fun k hk hk' => ih k hk hk' Α' (hΑ.split hsplit k (by omega)))
  case covariant =>
    intros
    trivial
  case contravariant =>
    intros
    trivial
  case invariant =>
    intros
    trivial

/-- `ExtSubtype.retarget_alpha` when every lifetime of `Α'` is not forbidden. -/
theorem ExtSubtype.retarget_alpha_of_notForbidden {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α Α' : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ')
    (hΑ : ∀ β ∈ Α, LftDead Γ.ctx β ∨ ∃ γ ∈ Α', LftLe Γ.ctx β γ)
    (hnf : ∀ γ ∈ Α', Γ.NotForbidden γ) :
    ExtSubtype D Δ Γ Α' m τ τ' :=
  h.retarget_alpha (fun β hβ => (hΑ β hβ).imp_right
    (fun ⟨γ, hγ, hle⟩ => Or.inr ⟨γ, hγ, hnf γ hγ, hle⟩))

/-- `ExtSubtype.retarget_alpha` in `ext(Γ₀)`, where no lifetime is forbidden. -/
theorem ExtSubtype.retarget_alpha_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Α Α' : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ (.ext Γ₀) Α m τ τ')
    (hΑ : ∀ β ∈ Α, LftDead Γ₀ β ∨ ∃ γ ∈ Α', LftLe Γ₀ β γ) :
    ExtSubtype D Δ (.ext Γ₀) Α' m τ τ' :=
  h.retarget_alpha_of_notForbidden hΑ (fun γ _ => ExtLftCtx.notForbidden_ext Γ₀ γ)

/-- `ExtForgettable.change_alpha` when every lifetime of `Α'` is not forbidden. -/
theorem ExtForgettable.change_alpha_of_notForbidden {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {μ : Option Lifetime} {Α Α' : LftSet} {inside : Bool} {τ : Value}
    (h : ExtForgettable D Δ Γ μ Α inside τ)
    (hΑ : ∀ β ∈ Α, inside = true ∨ LftDead Γ.ctx β ∨ ∃ γ ∈ Α', LftLe Γ.ctx β γ)
    (hnf : ∀ γ ∈ Α', Γ.NotForbidden γ) :
    ExtForgettable D Δ Γ μ Α' inside τ :=
  h.change_alpha (fun β hβ => (hΑ β hβ).imp_right (Or.imp_right
    (fun ⟨γ, hγ, hle⟩ => Or.inr ⟨γ, hγ, hnf γ hγ, hle⟩)))

/-- **Extended subtyping preserves shapes**: the counterpart of `SubtypeM.toShape`. -/
theorem ExtSubtype.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') :
    τ.shape = τ'.shape := by
  have hargs : ∀ {T : String} {τs τs' : List Value} (hlen : τs.length = τs'.length),
      (∀ j (hj : j < τs.length), τs[j].shape = τs'[j].shape) →
      Shape.adt T (τs.map Value.shape) = Shape.adt T (τs'.map Value.shape) := by
    intro T τs τs' hlen h
    simp only [Shape.adt.injEq, true_and]
    apply List.ext_getElem
    · simpa using hlen
    · intro j hj _
      simpa only [List.getElem_map] using h j (by simpa using hj)
  apply ExtSubtype.recSV (motive_1 := fun _ _ _ τ τ' _ => τ.shape = τ'.shape)
    (motive_2 := fun _ _ _ τ τ' _ => τ.shape = τ'.shape) (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ _
    subst he₀ he₁
    rfl
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁
    exact (Compat.literalValue (D := D) he₀ he₁).toShape
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁
    exact ih₀.trans ih₁
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ihp ihc
    subst he₀ he₁
    simp only [Value.shape, ihp, ihc]
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    simp only [Value.shape, ih]
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ihp ihf
    subst he₀ he₁
    simp only [Value.shape, ihp, ihf]
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _
    subst he₀ he₁
    simp only [Value.shape]
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _
    subst he₀ he₁
    simp only [Value.shape]
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ ihc _
    subst he₀ he₁
    simpa only [Value.shape] using ihc
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ hcf _
    subst he₀ he₁
    simpa only [Value.shape] using hcf.toShape
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ hcf
    subst he₀ he₁
    simpa only [Value.shape] using hcf.toShape.symm
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih
    subst he₀ he₁
    simp only [Value.shape, ih]
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc _
    subst he₀ he₁
    simpa only [Value.shape] using hc.toShape.symm
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case tuple =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlen _ _ _ ih
    subst he₀ he₁
    simp only [Value.shape, Shape.tuple.injEq]
    apply List.ext_getElem
    · simpa using hlen
    · intro i hi _
      simpa only [List.getElem_map] using ih i (by simpa using hi)
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hlenτ _ _ _ _ ih
    subst he₀ he₁
    simp only [Value.shape]
    exact hargs hlenτ ih
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hc _ _ _ _ _
    subst he₀ he₁
    simp only [Value.shape]
    exact hargs hlenτ (fun j hj => (hc j hj).toShape)
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ hlenτ hc _ _ _ _ _ _ _ _ _ _ _ _
    subst he₀ he₁
    simp only [Value.shape]
    exact hargs hlenτ (fun j hj => (hc j hj).toShape)
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ hlenτ hc _ _ _ _ _ _ _ _ _ _ _
    subst he₀ he₁
    simp only [Value.shape]
    exact hargs hlenτ (fun j hj => (hc j hj).toShape)
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he0 he1 hlen _ _ _ _ _ _ _ _ _ _ _
      ihs' ih'
    have hs0 := congrArg Value.shape he0
    have hs1 := congrArg Value.shape he1
    rw [Value.replaceDead, Value.shape_mapOptLifetimes] at hs0 hs1
    rw [hs0, hs1]
    simp only [Value.shape_openBody] at ihs' ih'
    simp only [Value.shape, Shape.fnPtr.injEq, ih', and_true]
    apply List.ext_getElem
    · simpa using hlen
    · intro k hk _
      simpa only [List.getElem_map] using (ihs' k (by simpa using hk)).symm
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ _
    subst he₀ he₁
    simp only [Value.shape]
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ _
    subst he₀ he₁
    simpa only [Value.shape] using ih₀
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc
    subst he₀ he₁
    simpa only [Value.shape] using hc.toShape
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ ihc _
    subst he₀ he₁
    simpa only [Value.shape] using ihc
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hcf
    subst he₀ he₁
    simpa only [Value.shape] using hcf.toShape
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ hcp _ ihc
    subst he₀ he₁
    simp only [Value.shape, hcp.toShape, ihc]
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ ih
    subst he₀ he₁
    simpa only [Value.shape] using ih
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ ihc _
    subst he₀ he₁
    simpa only [Value.shape] using ihc
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hcp hcf
    subst he₀ he₁
    simp only [Value.shape, hcp.toShape, hcf.toShape]
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ _ _ _ _ _
    subst he₀ he₁
    simp only [Value.shape]
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ _ _ hlenτ hc _ _ _ _ _ _ _ _ _
    subst he₀ he₁
    simp only [Value.shape]
    exact hargs hlenτ (fun j hj => (hc j hj).toShape)
  case covariant =>
    intro _ _ _ _ _ ih
    exact ih
  case contravariant =>
    intro _ _ _ _ _ ih
    exact ih.symm
  case invariant =>
    intro _ _ _ _ _ _ ih _
    exact ih

/-- **The regular mode is more restrictive than the shared modes**: the counterpart
    of `SubtypeM.mode_mono` (`regular ≤ shared`). -/
theorem ExtSubtype.regular_to_shared {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value} (hm : m.IsShared)
    (h : ExtSubtype D Δ Γ Α .regular τ τ') :
    ExtSubtype D Δ Γ Α m τ τ' := by
  have toStrict : ∀ {m' : ExtSubtypeMode} {Γ : ExtLftCtx} {Α : LftSet} {a b : Value},
      m'.IsShared → ExtSubtype D Δ Γ Α .sharedStrict a b → ExtSubtype D Δ Γ Α m'.strict a b := by
    intro _ _ _ _ _ hm' hab
    rw [hm'.strict_eq]
    exact hab
  have hshareR : ∀ β : Option Lifetime, ExtSubtypeMode.regular.share β = .sharedExists β := by
    intro β
    simp [ExtSubtypeMode.share]
  have hnotR : ¬ ExtSubtypeMode.regular.IsShared := by
    rintro (h | ⟨_, h⟩)
    · cases h
    · cases h
  have hSS := ExtSubtypeMode.isShared_sharedStrict
  suffices H : ExtSubtypeMode.regular = .regular →
      ∀ m' : ExtSubtypeMode, m'.IsShared → ExtSubtype D Δ Γ Α m' τ τ' from H rfl m hm
  apply ExtSubtype.recSV
    (motive_1 := fun Γ Α m₀ τ τ' _ => m₀ = .regular →
      ∀ m' : ExtSubtypeMode, m'.IsShared → ExtSubtype D Δ Γ Α m' τ τ')
    (motive_2 := fun Γ m₀ var τ τ' _ => m₀ = .regular → ExtSubtypeV D Δ Γ .sharedStrict var τ τ')
    (t := h)
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf _ _ _
    exact .refl he₀ he₁ hnf
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ _ _ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ hm₀ m' hm'
    exact .transRule (ih₀ hm₀ m' hm') (ih₁ hm₀ m' hm')
  case mutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc hm₀ m' hm'
    subst hm₀
    exact .mutBorrow he₀ he₁ hge hnf (toStrict hm' (ihp rfl _ hSS)) (toStrict hm' (ihc rfl _ hSS))
  case shrBorrow =>
    intro _ _ _ _ _ _ β _ _ he₀ he₁ hge hnf hp _ hm₀ m' hm'
    subst hm₀
    exact .shrBorrow he₀ he₁ hge hnf (by rw [hm'.share_eq, ← hshareR β]; exact hp)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih hm₀ m' hm'
    subst hm₀
    exact .mutLoan he₀ he₁ hle hnf (toStrict hm' (ih rfl _ hSS))
  case resBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hge hnf _ _ ihp ihf hm₀ m' hm'
    subst hm₀
    exact .resBorrow he₀ he₁ hle hge hnf (toStrict hm' (ihp rfl _ hSS))
      (toStrict hm' (ihf rfl _ hSS))
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf _ _ hm'
    exact .resBorrowActivate he₀ he₁ hm'.ne_fnptr hdead hnf
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _ _ _
    exact .resBorrowRight he₀ he₁ hnf
  case resLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf _ _ _ ihp ihc ihf hm₀ m' hm'
    subst hm₀
    exact .resLoan he₀ he₁ hge hle hnf (toStrict hm' (ihp rfl _ hSS))
      (toStrict hm' (ihc rfl _ hSS)) (toStrict hm' (ihf rfl _ hSS))
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf hcf hforget _ _ hm'
    exact .resLoanActivate he₀ he₁ hm'.ne_fnptr hdead hnf hcf hforget
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ hdead hnf hnfp hnfc hpc hcf _ _ hm'
    exact .resLoanDeadRight he₀ he₁ hm'.ne_fnptr hdead hnf hnfp hnfc hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih hm₀ m' hm'
    exact .shrLoan he₀ he₁ hle hnf (ih hm₀ m' hm')
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ hβ hle hnf _ ih hm₀ m' hm'
    exact .shrLoanSubsumed he₀ he₁ hm'.ne_fnptr hβ hle hnf (ih hm₀ m' hm')
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hm₀ m' hm'
    exact .box he₀ he₁ (ih hm₀ m' hm')
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hforget hc _ _ _ hm'
    exact .bot he₀ he₁ hforget hc (fun h => absurd h hm'.ne_fnptr)
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead _ ih hm₀ m' hm'
    subst hm₀
    exact .mutLoanDeadLeft he₀ he₁ hm'.ne_fnptr hdead (toStrict hm' (ih rfl _ hSS))
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hdead _ ih hm₀ m' hm'
    exact .shrLoanDeadLeft he₀ he₁ hm'.ne_fnptr hdead (ih hm₀ m' hm')
  case mutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ hnf _ hforget ih hm₀ m' hm'
    subst hm₀
    exact .mutLoanRight he₀ he₁ hm'.ne_fnptr hnf (toStrict hm' (ih rfl _ hSS)) hforget
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hm₀ m' hm'
    subst hm₀
    exact .mutLoanSame he₀ he₁ hnf (toStrict hm' (ih rfl _ hSS))
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih hm₀ m' hm'
    exact .shrLoanRight he₀ he₁ hnf (ih hm₀ m' hm')
  case tuple =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hlen hsplit hlenΓ _ ih hm₀ m' hm'
    exact .tuple he₀ he₁ hlen hsplit hlenΓ (fun i hi => ih i hi hm₀ m' hm')
  case adt =>
    intro _ _ _ _ _ _ T_d _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ hps ih hm₀ m' hm'
    subst hm₀
    refine .adt he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ (fun j hj => ?_)
    have hp := hps j hj
    have ihj := ih j hj
    rw [hm'.strict_eq]
    unfold TypeDecl.extAdtMode at hp ihj ⊢
    by_cases hcall : T_d.callable[j]? = some true
    · rw [if_pos hcall] at hp ⊢
      exact hp
    · rw [if_neg hcall] at ihj ⊢
      exact ihj rfl
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih hm₀ m' hm'
    exact .cons he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ (fun k hk => ih k hk hm₀ m' hm')
  case consAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hm₀ m' hm'
    exact .consAdt he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα hnfτ hf hlenυ hsplit
      hlenΓ (fun k hk hk' => ih k hk hk' hm₀ m' hm')
  case adtStruct =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih hm₀ m' hm'
    exact .adtStruct he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα hnfτ hf hlenυ
      hsplit hlenΓ (fun k hk hk' => ih k hk hk' hm₀ m' hm')
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ''
      hδ hΓ''' hιlen hιlive hC hsat hargs hret _ _ _ _ _
    exact .fnPtr hnf₁ hnf₂ hγ hΓ' hv₀ hv₁ hlen hfr hC' hΓ'' hδ hΓ''' hιlen hιlive hC hsat
      hargs hret
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ _ _ hm'
    exact .symbolicElim he₀ he₁ hm'.ne_fnptr
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih hm₀ m' hm'
    exact .symbolicSubtype he₀ he₁ hm'.ne_fnptr (ih hm₀ m' hm')
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hm₀ m' hm'
    exact .ifThenElse he₀ he₁ (ih₀ hm₀ m' hm') (ih₁ hm₀ m' hm')
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ hm₀
    subst hm₀
    exact absurd hsh hnotR
  case sharedBot =>
    intro _ _ _ _ _ _ _ _ _ hsh _ hm₀
    subst hm₀
    exact absurd hsh hnotR
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ _ _ hsh _ _ _ hm₀
    subst hm₀
    exact absurd hsh hnotR
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ hm₀
    subst hm₀
    exact absurd hsh hnotR
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ hm₀
    subst hm₀
    exact absurd hsh hnotR
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmρ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm₀
    subst hm₀
    cases hmρ
  case covariant =>
    intro _ _ _ _ _ ih hm₀
    exact .covariant (ih hm₀ _ hSS)
  case contravariant =>
    intro _ _ _ _ _ ih hm₀
    exact .contravariant (ih hm₀ _ hSS)
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂ hm₀
    exact .invariant (ih₁ hm₀ _ hSS) (ih₂ hm₀ _ hSS)

/-- **Extended subtyping relates compatible types** (closed world): the counterpart
    of `SubtypeM.toCompatRec`. -/
theorem ExtSubtype.toCompatRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') (hw : τ.WellFormedL D Δ) (hc : τ.Closed := by lcv_close) :
    Compat D τ τ' :=
  Compat.ofShapeRec hw ((h.wellFormedL_iff hD hc).mp hw) hc ((h.closed_iff hD).mp hc) h.toShape

/-- Extended subtyping relates compatible types (well-formed source). -/
theorem ExtSubtype.wf_compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : Compat D τ τ' :=
  h.toCompatRec hD hw.toL

/-- Extended subtyping preserves well-formedness (well-formed source). -/
theorem ExtSubtype.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  ((h.toCompatRec hD hw.toL).wfLayout_fwd hD hw.toLayout).toWF

/-- **Extended subtyping relates compatible types** (well-formed target): the
    counterpart of `SubtypeM.toCompatRec_target`. -/
theorem ExtSubtype.toCompatRec_target {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') (hw : τ'.WellFormedL D Δ)
    (hc : τ'.Closed := by lcv_close) :
    Compat D τ τ' :=
  have hc₀ := (h.closed_iff hD).mpr hc
  Compat.ofShapeRec ((h.wellFormedL_iff hD hc₀).mpr hw) hw hc₀ hc h.toShape

/-- Well-formedness of an extended subtyping source from its target. -/
theorem ExtSubtype.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ Α m τ τ') (hD : D.WellFormed)
    (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  ((h.toCompatRec_target hD hw.toL).wfLayout_bwd hD hw.toLayout).toWF

/-- **Extended forgettability is closed under extended subtyping on the left**, the
    subtyping derivation possibly binding lifetimes `X` of its source: the counterpart
    of `Forgettable.of_subtype`. -/
theorem ExtForgettable.of_extSubtype_exists {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {X : Finset Lifetime} {Α Α' : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : ExtSubtype D Δ ⟨Γ, X, ∅⟩ Α' .regular a b)
    (hb : ExtForgettable D Δ (.ext Γ) none Α inside b) :
    ExtForgettable D Δ (.ext Γ) none Α inside a := by
  -- TODO(exadt-w3): induction on extended subtyping, as for
  -- `Forgettable.of_subtypeRecCS`; at ExtSubtype-Cons-Adt / -Adt-Struct the fields of
  -- the source are at the bound lifetimes `γ⃗ ⊆ X`, and their forgettability follows
  -- from the forgettability of the folded ADT (ExtForgettable-Adt) instantiated at `γ⃗`.
  sorry

/-- `ExtForgettable.of_extSubtype_exists` in `ext(Γ)`. -/
theorem ExtForgettable.of_extSubtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {inside : Bool} {a b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h : ExtSubtype D Δ (.ext Γ) Α' .regular a b)
    (hb : ExtForgettable D Δ (.ext Γ) none Α inside b) :
    ExtForgettable D Δ (.ext Γ) none Α inside a :=
  ExtForgettable.of_extSubtype_exists (X := ∅) hD hwa h hb

/-! ### Relaxing a mode at equivalent lifetimes -/

/-- `m'` relaxes `m` in `Γ`: the same mode, a shared mode in place of `shared-strict`, or
    `shared-exists(ρ'^?)` in place of `shared-exists(ρ^?)` with `Γ ⊢ ρ^? ≡ ρ'^?`.
    Proof-only. -/
def ExtSubtypeMode.Relax (Γ : LftCtx) (m m' : ExtSubtypeMode) : Prop :=
  m = m' ∨ (m = .sharedStrict ∧ m'.IsShared) ∨
    ∃ ρ ρ', m = .sharedExists ρ ∧ m' = .sharedExists ρ' ∧ LftEq Γ ρ ρ'

namespace ExtSubtypeMode.Relax

variable {Γ : LftCtx} {m m' : ExtSubtypeMode}

theorem strict_eq (h : Relax Γ m m') : m'.strict = m.strict := by
  rcases h with rfl | ⟨rfl, hm'⟩ | ⟨ρ, ρ', rfl, rfl, -⟩
  · rfl
  · exact hm'.strict_eq
  · rfl

theorem share_eq (h : Relax Γ m m') (β : Option Lifetime) : m'.share β = m.share β := by
  rcases h with rfl | ⟨rfl, hm'⟩ | ⟨ρ, ρ', rfl, rfl, -⟩
  · rfl
  · rw [hm'.share_eq, ExtSubtypeMode.isShared_sharedStrict.share_eq]
  · rw [(ExtSubtypeMode.isShared_sharedExists ρ').share_eq,
      (ExtSubtypeMode.isShared_sharedExists ρ).share_eq]

theorem ne_fnptr (h : Relax Γ m m') (hm : m ≠ .fnptr) : m' ≠ .fnptr := by
  rcases h with rfl | ⟨rfl, hm'⟩ | ⟨ρ, ρ', rfl, rfl, -⟩
  · exact hm
  · exact hm'.ne_fnptr
  · exact (ExtSubtypeMode.isShared_sharedExists ρ').ne_fnptr

theorem eq_fnptr (h : Relax Γ m m') (hm' : m' = .fnptr) : m = .fnptr := by
  rcases h with rfl | ⟨rfl, hsh⟩ | ⟨ρ, ρ', rfl, rfl, -⟩
  · exact hm'
  · exact absurd hm' hsh.ne_fnptr
  · cases hm'

theorem isShared (h : Relax Γ m m') (hm : m.IsShared) : m'.IsShared := by
  rcases h with rfl | ⟨rfl, hm'⟩ | ⟨ρ, ρ', rfl, rfl, -⟩
  · exact hm
  · exact hm'
  · exact ExtSubtypeMode.isShared_sharedExists ρ'

theorem of_sharedExists {ρ : Option Lifetime} (h : Relax Γ (.sharedExists ρ) m') :
    ∃ ρ', m' = .sharedExists ρ' ∧ LftEq Γ ρ ρ' := by
  rcases h with rfl | ⟨h, -⟩ | ⟨ρ₀, ρ', h, rfl, heq⟩
  · exact ⟨ρ, rfl, .refl rfl, .refl rfl⟩
  · cases h
  · cases h
    exact ⟨ρ', rfl, heq⟩

theorem cross (h : Relax Γ m m') (β : Option Lifetime) :
    Relax Γ (m.cross Γ β) (m'.cross Γ β) := by
  rcases h with rfl | ⟨rfl, hm'⟩ | ⟨ρ, ρ', rfl, rfl, heq⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, hm'.cross_isShared Γ β⟩)
  · simp only [ExtSubtypeMode.cross]
    by_cases h₁ : LftLe Γ ρ β
    · have h₁' : LftLe Γ ρ' β := .trans heq.2 h₁
      rw [if_pos h₁, if_pos h₁']
      exact Or.inr (Or.inr ⟨ρ, ρ', rfl, rfl, heq⟩)
    · have h₁' : ¬ LftLe Γ ρ' β := fun h => h₁ (.trans heq.1 h)
      rw [if_neg h₁, if_neg h₁']
      by_cases h₂ : LftLe Γ β ρ
      · have h₂' : LftLe Γ β ρ' := .trans h₂ heq.1
        rw [if_pos h₂, if_pos h₂']
        exact Or.inl rfl
      · have h₂' : ¬ LftLe Γ β ρ' := fun h => h₂ (.trans h heq.2)
        rw [if_neg h₂, if_neg h₂']
        exact Or.inl rfl

theorem refl (m : ExtSubtypeMode) : Relax Γ m m := Or.inl rfl

theorem trans {m'' : ExtSubtypeMode} (h : Relax Γ m m') (h' : Relax Γ m' m'') :
    Relax Γ m m'' := by
  rcases h with rfl | ⟨rfl, hm'⟩ | ⟨ρ, ρ', rfl, rfl, heq⟩
  · exact h'
  · exact Or.inr (Or.inl ⟨rfl, h'.isShared hm'⟩)
  · obtain ⟨ρ'', rfl, heq'⟩ := h'.of_sharedExists
    exact Or.inr (Or.inr ⟨ρ, ρ'', rfl, rfl, ⟨.trans heq.1 heq'.1, .trans heq'.2 heq.2⟩⟩)

/-- `cross` in a weaker context relaxes `cross` in the original one. -/
theorem cross_ctxLe {Γ₀ : LftCtx} (hle : Ctx.Le Γ₀ Γ) (m : ExtSubtypeMode)
    (β : Option Lifetime) : Relax Γ (m.cross Γ₀ β) (m.cross Γ β) := by
  cases m with
  | regular => exact Or.inl rfl
  | fnptr => exact Or.inl rfl
  | sharedStrict => exact Or.inl rfl
  | sharedExists ρ =>
      simp only [ExtSubtypeMode.cross]
      by_cases h₁ : LftLe Γ₀ ρ β
      · rw [if_pos h₁, if_pos (hle.lftLe h₁)]
        exact Or.inl rfl
      · rw [if_neg h₁]
        by_cases h₂ : LftLe Γ₀ β ρ
        · rw [if_pos h₂]
          by_cases h₁' : LftLe Γ ρ β
          · rw [if_pos h₁']
            exact Or.inr (Or.inr ⟨β, ρ, rfl, rfl, ⟨hle.lftLe h₂, h₁'⟩⟩)
          · rw [if_neg h₁', if_pos (hle.lftLe h₂)]
            exact Or.inl rfl
        · rw [if_neg h₂]
          refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          exact (ExtSubtypeMode.isShared_sharedExists ρ).cross_isShared Γ β

/-- `cross` of a relaxed mode in a weaker context relaxes `cross` in the original context:
    the mode step of the context-weakening induction (`ExtSubtype.mono`) at
    ExtSubtype-MutableBorrow-Exists and ExtSubtype-Shared-ReservedLoan-Exists. -/
theorem cross_mono {Γ₀ : LftCtx} (hle : Ctx.Le Γ₀ Γ) (h : Relax Γ m m')
    (β : Option Lifetime) : Relax Γ (m.cross Γ₀ β) (m'.cross Γ β) :=
  (cross_ctxLe hle m β).trans (h.cross β)

end ExtSubtypeMode.Relax

/-! ### Context weakening in contexts binding no lifetime -/

/-- `Γ'` weakens `Γ`, and neither may bind or consume a lifetime. Proof-only. -/
def ExtLftCtx.MonoLe (Γ Γ' : ExtLftCtx) : Prop :=
  Ctx.Le Γ.ctx Γ'.ctx ∧ Γ.exists = ∅ ∧ Γ'.exists = ∅ ∧ Γ'.consumed = Γ.consumed ∧
    Γ.consumed = ∅

/-- Every member of `Α` is in `Α'` or dead in `Γ`. Proof-only. -/
def LftSet.Retarget (Γ : LftCtx) (Α Α' : LftSet) : Prop :=
  ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ β

/-- The lifetime of a `shared-exists` mode is not forbidden. Proof-only. -/
def ExtSubtypeMode.ModeOk (Γ : ExtLftCtx) (m : ExtSubtypeMode) : Prop :=
  ∀ ρ, m = .sharedExists ρ → Γ.NotForbidden ρ

theorem ExtLftCtx.NotForbidden.mono {Γ₁ Γ₂ : ExtLftCtx} (hF : Γ₂.forbidden ⊆ Γ₁.forbidden)
    {α : Option Lifetime} (h : Γ₁.NotForbidden α) : Γ₂.NotForbidden α :=
  fun a ha hm => h a ha (hF hm)

theorem ExtLftCtx.forbidden_kill_subset (Γ : ExtLftCtx) (α : Option Lifetime) :
    (Γ.kill α).forbidden ⊆ Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.kill, ExtLftCtx.forbidden, Finset.mem_union, Finset.mem_inter] at hx ⊢
  tauto

theorem ExtLftCtx.forbidden_withExists_diff_subset (Γ : ExtLftCtx) (s : Finset Lifetime) :
    (Γ.withExists (Γ.exists \ s)).forbidden ⊆ Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.withExists, ExtLftCtx.forbidden, Finset.mem_union, Finset.mem_sdiff]
    at hx ⊢
  tauto

theorem ExtLftCtx.forbidden_extendC_subset (Γ : ExtLftCtx) (C : List LftOptConstraint) :
    (Γ.extendC C).forbidden ⊆ Γ.forbidden := by
  intro x hx
  simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.forbidden, Finset.mem_union,
    Finset.mem_inter] at hx ⊢
  tauto

namespace ExtSubtypeMode.ModeOk

variable {Γ : ExtLftCtx} {m : ExtSubtypeMode}

theorem mono {Γ₂ : ExtLftCtx} (hF : Γ₂.forbidden ⊆ Γ.forbidden) (h : ModeOk Γ m) :
    ModeOk Γ₂ m :=
  fun ρ hm => (h ρ hm).mono hF

theorem strict (Γ : ExtLftCtx) (m : ExtSubtypeMode) : ModeOk Γ m.strict := by
  intro ρ h
  cases m with
  | regular => cases h
  | fnptr => cases h
  | sharedStrict => cases h
  | sharedExists _ => cases h

theorem regular (Γ : ExtLftCtx) : ModeOk Γ .regular := fun _ h => by cases h

theorem extAdtMode (Γ : ExtLftCtx) (T_d : TypeDecl) (j : Nat) (m : ExtSubtypeMode) :
    ModeOk Γ (T_d.extAdtMode j m.strict) := by
  intro ρ h
  unfold TypeDecl.extAdtMode at h
  split at h
  · cases h
  · exact strict Γ m ρ h

theorem share {β : Option Lifetime} (hβ : Γ.NotForbidden β) (m : ExtSubtypeMode) :
    ModeOk Γ (m.share β) := by
  intro ρ h
  unfold ExtSubtypeMode.share at h
  split at h
  · cases h
  · cases h
    exact hβ

theorem cross (h : ModeOk Γ m) {β : Option Lifetime} (hβ : Γ.NotForbidden β) (Γ₀ : LftCtx) :
    ModeOk Γ (m.cross Γ₀ β) := by
  intro ρ hm
  cases m with
  | regular => cases hm
  | fnptr => cases hm
  | sharedStrict => cases hm
  | sharedExists ρ₀ =>
      simp only [ExtSubtypeMode.cross] at hm
      split_ifs at hm
      · cases hm
        exact h _ rfl
      · cases hm
        exact hβ

end ExtSubtypeMode.ModeOk

namespace LftSet.Retarget

variable {Γ : LftCtx} {Α Α' : LftSet}

theorem empty : LftSet.Retarget Γ ∅ Α' := fun β hβ => absurd hβ (Finset.notMem_empty β)

theorem insert (h : LftSet.Retarget Γ Α Α') (β : Option Lifetime) :
    LftSet.Retarget Γ (Insert.insert β Α) (Insert.insert β Α') := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Or.inl (Finset.mem_insert_self _ _)
  · exact (h x hx).imp_left (Finset.mem_insert_of_mem)

theorem kill (h : LftSet.Retarget Γ Α Α') (α : Option Lifetime) :
    LftSet.Retarget (Γ.kill α) Α Α' :=
  fun β hβ => (h β hβ).imp_right (fun hd => (Ctx.Le.kill_self Γ α).lftDead hd)

theorem filterLe {Γ₀ : LftCtx} (hle : Ctx.Le Γ₀ Γ) (h : LftSet.Retarget Γ Α Α')
    (μ : Option Lifetime) :
    LftSet.Retarget Γ (LftSet.filterLe Γ₀ μ Α) (LftSet.filterLe Γ μ Α') := by
  intro β hβ
  rcases LftSet.filterLe_ctxLe hle β hβ with h1 | h1
  · exact LftSet.filterLe_change h β h1
  · exact Or.inr h1

end LftSet.Retarget

namespace ExtLftCtx.MonoLe

variable {Γ Γ' : ExtLftCtx}

theorem forbidden_eq (h : Γ.MonoLe Γ') : Γ'.forbidden = Γ.forbidden := by
  simp [ExtLftCtx.forbidden, h.2.1, h.2.2.1, h.2.2.2.1]

theorem consumed_right (h : Γ.MonoLe Γ') : Γ'.consumed = ∅ := h.2.2.2.1.trans h.2.2.2.2

theorem notForbidden (h : Γ.MonoLe Γ') {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    Γ'.NotForbidden α :=
  hα.mono h.forbidden_eq.le

theorem noForbidden (h : Γ.MonoLe Γ') {τ : Value} (hτ : Γ.NoForbidden τ) :
    Γ'.NoForbidden τ := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  rw [h.forbidden_eq]
  exact hτ

theorem sealed (h : Γ.MonoLe Γ') : Γ.seal.MonoLe Γ'.seal :=
  ⟨h.1, rfl, rfl, by simp [ExtLftCtx.seal, h.forbidden_eq],
    by simp [ExtLftCtx.seal, ExtLftCtx.forbidden, h.2.1, h.2.2.2.2]⟩

theorem restrict (h : Γ.MonoLe Γ') (α : Option Lifetime) :
    (Γ.restrict α).MonoLe (Γ'.restrict α) :=
  ⟨h.1, by simp [ExtLftCtx.restrict, h.2.1], by simp [ExtLftCtx.restrict, h.2.2.1],
    by simp [ExtLftCtx.restrict, h.2.1, h.2.2.1, h.2.2.2.1],
    by simp [ExtLftCtx.restrict, h.2.1, h.2.2.2.2]⟩

theorem kill (h : Γ.MonoLe Γ') (α : Option Lifetime) : (Γ.kill α).MonoLe (Γ'.kill α) :=
  ⟨h.1.kill α, by simp [ExtLftCtx.kill, h.2.1], by simp [ExtLftCtx.kill, h.2.2.1], h.2.2.2.1,
    h.2.2.2.2⟩

theorem withExists_diff (h : Γ.MonoLe Γ') (s : Finset Lifetime) :
    (Γ.withExists (Γ.exists \ s)).MonoLe (Γ'.withExists (Γ'.exists \ s)) :=
  ⟨h.1, by simp [ExtLftCtx.withExists, h.2.1], by simp [ExtLftCtx.withExists, h.2.2.1],
    h.2.2.2.1, h.2.2.2.2⟩

theorem extendC_diff (h : Γ.MonoLe Γ') (s : Finset Lifetime) (C : List LftOptConstraint) :
    ((Γ.withExists (Γ.exists \ s)).extendC C).MonoLe
      ((Γ'.withExists (Γ'.exists \ s)).extendC C) :=
  ⟨Ctx.Le.extend h.1 (fun _ hβ => absurd hβ List.not_mem_nil) C,
    by simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, h.2.1],
    by simp [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, h.2.2.1], h.2.2.2.1,
    h.2.2.2.2⟩

theorem split (h : Γ.MonoLe Γ') {Γs : List ExtLftCtx} (hs : Γ.Split Γs) :
    Γ'.Split (List.replicate Γs.length Γ') ∧ ∀ k (hk : k < Γs.length), Γs[k].MonoLe Γ' := by
  refine ⟨ExtLftCtx.split_replicate h.2.2.1 _, fun k hk => ?_⟩
  have hsub : ∀ j : Fin Γs.length, Γs[j].exists = ∅ := by
    intro j
    apply Finset.subset_empty.mp
    intro y hy
    rw [← h.2.1, hs.2.1]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hy⟩
  have hYk : Γ'.consumed = Γs[k].consumed := by
    have hc := hs.2.2.2 ⟨k, hk⟩
    simp only [Fin.getElem_fin] at hc
    rw [h.2.2.2.1, hc]
    symm
    apply Finset.union_eq_left.mpr
    intro x hx
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
    have hj' := hsub j
    simp only [Fin.getElem_fin] at hj'
    rw [hj'] at hj
    exact absurd hj (Finset.notMem_empty x)
  refine ⟨?_, by simpa using hsub ⟨k, hk⟩, h.2.2.1, hYk, hYk.symm.trans h.consumed_right⟩
  have hc := hs.1 ⟨k, hk⟩
  simp only [Fin.getElem_fin] at hc
  rw [hc]
  exact h.1

end ExtLftCtx.MonoLe

end BorrowCheck.BC

end
