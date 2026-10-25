module

public import BorrowCheck.BC.ExtSubtyping
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.ExtModes
public import BorrowCheck.Tactics.RestrictRec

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

/-- **Context weakening for extended subtyping**, in contexts in which no
    lifetime may be bound: the counterpart of `Subtype.mono`. -/
theorem ExtSubtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value}
    (hle : Ctx.Le Γ.ctx Γ'.ctx) (hX : Γ.exists = ∅) (hX' : Γ'.exists = ∅)
    (hY : Γ'.consumed = Γ.consumed)
    (h : ExtSubtype D Δ Γ Α m τ τ') :
    ExtSubtype D Δ Γ' Α m τ τ' := by
  -- TODO(exadt-w3): induction on extended subtyping (mutually with
  -- `ExtForgettable.mono`), as for `Subtype.mono`. With `exists = ∅` every premise context (`seal`, `restrict`, `kill`, `extend`, `Split`)
  -- has `exists = ∅` and the same consumed set in `Γ` and `Γ'`, so the forbidden sets
  -- agree. The modes do not: `cross(Γ'.ctx, m, β^?)` of ExtSubtype-MutableBorrow-Exists
  -- and ExtSubtype-Shared-ReservedLoan-Exists may differ from `cross(Γ.ctx, m, β^?)`
  -- (`shared-strict` may become `shared-exists(ρ^?)`, and `shared-exists(β^?)` may become
  -- `shared-exists(ρ^?)` with `Γ' ⊢ ρ ≡ β`). The induction needs the mode-change lemmas
  -- `strict_to_shared` (`shared-strict ⇒ shared-exists`) and "a derivation in
  -- `shared-exists(β^?)` is one in `shared-exists(ρ^?)` when `Γ ⊢ ρ ≡ β`" (the -View rules
  -- instantiate at equivalent lifetimes; ExtSubtype-Trans with a field-wise step).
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

/-- Context weakening for extended subtyping in `ext(Γ₀)`. -/
theorem ExtSubtype.mono_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ₀' : LftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (hle : Ctx.Le Γ₀ Γ₀')
    (h : ExtSubtype D Δ (.ext Γ₀) Α m τ τ') :
    ExtSubtype D Δ (.ext Γ₀') Α m τ τ' :=
  ExtSubtype.mono (Γ := .ext Γ₀) (Γ' := .ext Γ₀') hle rfl rfl rfl h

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
  -- TODO(exadt-w3): induction on extended subtyping, as for
  -- `SubtypeM.shared_change_alpha`; the premises in `strict(m)`, `share(m, β^?)` and
  -- `cross(Γ, m, β^?)` stay in shared modes.
  sorry

/-- **A reserved borrow is only seen as a live mutable borrow once activated**: the
    counterpart of the first component of `SharedSubtype.resBorrow_view`. -/
theorem ExtSubtype.resBorrow_mutBorrow_dead {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {α β : Option Lifetime} {γ : Lifetime}
    {p f promise current : Value} (hm : m.IsShared)
    (h : ExtSubtype D Δ (.ext Γ₀) Α m (.resBorrow α p β f) (.mutBorrow (some γ) promise current))
    (hγ : LftLive Γ₀ γ) :
    LftDead Γ₀ α := by
  -- TODO(exadt-w3): induction on extended subtyping, as for
  -- `SharedSubtype.resBorrow_view` (`CurrentObservation.backward`): the only rule
  -- leaving reserved borrows for mutable borrows is ExtSubtype-ReservedBorrow-Activate.
  sorry

/-- **Retargeting the enclosing shared-loan set** of an extended subtyping
    derivation: the counterpart of `Subtype.retarget_alpha`. -/
theorem ExtSubtype.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α Α' : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ')
    (hΑ : ∀ β ∈ Α, LftDead Γ.ctx β ∨ ∃ γ ∈ Α', LftLe Γ.ctx β γ) :
    ExtSubtype D Δ Γ Α' m τ τ' := by
  -- TODO(exadt-w3): induction on extended subtyping, as for `Subtype.retarget_alpha`
  -- (the enclosing shared-loan set is only consulted by the shared-loan rules and
  -- filtered under mutable borrows and reserved loans).
  sorry

/-- **Extended subtyping preserves well-formedness** (closed world): the
    counterpart of `Subtype.wellFormedL_iff`. -/
theorem ExtSubtype.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') (hc : τ.Closed := by lcv_close) :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ := by
  -- TODO(exadt-w3): induction on extended subtyping, as for `Subtype.wellFormedL_iff`;
  -- the constructor rules instantiate the existential lifetimes, which `well_formed`
  -- compares up to layout compatibility (`TypeDecl.fieldTypes_compat_of_args`).
  sorry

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

/-- The extended mode corresponding to a mode of subtyping: `shared` is
    `shared-strict` (`doc/BC/07-extended-subtyping.typ`, § Modes). -/
def SubtypeMode.toExt : SubtypeMode → ExtSubtypeMode
  | .regular => .regular
  | .shared => .sharedStrict
  | .fnptr => .fnptr

/-- **Subtyping is extended subtyping** in `ext(Γ)`, where no lifetime may be bound
    and none is consumed (the planned `Subtype.toExt`). -/
theorem SubtypeM.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {τ τ' : Value} (h : SubtypeM D Δ Γ Α m τ τ') :
    ExtSubtype D Δ (.ext Γ) Α m.toExt τ τ' := by
  -- TODO(exadt-w3): induction on subtyping; every rule of `SubtypeM` is the rule of
  -- the same name of `ExtSubtype` in `ext(Γ)` (no forbidden lifetime, no lifetime to
  -- bind), the `shared` rules being those of `shared-strict`, except that entering a
  -- shared borrow switches to `shared-exists(β^?)`, which needs
  -- `ExtSubtype.strict_to_shared`.
  sorry

/-- `Subtype.toExt` at the regular mode. -/
theorem Subtype.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') :
    ExtSubtype D Δ (.ext Γ) Α .regular τ τ' :=
  SubtypeM.toExt h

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

/-- Shared subtyping is extended subtyping in any shared mode of `ext(Γ)`. -/
theorem SharedSubtype.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : ExtSubtypeMode}
    {τ τ' : Value} (hm : m.IsShared) (h : SharedSubtype D Δ Γ τ τ') :
    ExtSubtype D Δ (.ext Γ) ∅ m τ τ' :=
  ExtSubtype.strict_to_shared hm (SubtypeM.toExt h)

/-- **Retargeting the enclosing shared-loan set** of an extended forgettability
    derivation: the counterpart of `Forgettable.change_alpha`. -/
theorem ExtForgettable.change_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : LftSet} {inside : Bool} {τ : Value}
    (h : ExtForgettable D Δ Γ μ Α inside τ)
    (hΑ : ∀ β ∈ Α, inside = true ∨ LftDead Γ.ctx β ∨ ∃ γ ∈ Α', LftLe Γ.ctx β γ) :
    ExtForgettable D Δ Γ μ Α' inside τ := by
  -- TODO(exadt-w3): induction on extended forgettability, as for
  -- `Forgettable.change_alpha` (the set is only consulted by
  -- ExtForgettable-SharedLoan and filtered under mutable borrows).
  sorry

/-- Inside a mutable borrow the enclosing shared-loan set of an extended
    forgettability derivation is inert. -/
theorem ExtForgettable.change_alpha_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : LftSet} {τ : Value}
    (h : ExtForgettable D Δ Γ μ Α true τ) :
    ExtForgettable D Δ Γ μ Α' true τ :=
  h.change_alpha (fun _ _ => Or.inl rfl)

/-- **Forgettability outside a borrow implies forgettability inside one**: the
    counterpart of `Forgettable.inside_true`. -/
theorem ExtForgettable.inside_true {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {τ : Value}
    (h : ExtForgettable D Δ Γ μ Α false τ) :
    ExtForgettable D Δ Γ μ Α true τ := by
  -- TODO(exadt-w3): induction on extended forgettability, as for
  -- `Forgettable.inside_true` (`inside` is only read by ExtForgettable-SharedLoan and
  -- the loan rules, whose side conditions are weaker inside a borrow).
  sorry

/-- **Context weakening for extended forgettability**, in contexts in which no
    lifetime may be bound: the counterpart of `Forgettable.mono`. -/
theorem ExtForgettable.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hle : Ctx.Le Γ.ctx Γ'.ctx) (hX : Γ.exists = ∅) (hX' : Γ'.exists = ∅)
    (hY : Γ'.consumed = Γ.consumed)
    (h : ExtForgettable D Δ Γ μ Α inside τ) :
    ExtForgettable D Δ Γ' μ Α inside τ := by
  -- TODO(exadt-w3): induction on extended forgettability, as for `Forgettable.mono`,
  -- together with `ExtSubtype.mono`.
  sorry

/-- **Plain forgettability is extended forgettability in `ext(Γ)`** (no enclosing
    mutable borrow being forgotten). -/
theorem Forgettable.toExt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value} (h : Forgettable D Δ Γ Α inside τ) :
    ExtForgettable D Δ (.ext Γ) none Α inside τ := by
  -- TODO(exadt-w3): induction on `h`; in `ext(Γ)` nothing is forbidden, the
  -- context splits trivially, and `Forgettable-Cons` is `ExtForgettable-Cons`.
  sorry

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
  -- TODO(exadt-w3): induction on extended subtyping, as for `SubtypeM.mode_mono`
  -- (with `ExtSubtype.strict_to_shared` for the premises in `shared-strict`).
  sorry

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

end BorrowCheck.BC

end
