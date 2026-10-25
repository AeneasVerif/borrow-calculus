module

public import BorrowCheck.BC.ExtSubtyping
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.CompatClosed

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
    lifetimes: the counterpart of `Subtype.mono`. -/
theorem ExtSubtype.mono_withExists {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (hle : Ctx.Le Γ.ctx Γ'.ctx) (hX : Γ'.exists = Γ.exists)
    (hY : Γ'.consumed = Γ.consumed)
    (h : ExtSubtype D Δ Γ Α m τ τ') :
    ExtSubtype D Δ Γ' Α m τ τ' := by
  -- TODO(exadt-w3): induction on extended subtyping, as for `Subtype.mono`; the
  -- `shared-exists` modes reached by `cross` may differ in the weaker context and
  -- the `-View` rules then instantiate the existential lifetimes with equivalent
  -- lifetimes, so the induction must carry an ordering on modes. `restrict` only
  -- grows the bindable set in the weaker context; the `kill(Γ, β^?)` of
  -- ExtForgettable-MutableBorrow keeps the bindable lifetimes that stay live, so a
  -- lifetime of `Γ.exists` killed in `Γ'.ctx.kill β` but not in `Γ.ctx.kill β` must
  -- not be bound below a forgotten mutable borrow (check, or add this hypothesis).
  sorry

/-- **Context weakening for extended subtyping**, in contexts in which no
    lifetime may be bound: the counterpart of `Subtype.mono`. -/
theorem ExtSubtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value}
    (hle : Ctx.Le Γ.ctx Γ'.ctx) (hX : Γ.exists = ∅) (hX' : Γ'.exists = ∅)
    (hY : Γ'.consumed = Γ.consumed)
    (h : ExtSubtype D Δ Γ Α m τ τ') :
    ExtSubtype D Δ Γ' Α m τ τ' :=
  h.mono_withExists hle (hX'.trans hX.symm) hY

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
    bindable lifetimes `X ⊆ Γ₀.live ∖ Γ₀.frozen` has a counterpart in a weaker
    context `Γ₀'`, for some bindable set `X' ⊆ Γ₀'.live ∖ Γ₀'.frozen`. -/
theorem ExtSubtype.mono_pinned {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ₀' : LftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} {X : Finset Lifetime} (hle : Ctx.Le Γ₀ Γ₀')
    (hX : X ⊆ Γ₀.live \ Γ₀.frozen)
    (h : ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m τ τ') :
    ∃ X' ⊆ Γ₀'.live \ Γ₀'.frozen, ExtSubtype D Δ ⟨Γ₀', X', ∅⟩ Α m τ τ' := by
  -- TODO(exadt-w3): induction on extended subtyping, as for `ExtSubtype.mono`; the
  -- lifetimes of `X` bound by the constructor rules must be replaced by lifetimes
  -- still live and not frozen in `Γ₀'` (context weakening with bindable lifetimes).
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

/-- **Extended subtyping preserves closedness**: the counterpart of
    `Subtype.closed_iff`. -/
theorem ExtSubtype.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') :
    τ.Closed ↔ τ'.Closed := by
  -- TODO(exadt-w3): induction on extended subtyping, as for `Subtype.closed_iff`.
  sorry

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
  -- TODO(exadt-w3): induction on extended subtyping: the recursive premises of the
  -- rules use `strict(m)`, `share(m, β^?)`, `.sharedStrict` (independent of the shared
  -- mode `m`), `m` itself, or `cross(Γ, m, β^?)`, which is `shared-strict` or a shared
  -- mode; the `is_shared(m)` guards hold in every shared mode.
  sorry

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
  -- TODO(exadt-w3): induction on extended subtyping, as for `SubtypeM.toShape`; the
  -- constructor rules instantiate the existential lifetimes, which shapes ignore.
  sorry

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
    Compat D τ τ' := by
  -- TODO(exadt-w3): as for `SubtypeM.toCompatRec`, from `ExtSubtype.wellFormedL_iff`
  -- and `ExtSubtype.toShape` (`Compat.ofShapeRec`).
  sorry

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
    Compat D τ τ' := by
  -- TODO(exadt-w3): as for `SubtypeM.toCompatRec_target`, from
  -- `ExtSubtype.wellFormedL_iff` and `ExtSubtype.toShape`.
  sorry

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
