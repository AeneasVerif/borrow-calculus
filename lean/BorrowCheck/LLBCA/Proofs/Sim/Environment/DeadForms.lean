module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Anchors
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.BC.Proofs.ReplaceBot
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Sticky dead forms: the BC header of a mutable borrow (proof layer)

`reports/bc3-hcs-design-v17.md` R27.9 §2.1, R27.10 §1, §4 (F2, F7) and R27.15 §1 (headers in every
binding). These are the predicates `Env.BCHeaderAt`, `Env.HeaderGoodOrNone` and the old
header-relative dead forms (Lean-only, being deleted in R2c), and the E2 conjuncts `dead_forms`,
`dead_forms_anon`, `dead_forms_outer`, `unfit_frozen` and `pinned_dead_forms` (R27.21–R27.25). -/

/-- `π` is visible in the value of its own binding, named or anonymous (`Value.VisibleAlong`):
    the header-relevant form of `Env.VisiblePath`, which also asks the binding to be named. -/
def Env.VisibleInBinding (Ω : Env) (π : Path) : Prop :=
  ∃ b v, Ω.bindings[π.pos]? = some (b, v) ∧ v.VisibleAlong π.projs

/-- `π` is visible up to folded values in the value of its own binding, named or anonymous. -/
def Env.VisibleUpToFoldedInBinding (Ω : Env) (π : Path) : Prop :=
  ∃ b v, Ω.bindings[π.pos]? = some (b, v) ∧ v.VisibleAlongUpToFolded π.projs

theorem Env.VisiblePath.inBinding {Ω : Env} {π : Path} (h : Ω.VisiblePath π) :
    Ω.VisibleInBinding π := by
  obtain ⟨x, v, hx, hv⟩ := h
  exact ⟨_, v, hx, hv⟩

theorem Env.VisiblePathUpToFolded.inBinding {Ω : Env} {π : Path}
    (h : Ω.VisiblePathUpToFolded π) : Ω.VisibleUpToFoldedInBinding π := by
  obtain ⟨x, v, hx, hv⟩ := h
  exact ⟨_, v, hx, hv⟩

/-- A position visible in a named binding is visible. -/
theorem Env.VisibleInBinding.visiblePath {Ω : Env} {π : Path} (h : Ω.VisibleInBinding π)
    {x : String} {v : Value} (hx : Ω.bindings[π.pos]? = some (BC.Binder.named x, v)) :
    Ω.VisiblePath π := by
  obtain ⟨b, u, hb, hu⟩ := h
  rw [hx, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨-, rfl⟩ := hb
  exact ⟨x, _, hx, hu⟩

/-- `Env.BCHeaderAt D Ω π_b β P C`: the *BC header* of the position `π_b` of `Ω` is the
    mutable-borrow type `&β mut (P | C)` that the nearest BC-typed ancestor assigns to `π_b`
    (R27.9 §2.1, R27.10 F7):
    * `visible`: `π_b` is visible in the value of its binding (`Env.VisibleInBinding`), so its BC
      type is the BC view of the value read there, which is `&β mut (P | C)`;
    * `folded`: `π_b` is the position `R` inside the field `k` of a folded ADT value with no
      anchor (`ζ = none`) at a position `π_f` visible up to folded values in the value of its
      binding, `R` is visible from the field value (so no folded value lies strictly between), and
      the declared field type `T_d.field_types n α⃗ τ⃗ η⃗ [k]` reads `&β mut (P | C)` along `R`
      through structural heads (`BC.Ty.StructAt`: no `⊥` above).

    Every binding, named, held or anonymous, has headers, read through its own value (R27.15 §1).
    No other position has a header. In particular (R27.10 F7): below a virtual `⊥`, inside the
    content of a non-visible reserved loan, of a cyclic reserved loan, of a pinned or cyclic
    mutable borrow, in a type-variable payload (visibility does not enter them), at a `⊥` region of
    a folded field type (`StructAt` stops at a `⊥`), and in an anchored fold's fields (`ζ = none` is
    required). -/
inductive Env.BCHeaderAt (D : BC.DeclCtx) (Ω : Env) (π_b : Path)
    (β : Option Lifetime) (P C : BC.Ty) : Prop where
  | visible {v : Value} :
      Ω.VisibleInBinding π_b →
      EnvRead Ω π_b v →
      v.toBC = .mutBorrow β P C →
      Env.BCHeaderAt D Ω π_b β P C
  | folded {π_f : Path} {k : Nat} {R : BC.PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {v : Value} {T_d : BC.TypeDecl} {τf : BC.Ty} :
      π_b.pos = π_f.pos →
      π_b.projs = π_f.projs ++ .field k :: R.toLLBCA →
      Ω.VisibleUpToFoldedInBinding π_f →
      EnvRead Ω π_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
      vs[k]? = some v →
      v.VisibleAlong R.toLLBCA →
      D.HasTypeDecl T T_d →
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τf →
      BC.Ty.StructAt τf R (.mutBorrow β P C) →
      Env.BCHeaderAt D Ω π_b β P C

/-- The BC header of `π_b` (`Env.BCHeaderAt`) is absent, or good in `Θ` (`C ≤ P`). A proof tool
    (R27.23 §2: no conjunct of the simulation invariant reads it any more). -/
def Env.HeaderGoodOrNone (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (π_b : Path)
    (Θ : LftCtx) : Prop :=
  (∀ β P C, ¬ Ω.BCHeaderAt D π_b β P C) ∨
    ∃ β P C, Ω.BCHeaderAt D π_b β P C ∧ BC.Subtype D Δ.toBC Θ ∅ C P

/-! ## E2 and its companions (R27.21–R27.25)

`doc/Proofs/llbca.typ`, § Self-referential values, *Dead forms*. `held` is the list `H` of the held
operand values; `Env.consAnonList held Ω` is `Ω_H`. -/

/-- `π_b` lies in a named binding of the current frame of `Ω_H`, or in a binding pushed for `H`. -/
def Env.NamedOrHeldAt (held : List Value) (Ω : Env) (π_b : Path) : Prop :=
  π_b.pos < held.length ∨
    (¬ (Env.consAnonList held Ω).OutsideCurFrame π_b ∧
      ∃ x u, (Env.consAnonList held Ω).bindings[π_b.pos]? = some (BC.Binder.named x, u))

/-- `π_b` lies in an anonymous binding of the current frame of `Ω` (not a held value). -/
def Env.PersistentAnonAt (held : List Value) (Ω : Env) (π_b : Path) : Prop :=
  held.length ≤ π_b.pos ∧ ¬ (Env.consAnonList held Ω).OutsideCurFrame π_b ∧
    ∃ u, (Env.consAnonList held Ω).bindings[π_b.pos]? = some (BC.Binder.anon, u)

/-- `dead_forms(𝒟, Δ, Γ, H, Ω)` (E2): a dead mutable borrow of the current frame, not inside a
    folded value hiding its initial lifetime or a lifetime of its anchor chain, lying in a named
    binding or in a held value, has its give-back typing in every weakening of `Γ` that makes the
    named bindings and the held values endable. -/
@[typst "pdeadforms" [true, true, true, true, true] false]
def Env.DeadForms (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (held : List Value) (Ω : Env) :
    Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead (Env.consAnonList held Ω) π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    Env.NamedOrHeldAt held Ω π_b →
    ¬ (Env.consAnonList held Ω).InsideFoldedHidingChain π_b α₀ →
    ∀ Γ' : LftCtx, BC.Ctx.Le Γ Γ' →
      BC.Env.Endable D Δ.toBC Γ' Ω.toBC →
      (∀ v ∈ held, BC.Ty.Endable D Δ.toBC Γ' v.toBC) →
      HasType D Δ (Env.hctx Γ' (Env.consAnonList held Ω)) ∅ w τ_p

/-- `dead_forms_anon(𝒟, Δ, Γ, H, Ω)`: a dead mutable borrow in a persistent anonymous binding of the
    current frame, not inside a folded value hiding its chain, keeps its give-back typing. -/
@[typst "pdeadformsanon" [true, true, true, true, true] false]
def Env.DeadFormsAnon (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (held : List Value)
    (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead (Env.consAnonList held Ω) π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    Env.PersistentAnonAt held Ω π_b →
    ¬ (Env.consAnonList held Ω).InsideFoldedHidingChain π_b α₀ →
    HasType D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ w τ_p

/-- `dead_forms_outer(𝒟, Δ, Γ, Ω)`: outside the current frame, a dead mutable borrow not inside a
    folded value hiding its chain has its give-back typing, or an initial lifetime that cannot die
    or lose protection in the callee. -/
@[typst "pdeadformsouter" [true, true, true, true] false]
def Env.DeadFormsOuter (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ → Ω.OutsideCurFrame π_b →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨ α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω

/-- `outer_prot_forms(𝒟, Δ, Γ, Ω)`: outside the current frame, a dead mutable borrow at a path that
    is not visible, not inside a folded value hiding its chain, whose initial lifetime is hidden and
    protected but neither frozen nor frozen-reached, has its give-back typing. -/
@[typst "pouterprotforms" [true, true, true, true] false]
def Env.OuterProtForms (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ → Ω.OutsideCurFrame π_b → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → α₀ ∈ Env.prot Γ Ω → α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- The live half of `outer_prot_forms(𝒟, Δ, Γ, Ω)` (F-OUT2, design R27.37 §5, kill-step half only):
    outside the current frame, a live mutable borrow at a path that is not visible, not inside a
    folded value hiding its chain, whose initial lifetime `α₀` is hidden and protected but neither
    frozen nor frozen-reached, keeps its kill-step at `α₀`. The reference's `outer_prot_forms` is
    the conjunction of `Env.OuterProtForms` (dead half) and this predicate. -/
def Env.OuterProtKillForms (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ → Ω.OutsideCurFrame π_b → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → α₀ ∈ Env.prot Γ Ω → α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p

/-- **P2-K-H** (round m287A; design `reports/bc3-wI-m281.md` cp. 2, attacked and adopted in
    `reports/bc3-wC-m283.md`): F-OUT2's gate (`Env.OuterProtKillForms`: outside the current frame,
    not visible, off the folds hiding the chain, `α₀` hidden, protected, neither frozen nor
    frozen-reached) at a HIDDEN view `a ≠ α₀`, concluded at the VIEW. Outer-only on purpose (the
    current-frame version is FALSE after a realization pass, crate MP of `reports/bc3-wD-m108.md`).
    It is strictly stronger than F-OUT2 at its subjects (`reports/bc3-wC-m283.md` fact 5); a P2-K-H
    subject's view lies in `α₀`'s chain and is neither frozen nor frozen-reached (fact 7). -/
def Env.OuterProtKillFormsH_m281I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ → Ω.OutsideCurFrame π_b → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → α₀ ∈ Env.prot Γ Ω → α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω →
    a ∈ Ω.hidden.toFinset → a ≠ α₀ →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- `dead_forms_outer` implies `outer_prot_forms`, its restriction. -/
theorem Env.OuterProtForms.of_deadFormsOuter {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.DeadFormsOuter D Δ Γ Ω) : Env.OuterProtForms D Δ Γ Ω :=
  fun π_b ℓ α₀ τ_p_0 τ_p w hr hex ho _ _ _ hfz =>
    (h π_b ℓ α₀ τ_p_0 τ_p w hr hex ho).resolve_right hfz

/-- The class condition of `unfit_frozen` at the position `π_b` with
    initial lifetime `α₀`: frozen or frozen-reached outside the current frame, and visible or
    protected inside it. -/
def Env.BadHeaderClass (Γ : LftCtx) (Ω : Env) (π_b : Path) (α₀ : Lifetime) : Prop :=
  (Ω.OutsideCurFrame π_b → α₀ ∈ Γ.frozen ∪ Env.frz Γ Ω) ∧
  (¬ Ω.OutsideCurFrame π_b → α₀ ∉ Ω.hidden.toFinset ∨ α₀ ∈ Env.prot Γ Ω)

/-- `unfit_frozen(𝒟, Δ, Γ, Ω)`: a dead mutable borrow of a named binding that lacks its give-back
    typing, not inside a folded value hiding its chain, has its initial lifetime frozen or
    frozen-reached outside the current frame, and visible or protected inside it. -/
@[typst "punfitfrozen" [true, true, true, true] false]
def Env.UnfitFrozen (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    (∃ x u, Ω.bindings[π_b.pos]? = some (BC.Binder.named x, u)) →
    Env.BadHeaderClass Γ Ω π_b α₀

/-- `π` enters the content of a pinned or cyclic mutable borrow (of a binding of any kind). -/
def Env.EntersPinnedContent (Ω : Env) (π : Path) : Prop :=
  ∃ (b : Binder) (root : Value) (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u : Value),
    Ω.bindings[π.pos]? = some (b, root) ∧ π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
    ((∃ ℓ α₀ β τ_p_0 τ_p τ_c v, u = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v) ∨
      (∃ ℓ Α_c β τ_p_0 τ_c_0 τ_p τ_c v, u = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_c_0 τ_p τ_c v))

/-- `pinned_dead_forms(𝒟, Δ, Γ, Ω)`: a dead plain mutable borrow inside the content of a pinned or
    cyclic mutable borrow, whose initial lifetime is hidden and not protected, not inside a folded
    value hiding its chain, has its give-back typing. -/
@[typst "ppinneddeadforms" [true, true, true, true] false]
def Env.PinnedDeadForms (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → Ω.EntersPinnedContent π_b →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- **A header only depends on the binding it is in**: two positions with the same binding and
    the same projections have the same headers. -/
theorem Env.BCHeaderAt.of_binding_eq {D : BC.DeclCtx} {Ω Ω' : Env} {π π' : Path}
    (hb : Ω.bindings[π.pos]? = Ω'.bindings[π'.pos]?) (hp : π.projs = π'.projs)
    {β : Option Lifetime} {P C : BC.Ty} (h : Ω.BCHeaderAt D π β P C) :
    Ω'.BCHeaderAt D π' β P C := by
  have hl : Ω.lookup π.pos = Ω'.lookup π'.pos := by simp only [Env.lookup, hb]
  cases h with
  | visible hv hr he =>
      obtain ⟨b, v, hbv, hva⟩ := hv
      obtain ⟨hlk, hrd⟩ := hr
      exact .visible ⟨b, v, hb ▸ hbv, hp ▸ hva⟩ ⟨hl ▸ hlk, hp ▸ hrd⟩ he
  | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hr hk hvis hd hτf hst =>
      obtain ⟨b, root, hbr, hra⟩ := hvf
      obtain ⟨hlk, hrd⟩ := hr
      refine .folded (π_f := ⟨π'.pos, π_f.projs⟩) rfl (hp ▸ hprojs) ⟨b, root, ?_, hra⟩
        ⟨?_, hrd⟩ hk hvis hd hτf hst
      · rw [← hb, hpos]; exact hbr
      · rw [← hl, hpos]; exact hlk

theorem Env.BCHeaderAt.binding_eq_iff {D : BC.DeclCtx} {Ω Ω' : Env} {π π' : Path}
    (hb : Ω.bindings[π.pos]? = Ω'.bindings[π'.pos]?) (hp : π.projs = π'.projs)
    {β : Option Lifetime} {P C : BC.Ty} :
    Ω.BCHeaderAt D π β P C ↔ Ω'.BCHeaderAt D π' β P C :=
  ⟨Env.BCHeaderAt.of_binding_eq hb hp, Env.BCHeaderAt.of_binding_eq hb.symm hp.symm⟩

/-- A structural read along `P₁ ++ P₂` passes through a node at `P₁`. -/
theorem BC.Ty.StructAt.split_arlShapes {σ u : BC.Ty} :
    ∀ {P₁ P₂ : BC.PathElems}, BC.Ty.StructAt σ (P₁ ++ P₂) u →
      ∃ N, BC.Ty.StructAt σ P₁ N ∧ BC.Ty.StructAt N P₂ u := by
  intro P₁
  induction P₁ generalizing σ with
  | nil => exact fun h => ⟨σ, .nil, h⟩
  | cons e P₁ ih =>
      intro P₂ h
      cases h with
      | box h =>
          obtain ⟨N, h₁, h₂⟩ := ih h
          exact ⟨N, .box h₁, h₂⟩
      | tuple hget h =>
          obtain ⟨N, h₁, h₂⟩ := ih h
          exact ⟨N, .tuple hget h₁, h₂⟩
      | cons hget h =>
          obtain ⟨N, h₁, h₂⟩ := ih h
          exact ⟨N, .cons hget h₁, h₂⟩
      | mutBorrow h =>
          obtain ⟨N, h₁, h₂⟩ := ih h
          exact ⟨N, .mutBorrow h₁, h₂⟩

theorem Env.HeaderGoodOrNone.of_binding_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω Ω' : Env}
    {π π' : Path} {Θ : LftCtx} (hb : Ω.bindings[π.pos]? = Ω'.bindings[π'.pos]?)
    (hp : π.projs = π'.projs) (h : Ω.HeaderGoodOrNone D Δ π Θ) :
    Ω'.HeaderGoodOrNone D Δ π' Θ := by
  rcases h with hn | ⟨β, P, C, hh, hs⟩
  · exact .inl fun β P C hh => hn β P C (hh.of_binding_eq hb.symm hp.symm)
  · exact .inr ⟨β, P, C, hh.of_binding_eq hb hp, hs⟩

end BorrowCheck.LLBCA

end
