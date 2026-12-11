module

public import BorrowCheck.BC.Proofs.SubtypingRename
public import BorrowCheck.BC.Proofs.SubtypingCollapse
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

open scoped Classical

/-!
# Properties of BC subtyping: context weakening and `Α` relaxation

Continues `SubtypingBase`: monotonicity of the subtyping judgements in the
lifetime context (`SharedSubtype.mono`, `Subtype.mono`, `Forgettable.mono`),
relaxing the enclosing shared-loan set `Α`, and inverting derivations whose
target has a boxed shape (`Subtype.box_right_peel`). Weakening is the collapse
along the identity (`SubtypeM.collapse`).
-/

namespace BorrowCheck.BC

/-- Shared subtyping is preserved by context weakening. -/
theorem SharedSubtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v₀ v₁ : Ty}
    (hΓΓ' : Ctx.Le Γ Γ') (h : SharedSubtype D Δ Γ v₀ v₁) : SharedSubtype D Δ Γ' v₀ v₁ := by
  simpa only [Ty.substLifetimes_id, Option.map_id, Finset.image_id] using
    SubtypeM.collapse (σ := id) h (by rw [Option.map_id]; exact LftMorph.of_ctxLe hΓΓ')

/-- Subtyping is preserved by context weakening. -/
theorem SubtypeM.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {m : SubtypeMode} {v₀ v₁ : Ty}
    (hΓΓ' : Ctx.Le Γ Γ') (h : SubtypeM D Δ Γ Α m v₀ v₁) :
    SubtypeM D Δ Γ' Α m v₀ v₁ := by
  simpa only [Ty.substLifetimes_id, Option.map_id, Finset.image_id] using
    SubtypeM.collapse (σ := id) h (by rw [Option.map_id]; exact LftMorph.of_ctxLe hΓΓ')

/-- Variance-directed subtyping is preserved by context weakening. -/
theorem SubtypeMV.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {m : SubtypeMode}
    {p : Variance} {a b : Ty} (h : SubtypeMV D Δ Γ m p a b) (hΓ : Ctx.Le Γ Γ') :
    SubtypeMV D Δ Γ' m p a b := by
  cases h with
  | covariant h => exact .covariant (h.mono hΓ)
  | contravariant h => exact .contravariant (h.mono hΓ)
  | invariant h h' => exact .invariant (h.mono hΓ) (h'.mono hΓ)

/-- Subtyping is preserved by context weakening. -/
theorem Subtype.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (hΓΓ' : Ctx.Le Γ Γ') (h : Subtype D Δ Γ Α v₀ v₁) : Subtype D Δ Γ' Α v₀ v₁ :=
  SubtypeM.mono hΓΓ' h

theorem SharedSubtype.kill_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Ty} (α : Option Lifetime)
    (h : SharedSubtype D Δ Γ v₀ v₁) :
    SharedSubtype D Δ (Γ.killOpt α) v₀ v₁ :=
  h.mono (Ctx.Le.kill_self Γ α)

private theorem SharedSubtype.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Ty} (Alpha : Finset Lifetime)
    (h : SharedSubtype D Δ Γ v₀ v₁) :
    SharedSubtype D Δ (Γ.kill Alpha) v₀ v₁ :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)


/-- Forgettability is preserved by context weakening. -/
theorem Forgettable.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : LftSet}
    {inside : Bool} {v : Ty}
    (hΓΓ' : Ctx.Le Γ Γ') (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ' Α inside v := by
  simpa only [Ty.substLifetimes_id, Option.map_id, Finset.image_id] using
    Forgettable.collapse (σ := id) h (by rw [Option.map_id]; exact LftMorph.of_ctxLe hΓΓ')

theorem Subtype.kill_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} (α : Option Lifetime)
    (h : Subtype D Δ Γ Α v₀ v₁) :
    Subtype D Δ (Γ.killOpt α) Α v₀ v₁ :=
  h.mono (Ctx.Le.kill_self Γ α)

private theorem Subtype.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} (Alpha : Finset Lifetime)
    (h : Subtype D Δ Γ Α v₀ v₁) :
    Subtype D Δ (Γ.kill Alpha) Α v₀ v₁ :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)

/-- **Weakening in `Α`.** Enlarging the set of enclosing target-side shared
    loans can only add derivations. -/
theorem Subtype.mono_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) (hsub : Α ⊆ Α') :
    Subtype D Δ Γ Α' v₀ v₁ :=
  h.change_alpha (fun _ hβ => Or.inl (hsub hβ))

/-- In shared mode two shared loans are related whatever their lifetimes: Subtype-SharedLoan-Right
    followed by Subtype-Shared-SharedLoan-Left. -/
theorem SubtypeM.shrLoan_shared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {α β : Option Lifetime} {τ τ' : Ty} (h : SubtypeM D Δ Γ Α .shared τ τ') :
    SubtypeM D Δ Γ Α .shared (.shrLoan α τ) (.shrLoan β τ') :=
  .shrLoanRightOld rfl rfl
    (.sharedShrLoanLeftOld rfl rfl rfl (h.mono_alpha (Finset.subset_insert β Α)))

/-- A derivation with no enclosing shared loan is a derivation at any `Α`. -/
theorem SubtypeM.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ ∅ m v₀ v₁) :
    SubtypeM D Δ Γ Α m v₀ v₁ :=
  h.mono_alpha (Finset.empty_subset Α)

/-- A derivation with no enclosing shared loan is a derivation at any `Α`. -/
theorem Subtype.of_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ ∅ v₀ v₁) :
    Subtype D Δ Γ Α v₀ v₁ :=
  h.mono_alpha (Finset.empty_subset Α)

/-- A derivation all of whose enclosing shared loans are dead collapses to a
    derivation at `∅`: `Subtype-SharedLoan-Subsumed` at a dead lifetime is
    already covered by `Subtype-SharedLoan-Dead-Left`. -/
theorem SubtypeM.to_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) (hdead : ∀ β ∈ Α, LftDead Γ β) :
    SubtypeM D Δ Γ ∅ m v₀ v₁ :=
  h.change_alpha (fun β hβ => Or.inr (hdead β hβ))

/-- A derivation all of whose enclosing shared loans are dead collapses to a
    derivation at `∅`: `Subtype-SharedLoan-Subsumed` at a dead lifetime is
    already covered by `Subtype-SharedLoan-Dead-Left`. -/
theorem Subtype.to_empty_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) (hdead : ∀ β ∈ Α, LftDead Γ β) :
    Subtype D Δ Γ ∅ v₀ v₁ :=
  h.change_alpha (fun β hβ => Or.inr (hdead β hβ))

/-- **Relaxing the enclosing shared-loan set upwards.** Every lifetime of `Α`
    may be replaced by a longer one. `Α` is only ever tested *positively*, by
    `Subtype-SharedLoan-Subsumed`, whose premise `α? ≤ β?` composes with
    `β? ≤ β'?`; no rule tests it negatively.

    This is what lets the header transport rebuild `Subtype-SharedLoan` and
    `Subtype-SharedLoan-Right` once the *target*-side loan lifetime has moved
    from `σ(ℓ)` to `σ'(ℓ)`: the induction hypothesis sits at the old lifetime,
    the rebuilt rule needs the new one, and the header's own `LftComp` premise
    relates the two. -/
theorem Subtype.relax_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁)
    (hΑ : ∀ β ∈ Α, ∃ β' ∈ Α', LftLe Γ β β') :
    Subtype D Δ Γ Α' v₀ v₁ :=
  subtypeBlock_change_alpha.1 h Α' (fun β hβ => Or.inr (hΑ β hβ))

/-- Moving the innermost element of the index up the lifetime order: exactly
    what `Subtype-SharedLoan` and `Subtype-SharedLoan-Right` need once the
    target-side loan lifetime has been transported. -/
theorem Subtype.relax_insert {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β β' : Option Lifetime} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ (insert β Α) v₀ v₁) (hle : LftLe Γ β β') :
    Subtype D Δ Γ (insert β' Α) v₀ v₁ :=
  h.relax_alpha (fun γ hγ => by
    rcases Finset.mem_insert.mp hγ with rfl | hγ
    · exact ⟨β', Finset.mem_insert_self _ _, hle⟩
    · exact ⟨γ, Finset.mem_insert_of_mem hγ, LftLe.refl⟩)

/-- **Retargeting the enclosing shared-loan set of a BC subtyping derivation.**
    The union of `BC.Subtype.change_alpha` and `Subtype.relax_alpha`, in the
    shape of `BC.AlphaRetarget`: a lifetime of `Α` that some lifetime of `Α'`
    subsumes is first kept, then relaxed upwards, while a dead one is dropped
    outright. The split is the filter of `Α` on subsumption by `Α'`.

    This is the `Subtype` counterpart of `AlphaRetarget` in
    `BC/Proofs/TransFree.lean`, which is defined downstream of this module. -/
theorem Subtype.retarget_alpha {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : LftSet} {τ₀ τ₁ : Ty}
    (h : Subtype D Δ Γ Α τ₀ τ₁)
    (hΑ : ∀ β ∈ Α, LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) :
    Subtype D Δ Γ Α' τ₀ τ₁ :=
  subtypeBlock_change_alpha.1 h Α' hΑ

private theorem Forgettable.killSet_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {v : Ty}
    (Alpha : Finset Lifetime)
    (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (Γ.kill Alpha) Α inside v :=
  h.mono (Ctx.Le.killSet_self Γ Alpha)

/-- A value forgettable outside a mutable borrow or box remains forgettable
    inside one, where live loans are permitted.

    The recursion is on the *derivation* rather than on `sizeOf v`, because
    `Forgettable-Struct`'s premise is about `field_types`, which a recursive
    declaration can make strictly larger than the value it came from. -/
theorem Forgettable.inside_true {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {v : Ty}
    (h : Forgettable D Δ Γ Α false v) :
    Forgettable D Δ Γ Α true v := by
  refine Forgettable.recSub (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun Γ Α inside v _ =>
      inside = false → Forgettable D Δ Γ Α true v)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants rfl
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fSymbolic => intros; exact .symbolic (by assumption)
  case fIfThenElse =>
      intros; rename_i hv h₀ h₁ ih₀ ih₁ hins
      exact .ifThenElse hv (ih₀ hins) (ih₁ hins)
  case refl | transRule | mutBorrow | shrBorrow | mutLoan | shrLoan
    | resLoan | resBorrow | resLoanActivate | resBorrowActivate
    | resLoanDeadRight | resBorrowRight
    | shrLoanSubsumed | box
    | tuple | bot
    | mutLoanDeadLeft
    | shrLoanDeadLeft | mutLoanRightForget | mutLoanRight | shrLoanRight
    | mutBorrowDeadRight | shrBorrowDeadRight | adt | cons
    | consAdt | adtStruct | covariant | contravariant | invariant =>
      intros; trivial
  case fSubtype =>
      intros; rename_i hsub _ _ ih hins
      exact .subtype hsub (ih hins)
  case fResLoan =>
      intros; rename_i hv _ _ ihf ihc hins
      exact .resLoan hv (ihf hins) (ihc hins)
  case fResBorrow =>
      intros; rename_i hv _ ih hins
      exact .resBorrow hv (ih hins)
  case fVar =>
      intros; rename_i hv hconstraint _
      exact .var hv hconstraint
  case fBox =>
      intros; rename_i hv hinner _ _
      exact .box hv hinner
  case fTuple =>
      intros; rename_i hv _ ih hins
      exact .tuple hv (fun i hi => ih i hi hins)
  case fLit => intros; rename_i hv _; exact .lit hv
  case fMutBorrow =>
      -- the premises are already at `inside = true`, so they are reused as they
      -- stand: `Forgettable-MutableBorrow` concludes at any level
      intros; rename_i hv hsub hinner _ _ _
      exact .mutBorrow hv hsub hinner
  case fShrBorrow => intros; rename_i hv _; exact .shrBorrow hv
  case fMutLoan =>
      intros; rename_i hv _ _ ih hins
      exact .mutLoan hv (ih hins) (Or.inl rfl)
  case fShrLoan =>
      intros; rename_i hv _ _ ih hins
      exact .shrLoanOld hv (ih hins) (Or.inl rfl)
  case fAdt =>
      -- The selected parameter premises are outside-only and reused unchanged.
      intros; rename_i hv hd hlenα hlenτ hlft hfields _ _
      exact .adt hv hd hlenα hlenτ hlft hfields
  case fCons =>
      intros; rename_i hv hd hlenτ hn hlenυ _ ih hins
      exact .cons hv hd hlenτ hn hlenυ (fun k hk => ih k hk hins)
  case fStruct =>
      intros; rename_i hv hd hlenα hlenτ hone hτf _ ih hex hins
      exact .structOld hv hd hlenα hlenτ hone hτf (fun k hk => ih k hk hins) hex
  case fBot => intros; rename_i hv _; exact .bot hv
  case fFnPtr => intros; rename_i hv _; exact .fnPtr hv
  case fnPtr => intros; trivial
  case variants | consVariants | variantsCons | variantsAdt => intros; trivial
  case fVariants =>
      intro _ _ _ _ _ _ _ _ he hd hτ hV hlen _ ih hins
      exact .variants he hd hτ hV hlen fun n υs h k hk => ih n υs h k hk hins

theorem Forgettable.change_indices {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ Γ Α false v) :
    Forgettable D Δ Γ Α inside v := by
  cases inside with
  | false => exact h
  | true => exact h.inside_true

/-- Forgettability at a *smaller* ambient `inside` flag implies forgettability
at a larger one. Selected ADT argument constraints remain outside-only. -/
theorem Forgettable.mono_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside inside' : Bool} {v : Ty}
    (h : Forgettable D Δ Γ Α inside v)
    (hle : inside = true → inside' = true) :
    Forgettable D Δ Γ Α inside' v := by
  cases inside with
  | false => exact h.change_indices
  | true => rw [hle rfl]; exact h

theorem loanAllowed_of_dead {Γ : LftCtx}
    {β : Option Lifetime} (inside : Bool)
    (hdead : LftDead Γ β) :
    inside = true ∨ LftDead Γ β := by
  cases inside with
  | false => exact Or.inr hdead
  | true => exact Or.inl rfl

/-- Killing an already-dead lifetime is a weakening in the reverse direction: the killed
context is below the original (they have the same dead lifetimes). -/
theorem Ctx.Le.kill_dead {Γ : LftCtx} {β : Option Lifetime}
    (h : LftDead Γ β) :
    Ctx.Le (Γ.killOpt β) Γ := by
  rw [LftCtx.kill_eq_of_dead h]
  exact Ctx.Le.refl Γ

/-- Killing a longer optional lifetime is a weakening of killing a shorter one
    that outlives it. -/
theorem Ctx.Le.kill_le {Γ : LftCtx}
    {α β : Option Lifetime} (h : LftLe Γ β α) :
    Ctx.Le (Γ.killOpt β) (Γ.killOpt α) := by
  rcases β with _ | β
  · exact Ctx.Le.kill_self Γ α
  · rcases α with _ | α
    · exact Ctx.Le.kill_dead
        (LftDead.leDead (LftDead.emptyDead rfl) h)
    · refine ⟨fun c hc => (LftLe.assum (α := c.shorter)
          (Finset.mem_filter.mp hc).1).kill_mono (some α),
        fun x hlive => ?_⟩
      by_cases hx : LftLe Γ (some x) (some β)
      · exact LftDead.leDead (LftDead.killed Γ (some α))
          ((LftLe.trans hx h).kill_mono (some α))
      · have hdead : ¬ LftLive Γ x :=
          fun hlv => hlive (LftLive.kill_some_iff.mpr ⟨hlv, hx⟩)
        exact (LftDead.dead rfl hdead).kill_mono (some α)

/-- Retarget the ghost type of a bottom on the right of shared subtyping. -/
private theorem SharedSubtype.retarget {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a c : Ty}
    (hcompat : Compat D a c) :
    SharedSubtype D Δ Γ a (.bot c) :=
  SubtypeM.sharedBotOld rfl rfl rfl hcompat

/-
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {a b c : Value},
      SharedSubtype D Δ Γ a (.bot b) → Compat D a c → sizeOf a < n →
      SharedSubtype D Δ Γ a (.bot c) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ a b c h hcompat hlt
      cases h with
      | refl heq =>
          subst heq
          exact SharedSubtype.botBot rfl rfl (Compat.bot_left hcompat)
      | litBot he0 _ _ => exact SharedSubtype.litBot he0 rfl hcompat
      | mutBorrowBot he0 _ _ => exact SharedSubtype.mutBorrowBot he0 rfl hcompat
      | shrBorrowBot he0 _ _ => exact SharedSubtype.shrBorrowBot he0 rfl hcompat
      | boxBot he0 _ _ hdrop => exact SharedSubtype.boxBot he0 rfl hcompat hdrop
      | pairBot he0 _ _ hdrop1 hdrop2 =>
          exact SharedSubtype.pairBot he0 rfl hcompat hdrop1 hdrop2
      | botBot he0 _ _ =>
          subst he0
          exact SharedSubtype.botBot rfl rfl (Compat.bot_left hcompat)
      | mutLoanDeadLeft he0 he1 hdead hs =>
          subst he0; subst he1
          have hinner : Compat D _ c := Compat_iff_shape.mpr (by
            have hshape := Compat_iff_shape.mp hcompat
            simp only [Ty.shape] at hshape
            exact hshape)
          exact SubtypeM.mutLoanDeadLeftOld rfl rfl hdead
            (ih hs hinner (by simp only [Ty.mutLoan.sizeOf_spec] at hlt; omega))
      | shrLoanLeft he0 he1 hs =>
          subst he0; subst he1
          have hinner : Compat D _ c := Compat_iff_shape.mpr (by
            have hshape := Compat_iff_shape.mp hcompat
            simp only [Ty.shape] at hshape
            exact hshape)
          exact SubtypeM.sharedShrLoanLeftOld rfl rfl rfl
            (ih hs hinner (by simp only [Ty.shrLoan.sizeOf_spec] at hlt; omega))
      | mutBorrow _ he1 => exact absurd he1 (by simp)
      | shrBorrow _ he1 => exact absurd he1 (by simp)
      | mutLoan _ he1 => exact absurd he1 (by simp)
      | shrLoan _ he1 => exact absurd he1 (by simp)
      | box _ he1 => exact absurd he1 (by simp)
      | pair _ he1 => exact absurd he1 (by simp)
      | mutLoanRightForget _ he1 => exact absurd he1 (by simp)
      | shrLoanRight _ he1 => exact absurd he1 (by simp)
  exact key (sizeOf a + 1) h hcompat (Nat.lt_succ_self _)

-/

/-- Shared subtyping preserves structural droppability. -/
private theorem SharedSubtype.forget_mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a : Ty} :
    SharedSubtype D Δ Γ a (.bot a) :=
  SubtypeM.sharedBotOld rfl rfl rfl (Compat.reflOld rfl)

/-
  induction h with
  | refl heq => subst heq; exact hb
  | mutBorrow he0 he1 _ _ _ =>
      subst he0; subst he1
      cases hb with
      | mutBorrowBot _ _ _ => exact SharedSubtype.mutBorrowBot rfl rfl Compat.reflOld
      | refl he => exact absurd he (by simp)
      | mutBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | shrBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRightForget _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrBorrow he0 he1 _ _ =>
      subst he0; subst he1
      cases hb with
      | shrBorrowBot _ _ _ => exact SharedSubtype.shrBorrowBot rfl rfl Compat.reflOld
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow _ he1' _ _ => exact absurd he1' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRightForget _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | @mutLoan Γ0 v0 v1 α β τ τ' he0 he1 hle hs0 ih =>
      subst he0; subst he1
      cases hb with
      | @mutLoanDeadLeft _ _ _ δ σ _ he0' he1' hdead hs =>
          injection he0' with hδ hσ
          subst δ; subst σ
          subst he1'
          have hself : SharedSubtype D Δ Γ0 τ' (.bot τ') :=
            SharedSubtype.retarget (a := τ') (c := τ') Compat.reflOld
          have htarget : SharedSubtype D Δ (Γ0.kill β) τ' (.bot τ') :=
            hself.mono (Ctx.Le.kill_self Γ0 β)
          have hinnerKill := ih htarget
          have hinner : SharedSubtype D Δ Γ0 τ (.bot τ) :=
            hinnerKill.mono (Ctx.Le.kill_dead hdead)
          exact SubtypeM.mutLoanDeadLeftOld rfl rfl (LftDead.leDead hdead hle)
            (SharedSubtype.retarget
              (Compat.symm (Compat.mutLoan rfl Compat.reflOld)))
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRightForget _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrLoan he0 he1 _ _ ih =>
      subst he0; subst he1
      cases hb with
      | shrLoanLeft he0' _ hs =>
          injection he0' with eα eτ; subst_vars
          have hinner := ih (SharedSubtype.retarget Compat.reflOld)
          exact SubtypeM.sharedShrLoanLeftOld rfl rfl rfl
            (SharedSubtype.retarget
              (Compat.symm (Compat.shrLoan rfl Compat.reflOld)))
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoanRightForget _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | box he0 he1 _ ih =>
      subst he0; subst he1
      cases hb with
      | boxBot he0' _ _ hdrop =>
          injection he0' with eτ; subst_vars
          exact SharedSubtype.boxBot rfl rfl Compat.reflOld (ih hdrop)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box _ he1' _ => exact absurd he1' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRightForget _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | pair he0 he1 _ _ ih1 ih2 =>
      subst he0; subst he1
      cases hb with
      | pairBot he0' _ _ hdrop1 hdrop2 =>
          injection he0' with e₁ e₂; subst_vars
          exact SharedSubtype.pairBot rfl rfl Compat.reflOld (ih1 hdrop1) (ih2 hdrop2)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair _ he1' _ _ => exact absurd he1' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRightForget _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | boxBot he0 he1 _ hdrop =>
      subst he0; subst he1
      exact SharedSubtype.boxBot rfl rfl Compat.reflOld hdrop
  | pairBot he0 he1 _ hdrop1 hdrop2 =>
      subst he0; subst he1
      exact SharedSubtype.pairBot rfl rfl Compat.reflOld hdrop1 hdrop2
  | litBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.litBot rfl rfl Compat.reflOld
  | mutBorrowBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.mutBorrowBot rfl rfl Compat.reflOld
  | shrBorrowBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.shrBorrowBot rfl rfl Compat.reflOld
  | botBot he0 he1 _ =>
      subst he0; subst he1
      exact SharedSubtype.botBot rfl rfl (Compat.symm (Compat.bot rfl Compat.reflOld))
  | mutLoanDeadLeft he0 he1 hdead _ ih =>
      subst he0; subst he1
      have hinner := ih hb
      exact SubtypeM.mutLoanDeadLeftOld rfl rfl hdead
        (SharedSubtype.retarget
          (Compat.symm (Compat.mutLoan rfl Compat.reflOld)))
  | shrLoanLeft he0 he1 _ ih =>
      subst he0; subst he1
      have hinner := ih hb
      exact SubtypeM.sharedShrLoanLeftOld rfl rfl rfl
        (SharedSubtype.retarget
          (Compat.symm (Compat.shrLoan rfl Compat.reflOld)))
  | @mutLoanRightForget Γ0 v0 v1 α τ τ' he0 he1 hs0 ih =>
      subst he0; subst he1
      cases hb with
      | @mutLoanDeadLeft _ _ _ δ σ _ he0' he1' hdead hs =>
          injection he0' with hδ hσ
          subst δ; subst σ
          subst he1'
          have hself : SharedSubtype D Δ Γ0 τ' (.bot τ') :=
            SharedSubtype.retarget (a := τ') (c := τ') Compat.reflOld
          have htarget : SharedSubtype D Δ (Γ0.kill α) τ' (.bot τ') :=
            hself.mono (Ctx.Le.kill_self Γ0 α)
          exact (ih htarget).mono (Ctx.Le.kill_dead hdead)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan _ he1' _ _ => exact absurd he1' (by simp)
      | shrLoan he0' _ _ _ => exact absurd he0' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | shrLoanLeft he0' _ _ => exact absurd he0' (by simp)
      | mutLoanRightForget _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)
  | shrLoanRight he0 he1 _ _ ih =>
      subst he0; subst he1
      cases hb with
      | shrLoanLeft he0' _ hs =>
          injection he0' with eα eτ; subst_vars
          exact ih (SharedSubtype.retarget Compat.reflOld)
      | refl he => exact absurd he (by simp)
      | mutBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | shrBorrow he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoan he0' _ _ _ => exact absurd he0' (by simp)
      | shrLoan _ he1' _ _ => exact absurd he1' (by simp)
      | box he0' _ _ => exact absurd he0' (by simp)
      | pair he0' _ _ _ => exact absurd he0' (by simp)
      | boxBot he0' _ _ _ => exact absurd he0' (by simp)
      | pairBot he0' _ _ _ _ => exact absurd he0' (by simp)
      | litBot he0' _ _ => exact absurd he0' (by simp)
      | mutBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | shrBorrowBot he0' _ _ => exact absurd he0' (by simp)
      | botBot he0' _ _ => exact absurd he0' (by simp)
      | mutLoanDeadLeft he0' _ _ _ => exact absurd he0' (by simp)
      | mutLoanRightForget _ he1' _ => exact absurd he1' (by simp)
      | shrLoanRight _ he1' _ _ => exact absurd he1' (by simp)

-/

/-
  have key : ∀ n : Nat, ∀ {Γ : LftCtx} {a b c : Value},
      Subtype D Δ Γ a (.bot b) → Compat D a c → sizeOf a ≤ sizeOf b → sizeOf a < n →
      Subtype D Δ Γ a (.bot c) := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
      intro Γ a b c h hcompat hsz hlt
      cases h with
      | refl heq => rw [heq] at hsz; simp only [Ty.bot.sizeOf_spec] at hsz; omega
      | litBot he0 _ _ => subst he0; exact Subtype.litBot rfl rfl hcompat
      | mutBorrowBot he0 _ _ hs1 hs2 =>
          subst he0; exact Subtype.mutBorrowBot rfl rfl hcompat hs1 hs2
      | shrBorrowBot he0 _ _ => subst he0; exact Subtype.shrBorrowBot rfl rfl hcompat
      | boxBot he0 he1 _ hdrop =>
          subst he0
          injection he1 with e; subst e
          exact Subtype.boxBot rfl rfl hcompat hdrop
      | pairBot he0 he1 _ hdrop1 hdrop2 =>
          subst he0
          injection he1 with e; subst e
          exact Subtype.pairBot rfl rfl hcompat hdrop1 hdrop2
      | botBot he0 _ _ => subst he0; exact Subtype.botBot rfl rfl (Compat.bot_left hcompat)
      | @mutLoanDeadLeft _ _ _ α τ _ he0 he1 hd hs =>
          subst he0; subst he1
          have hσc : Compat D τ c := Compat_iff_shape.mpr (by
            have hh := Compat_iff_shape.mp hcompat; simp only [Ty.shape] at hh; exact hh)
          exact SubtypeM.mutLoanDeadLeftOld rfl rfl hd
            (ih hs hσc (by simp only [Ty.mutLoan.sizeOf_spec] at hsz; omega)
              (by simp only [Ty.mutLoan.sizeOf_spec] at hlt; omega))
      | @shrLoanDeadLeft _ _ _ α τ _ he0 he1 hd hs =>
          subst he0; subst he1
          have hσc : Compat D τ c := Compat_iff_shape.mpr (by
            have hh := Compat_iff_shape.mp hcompat; simp only [Ty.shape] at hh; exact hh)
          exact SubtypeM.shrLoanDeadLeftOld rfl rfl hd
            (ih hs hσc (by simp only [Ty.shrLoan.sizeOf_spec] at hsz; omega)
              (by simp only [Ty.shrLoan.sizeOf_spec] at hlt; omega))
      | mutBorrow _ he1 => exact absurd he1 (by simp)
      | shrBorrow _ he1 => exact absurd he1 (by simp)
      | mutLoan _ he1 => exact absurd he1 (by simp)
      | shrLoan _ he1 => exact absurd he1 (by simp)
      | box _ he1 => exact absurd he1 (by simp)
      | pair _ he1 => exact absurd he1 (by simp)
      | mutLoanRightForget _ he1 => exact absurd he1 (by simp)
      | shrLoanRight _ he1 => exact absurd he1 (by simp)
  exact key (sizeOf a + 1) h hcompat hsz (Nat.lt_succ_self _)

-/

/-! ### Observing boxed shapes through dead loans and conditionals

`Subtype-Trans` lets a derivation run through arbitrary intermediate values, so a
target of a given shape does not pin down the shape of the source by a single
rule. What survives is: the source admits that shape under the proof-only
logical observer `DeadLoanPeel`. `Subtype.box_right_peel` is the
resulting inversion principle for a boxed target — the transitivity-stable
alternative to a bare `cases` on the derivation. It currently has no callers
outside this module. -/

/-- A proof-only logical shape observer that peels dead mutable/shared loans,
    follows a reserved loan's future when its future-loan lifetime is dead, and
    observes either conditional alternative. Reservation lifetimes are not
    constrained: subtyping may shorten them before activation.

    Conditional observation is not operational branch selection or, by itself,
    a subtyping derivation. It records a possible shape in either alternative,
    without asserting that execution takes that branch. -/
inductive DeadLoanPeel (Γ : LftCtx) : Ty → Ty → Prop where
  | refl : ∀ {v w : Ty}, v = w → DeadLoanPeel Γ v w
  | mutLoan : ∀ {v u w : Ty} {α : Option Lifetime},
      v = .mutLoan α u → LftDead Γ α → DeadLoanPeel Γ u w → DeadLoanPeel Γ v w
  | shrLoan : ∀ {v u w : Ty} {α : Option Lifetime},
      v = .shrLoan α u → LftDead Γ α → DeadLoanPeel Γ u w → DeadLoanPeel Γ v w
  | resLoan : ∀ {v w τ_p τ_c τ_f : Ty} {α β : Option Lifetime},
      v = .resLoan α τ_p τ_c β τ_f →
      LftDead Γ β → DeadLoanPeel Γ τ_f w → DeadLoanPeel Γ v w
  | ifThenElseLeft : ∀ {v w τ₀ τ₁ : Ty} {s : SymbolicId},
      v = .ifThenElse s τ₀ τ₁ → DeadLoanPeel Γ τ₀ w → DeadLoanPeel Γ v w
  | ifThenElseRight : ∀ {v w τ₀ τ₁ : Ty} {s : SymbolicId},
      v = .ifThenElse s τ₀ τ₁ → DeadLoanPeel Γ τ₁ w → DeadLoanPeel Γ v w

/-- A value that is neither a loan nor a conditional is observed only as itself. -/
private theorem DeadLoanPeel.eq_of_not_loan {Γ : LftCtx} {v w : Ty}
    (h : DeadLoanPeel Γ v w)
    (hm : ∀ α u, v ≠ .mutLoan α u) (hs : ∀ α u, v ≠ .shrLoan α u)
    (hr : ∀ α τ_p τ_c β τ_f, v ≠ .resLoan α τ_p τ_c β τ_f)
    (hc : ∀ s τ₀ τ₁, v ≠ .ifThenElse s τ₀ τ₁) : v = w := by
  cases h with
  | refl he => exact he
  | mutLoan he _ _ => exact absurd he (hm _ _)
  | shrLoan he _ _ => exact absurd he (hs _ _)
  | resLoan he _ _ => exact absurd he (hr _ _ _ _ _)
  | ifThenElseLeft he _ => exact absurd he (hc _ _ _)
  | ifThenElseRight he _ => exact absurd he (hc _ _ _)

/-- **Inverting a subtyping step whose target peels to a box.**

The source admits a boxed observation too, and the two contents are related.
Conditional congruence follows the target observation's matching alternative. The statement
is generalized over a weakening `Ctx.Le Γ Γ'` so that `Subtype-MutableLoan-RightForget`,
whose premise lives at `Γ.kill α`, can re-enter at the ambient context.

The induction additionally carries the hypothesis that every lifetime of the
enclosing shared-loan set `Α` is dead: `Subtype-SharedLoan` and
`Subtype-SharedLoan-Right` only ever extend `Α` with the lifetime of a *target*
shared loan the peel has just stripped, and stripping it required it to be dead.
The hypothesis is what makes the `Subtype-SharedLoan-Subsumed` case go through,
and it is vacuous at the `Α = ∅` of the statement. -/
private theorem Subtype.box_right_peel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v₀ v₁ : Ty} (h : Subtype D Δ Γ ∅ v₀ v₁) :
    ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' → ∀ {τ : Ty}, DeadLoanPeel Γ' v₁ (.box τ) →
      ∃ σ, DeadLoanPeel Γ' v₀ (.box σ) ∧ Subtype D Δ Γ' ∅ σ τ := by
  intro Γ' hΓΓ' τ hpeel₀
  have hempty : ∀ β ∈ (∅ : LftSet), LftDead Γ' β := by simp
  refine Subtype.recSub
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ {Γ' : LftCtx}, Ctx.Le Γ Γ' → (∀ β ∈ Α, LftDead Γ' β) →
        ∀ {τ : Ty}, DeadLoanPeel Γ' v₁ (.box τ) →
          ∃ σ, DeadLoanPeel Γ' v₀ (.box σ) ∧ Subtype D Δ Γ' ∅ σ τ)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants h hΓΓ' hempty hpeel₀
  case literalValue =>
      intros
      rename_i he₀ he₁ Γ' hΓ hdeadΑ τ hpeel
      subst he₁
      have he := hpeel.eq_of_not_loan (by simp [Literal.Val.toType])
        (by simp [Literal.Val.toType]) (by simp [Literal.Val.toType])
        (by simp [Literal.Val.toType])
      simp [Literal.Val.toType] at he
  case symbolicElim =>
      intros
      rename_i he₀ he₁ Γ' hΓ hdeadΑ τ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case symbolicSubtype =>
      intros
      rename_i he₀ he₁ h ih Γ' hΓ hdeadΑ τ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case ifThenElse =>
      intros
      rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ Γ' hΓ hdeadΑ τ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | ifThenElseLeft he hrest =>
          injection he
          subst_vars
          obtain ⟨σ, hp, hs⟩ := ih₀ hΓ hdeadΑ hrest
          exact ⟨σ, .ifThenElseLeft rfl hp, hs⟩
      | ifThenElseRight he hrest =>
          injection he
          subst_vars
          obtain ⟨σ, hp, hs⟩ := ih₁ hΓ hdeadΑ hrest
          exact ⟨σ, .ifThenElseRight rfl hp, hs⟩
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case refl =>
      intro _ _ _ _ he₀ _ _ _ _ hpeel
      subst he₀
      exact ⟨_, hpeel, .refl⟩
  case resLoan =>
      intros
      rename_i he₀ he₁ _ hβ _ _ _ _ _ ihf _ hΓ hdeadΑ _ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he hd hrest =>
          injection he with hα hp hc hβ hf
          rw [LftVar.monadLift_inj] at hα hβ
          subst_vars
          obtain ⟨σ, hp, hs⟩ := ihf hΓ hdeadΑ hrest
          exact ⟨σ, .resLoan rfl (LftDead.leDead hd (hΓ.lftLe hβ)) hp, hs⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case resBorrow =>
      intros
      rename_i he₁ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case resLoanActivate =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ _ _ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he hd hrest =>
          injection he with hα hu
          rw [LftVar.monadLift_inj] at hα
          subst_vars
          exact ⟨_, .resLoan rfl hd hrest, .refl⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case resBorrowActivate =>
      intros
      rename_i he₁ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case resLoanDeadRight =>
      intros
      rename_i he₀ he₁ _ _ _ _ _ _ _ hpeel
      subst he₀
      subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he hd hrest =>
          injection he with hα hp hc hβ hf
          rw [LftVar.monadLift_inj] at hα hβ
          subst_vars
          exact ⟨_, .mutLoan rfl hd hrest, .refl⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case resBorrowRight =>
      intros
      rename_i he₁ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁ _ hΓ hdeadΑ _ hpeel
      obtain ⟨σ₁, hpeel₁, hs₁⟩ := ih₁ hΓ hdeadΑ hpeel
      obtain ⟨σ₀, hpeel₀, hs₀⟩ := ih₀ hΓ hdeadΑ hpeel₁
      exact ⟨σ₀, hpeel₀, SubtypeM.trans hs₀ hs₁⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he hdead hrest =>
          injection he with hlft hu
          rw [LftVar.monadLift_inj] at hlft
          subst hlft; subst hu
          obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hrest
          exact ⟨σ, .mutLoan rfl (LftDead.leDead hdead (hΓ.lftLe hle)) hpeel₀, hs⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case shrLoan =>
      intro _ Α _ _ _ β _ _ he₀ he₁ hle _ ih Γ'' hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | shrLoan he hdead hrest =>
          injection he with hlft hu
          rw [LftVar.monadLift_inj] at hlft
          subst hlft; subst hu
          have hdeadβ : ∀ γ ∈ insert β Α, LftDead Γ'' γ := by
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact hdead
            · exact hdeadΑ γ hγ
          obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadβ hrest
          exact ⟨σ, .shrLoan rfl (LftDead.leDead hdead (hΓ.lftLe hle)) hpeel₀, hs⟩
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hle _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hpeel
      refine ⟨σ, .shrLoan rfl ?_ hpeel₀, hs⟩
      exact LftDead.leDead (hdeadΑ _ hmem) (hΓ.lftLe hle)
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ hs _ _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      have he := hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)
      injection he with hτ
      subst hτ
      exact ⟨_, .refl rfl, (hs.mono hΓ).to_empty_alpha hdeadΑ⟩
  case tuple =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case mutBorrowDeadRight | shrBorrowDeadRight =>
      intros
      rename_i hpeel
      subst_vars
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case bot =>
      intro _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hpeel
      exact ⟨σ, .mutLoan rfl (hΓ.lftDead hdead) hpeel₀, hs⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      obtain ⟨σ, hpeel₀, hs⟩ := ih hΓ hdeadΑ hpeel
      exact ⟨σ, .shrLoan rfl (hΓ.lftDead hdead) hpeel₀, hs⟩
  case mutLoanRightForget =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ _ ih _ _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he hdead hrest =>
          injection he with hlft hu
          rw [LftVar.monadLift_inj] at hlft
          subst hlft; subst hu
          exact ih ((hΓ.kill _).trans (Ctx.Le.kill_dead hdead)) hdeadΑ hrest
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih _ hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | shrLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | mutLoan he _ hrest =>
          injection he with hlft hu
          rw [LftVar.monadLift_inj] at hlft
          subst hlft; subst hu
          exact ih hΓ hdeadΑ hrest
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case shrLoanRight =>
      intro _ Α _ _ α _ _ he₀ he₁ _ ih Γ'' hΓ hdeadΑ _ hpeel
      subst he₀; subst he₁
      cases hpeel with
      | refl he => simp at he
      | mutLoan he _ _ => simp at he
      | resLoan he _ _ => simp at he
      | shrLoan he hdead hrest =>
          injection he with hlft hu
          rw [LftVar.monadLift_inj] at hlft
          subst hlft; subst hu
          have hdeadα : ∀ γ ∈ insert α Α, LftDead Γ'' γ := by
            intro γ hγ
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact hdead
            · exact hdeadΑ γ hγ
          exact ih hΓ hdeadα hrest
      | ifThenElseLeft he _ => simp at he
      | ifThenElseRight he _ => simp at he
  case adt =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case cons =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case consAdt =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case adtStruct =>
      intros
      rename_i _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case fnPtr =>
      intros
      rename_i he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case covariant | contravariant | invariant => intros; trivial
  case fSubtype | fVar | fBox | fTuple | fLit | fMutBorrow
    | fShrBorrow | fMutLoan | fShrLoan | fResLoan | fResBorrow
    | fAdt | fCons | fStruct | fBot | fFnPtr =>
      intros; trivial
  case variants =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case consVariants =>
      intro _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case variantsAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpeel
      subst he₁
      exact absurd (hpeel.eq_of_not_loan (by simp) (by simp) (by simp) (by simp)) (by simp)
  case fVariants => intros; trivial

end BorrowCheck.BC

end
