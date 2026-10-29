/-
  BorrowCheck.BC.Proofs.ExtSubstDecl — instantiating a declaration's binders in a plain
  forgettability (or regular subtyping) derivation at type arguments which are only
  *extended* forgettable yields an extended derivation in `ext(Γ)`.

  `Forgettable.extSubstDecl` is the extended counterpart of `Forgettable.substDeclCS`: the
  same induction on the declared derivation (`Forgettable.recSub`), whose conclusions are
  read in `ext(Γ)` as in `subtypeBlock_toExt`. The simulation `ExtSubstOk` differs from
  `SubstOk` only in its `var` field, which asks for extended forgettability of the selected
  type arguments. The shared-subtyping premises, the `Callable` arguments of nested ADTs and
  the function-pointer nodes are instantiated by the plain lemmas (`SharedSubtype.substDeclS`,
  `SubtypeMV.substDeclFn`, `SubtypeM.substDeclFn`), which do not read forgettability, and
  then embedded. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtFieldTypes
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.BC

/-- The simulation along which a plain derivation is instantiated into an extended one in
    `ext(Γ)`: as `SubstOk`, with the selected type arguments *extended* forgettable in every
    weakening of `ext(Γ)`. Proof-only. -/
structure ExtSubstOk (D : DeclCtx) (Δ Δ_d : TyVarCtx) (T_d : TypeDecl)
    (αs : List (Option Lifetime)) (ρs : List Value) (Γ_d Γ : LftCtx) : Prop where
  lft : LftSubstOk T_d αs Γ_d Γ
  var : ∀ (a : String), TyVarForget Δ_d a → ∀ Γ' : LftCtx, Ctx.Le Γ Γ' →
    ExtForgettable D Δ (.ext Γ') none ∅ false ((T_d.tyArg ρs a).getD (.var a))
  len : T_d.typeVars.length ≤ ρs.length
  args : ∀ v ∈ ρs, v.WellFormed D Δ
  names : ∀ a ∈ Δ_d.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names

namespace ExtSubstOk

variable {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl} {αs : List (Option Lifetime)}
  {ρs : List Value} {Γ_d Γ : LftCtx}

theorem toS (h : ExtSubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) : SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ :=
  ⟨h.lft, h.len, h.args, h.names⟩

theorem argsL (h : ExtSubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) : ∀ v ∈ ρs, v.WellFormedLayout D Δ :=
  fun v hv => (h.args v hv).toLayout

/-- Killing a lifetime on both sides preserves the simulation. -/
theorem kill (h : ExtSubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (β : Option Lifetime) :
    ExtSubstOk D Δ Δ_d T_d αs ρs (Γ_d.kill β) (Γ.kill (β.bind (T_d.lftArg αs))) :=
  ⟨h.lft.kill β, fun a hb Γ' hle => h.var a hb Γ' ((Ctx.Le.kill_self _ _).trans hle), h.len,
    h.args, h.names⟩

end ExtSubstOk

private theorem LftComp.extSubstDecl {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) {var : Variance}
    {α β : Option Lifetime} (hc : LftComp Γ_d var α β) :
    LftComp Γ var (α.bind (T_d.lftArg αs)) (β.bind (T_d.lftArg αs)) := by
  cases var with
  | covariant => exact h.1 hc
  | contravariant => exact h.1 hc
  | invariant => exact ⟨h.1 hc.1, h.1 hc.2⟩

/-- Changing the index of a derivation in `ext(Γ)` whose lifetimes are kept or dead. -/
theorem ExtSubtype.change_alpha_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Α Α' : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ (.ext Γ₀) Α m τ τ') (hΑ : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ₀ β) :
    ExtSubtype D Δ (.ext Γ₀) Α' m τ τ' :=
  h.retarget_alpha_ext (fun β hβ => (hΑ β hβ).elim (fun h => Or.inr ⟨β, h, LftLe.refl rfl⟩)
    Or.inl)

/-- A derivation in `ext(Γ)` at `Α = ∅` holds at every index. -/
theorem ExtSubtype.of_empty_alpha_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ (.ext Γ₀) ∅ m τ τ') : ExtSubtype D Δ (.ext Γ₀) Α m τ τ' :=
  h.retarget_alpha_ext (fun _ hβ => absurd hβ (Finset.notMem_empty _))

/-- Extended forgettability outside an indirection, at `μ^? = ∅` and the empty index, in
    `ext(Γ)`, holds at every `μ^?`, index and `inside` flag. -/
theorem ExtForgettable.of_empty_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {μ : Option Lifetime} {Α : LftSet} {ins : Bool} {τ : Value}
    (h : ExtForgettable D Δ (.ext Γ₀) none ∅ false τ) :
    ExtForgettable D Δ (.ext Γ₀) μ Α ins τ := by
  have h₁ : ExtForgettable D Δ (.ext Γ₀) μ Α false τ :=
    (h.mu_plain ⟨rfl, rfl⟩ μ).change_alpha (fun _ hβ => absurd hβ (Finset.notMem_empty _))
  cases ins
  case false => exact h₁
  case true => exact h₁.inside_true

/-- Well-formedness of a component of the endpoints `hw₀`/`hw₁` of the current case. -/
local syntax "wf_sub" : tactic

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| wf_sub) => `(tactic| (
      try simp only [Value.WellFormedLayout.tuple_iff, Value.WellFormedLayout.mutBorrow_iff,
        Value.WellFormedLayout.shrBorrow_iff, Value.WellFormedLayout.mutLoan_iff,
        Value.WellFormedLayout.shrLoan_iff, Value.WellFormedLayout.resLoan_iff,
        Value.WellFormedLayout.resBorrow_iff, Value.WellFormedLayout.box_iff,
        Value.WellFormedLayout.bot_iff, Value.WellFormedLayout.ifThenElse_iff,
        Value.WellFormedLayout.adt_iff, Value.WellFormedLayout.cons_iff] at *
      try casesm* _ ∧ _
      try and_intros
      all_goals (first
        | solve_by_elim [List.getElem_mem, Compat.symm]
        | fail "wf_sub: could not prove the well-formedness of a component")))
end

/-- **Instantiating a plain forgettability derivation at extended-forgettable type
    arguments**: the extended counterpart of `Forgettable.substDeclCS`, read in `ext(Γ)`
    (for any innermost forgotten borrow `μ^?`, which `ext(Γ)` never reads). -/
theorem Forgettable.extSubstDecl {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ_d Γ_d Α_d inside v) :
    ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
      ExtSubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.WellFormedLayout D Δ_d →
      ∀ μ : Option Lifetime,
      ExtForgettable D Δ (.ext Γ) μ (Α_d.image (·.bind (T_d.lftArg αs))) inside
        (v.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  have nf := ExtLftCtx.notForbidden_ext
  have nF := ExtLftCtx.noForbidden_ext
  refine @Forgettable.recSub D Δ_d
    (fun Γ_d Α_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        ExtSubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
        ExtSubtype D Δ (.ext Γ) (Α_d.image (·.bind (T_d.lftArg αs))) .regular
          (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d p w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        ExtSubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
        ExtSubtypeV D Δ (.ext Γ) .regular p (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs)
          (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d ins w _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        ExtSubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.WellFormedLayout D Δ_d →
        ∀ μ : Option Lifetime,
        ExtForgettable D Δ (.ext Γ) μ (Α_d.image (·.bind (T_d.lftArg αs))) ins
          (w.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse (t := h)
  case refl =>
    intros; rename_i he₀ _ _ _ _ _ _ _
    subst he₀
    exact ExtSubtype.refl_ext _
  case transRule =>
    intros; rename_i hs₀ _ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₂
    have hwm := (hs₀.wellFormedLayout_iff hD).mp h₀
    exact ExtSubtype.trans_ext (ih₀ T_d αs ρs Γ hΓ h₀ hwm) (ih₁ T_d αs ρs Γ hΓ hwm h₂)
  case literalValue =>
    intros; rename_i he₀ he₁ T_d αs ρs Γ hΓ h₀ h₁
    subst he₀; subst he₁
    simp only [Value.substDecl, Literal.Val.toType]
    exact .literalValue rfl rfl
  case mutBorrow =>
    intros; rename_i hv₀ hv₁ hge _ _ ihp ihc T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    have hsp := ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
    have hsc := ihc T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
    rw [Finset.image_empty] at hsp
    refine .mutBorrow rfl rfl (hΓ.lft.1 hge) ⟨nf _ _, nf _ _⟩ ?_ ?_
    · rw [ExtLftCtx.seal_ext]
      exact hsp
    · exact hsc.change_alpha_ext (LftSet.filterLe_image hΓ.lft.1)
  case shrBorrow =>
    intros; rename_i hv₀ hv₁ hge hs T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    refine .shrBorrow rfl rfl (hΓ.lft.1 hge) ⟨nf _ _, nf _ _⟩ ?_
    rw [ExtLftCtx.seal_ext]
    exact SharedSubtype.toExt (ExtSubtypeMode.isShared_sharedExists _)
      (SharedSubtype.substDeclS hD hs Γ hΓ.toS (by wf_sub) (by wf_sub))
  case mutLoan =>
    intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    refine .mutLoan rfl rfl (hΓ.lft.1 hle) ⟨nf _ _, nf _ _⟩ ?_
    rw [ExtLftCtx.seal_ext]
    exact ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case shrLoan =>
    intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    have hin := ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
    rw [Finset.image_insert] at hin
    refine .shrLoan rfl rfl (hΓ.lft.1 hle) ⟨nf _ _, nf _ _⟩ ?_
    rw [ExtLftCtx.restrict_ext]
    exact hin
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst he₀; subst he₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    have hp := ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
    have hf := ihf T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
    rw [Finset.image_empty] at hf
    refine .resBorrow rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) ⟨nf _ _, nf _ _, nf _ _, nf _ _⟩ ?_ ?_
    · rw [ExtLftCtx.seal_ext]
      exact hp.change_alpha_ext (LftSet.filterLe_image hΓ.lft.1)
    · rw [ExtLftCtx.seal_ext]
      exact hf
  case resBorrowActivate =>
    intros; rename_i he₀ he₁ hd T_d αs ρs Γ hΓ h₀ h₁
    subst he₀; subst he₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact .resBorrowActivate rfl rfl nofun (hΓ.lft.2 hd) (nf _ _)
  case resBorrowRight =>
    intros; rename_i he₀ he₁ _ _ _ _ _ _ _
    subst he₀; subst he₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact .resBorrowRight rfl rfl ⟨nf _ _, nf _ _⟩
  case resLoan =>
    intros; rename_i hv₀ hv₁ hα hβ _ _ _ ihp ihc ihf T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    have hp := ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
    have hc := ihc T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
    have hf := ihf T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
    rw [Finset.image_empty] at hp
    refine .resLoan rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) ⟨nf _ _, nf _ _, nf _ _, nf _ _⟩ ?_
      (hc.change_alpha_ext (LftSet.filterLe_image hΓ.lft.1)) ?_
    · rw [ExtLftCtx.seal_ext]
      exact hp
    · rw [ExtLftCtx.seal_ext]
      exact hf
  case resLoanActivate =>
    intros; rename_i he₀ he₁ hd hcf _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst he₀; subst he₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    have hf := ih T_d αs ρs Γ hΓ (by wf_sub) none
    rw [Finset.image_empty] at hf
    refine .resLoanActivate rfl rfl nofun (hΓ.lft.2 hd) (LftLe.refl rfl) ⟨nf _ _, nf _ _⟩
      (Compat.substDeclL hD hΓ.len hΓ.argsL hcf (by wf_sub) (by wf_sub))
      (by simpa only [Value.substDecl, TypeDecl.substLftVar_bind] using hf) ?_
    rw [ExtLftCtx.seal_ext]
    exact ExtSubtype.refl_ext _
  case resLoanDeadRight =>
    intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst he₀; subst he₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact .resLoanDeadRight rfl rfl nofun (hΓ.lft.2 hd) (nf _ _) (nF _ _) (nF _ _)
      (Compat.substDeclL hD hΓ.len hΓ.argsL hpc (by wf_sub) (by wf_sub))
      (Compat.substDeclL hD hΓ.len hΓ.argsL hcf (by wf_sub) (by wf_sub))
  case shrLoanSubsumed =>
    intros; rename_i hv₀ hv₁ hmem hle _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    refine .shrLoanSubsumed rfl rfl nofun (Finset.mem_image_of_mem _ hmem) (hΓ.lft.1 hle)
      ⟨nf _ _, nf _ _⟩ ?_
    rw [ExtLftCtx.restrict_ext]
    exact ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case box =>
    intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl]
    exact .box rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case tuple =>
    intros; rename_i hv₀ hv₁ hlen _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl]
    refine .tuple rfl rfl (by simpa using hlen) (ExtLftCtx.split_replicate rfl _)
      List.length_replicate (fun i hi => ?_)
    simp only [List.length_map] at hi
    simp only [List.getElem_map, List.getElem_replicate]
    exact ih i hi T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case bot =>
    intros; rename_i hv₀ hv₁ _ hcp ihf T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl]
    exact .bot rfl rfl (ihf T_d αs ρs Γ hΓ (by wf_sub) none)
      (Compat.substDeclL hD hΓ.len hΓ.argsL hcp (by wf_sub) (by wf_sub)) nofun
  case mutLoanDeadLeft =>
    intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact .mutLoanDeadLeft rfl rfl nofun (hΓ.lft.2 hdead) (ih T_d αs ρs Γ hΓ (by wf_sub)
      (by wf_sub))
  case shrLoanDeadLeft =>
    intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    refine .shrLoanDeadLeft rfl rfl nofun (hΓ.lft.2 hdead) ?_
    rw [ExtLftCtx.restrict_ext]
    exact ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case mutLoanRight =>
    intros; rename_i hv₀ hv₁ _ _ ihsub ihf T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    refine .mutLoanRight rfl rfl nofun (nf _ _) ?_ (ihf T_d αs ρs Γ hΓ (by wf_sub) none)
    rw [ExtLftCtx.seal_kill_ext]
    exact ihsub T_d αs ρs _ (hΓ.kill _) (by wf_sub) (by wf_sub)
  case mutLoanSame =>
    intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    refine .mutLoanSame rfl rfl (nf _ _) ?_
    rw [ExtLftCtx.seal_ext]
    exact ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case shrLoanRight =>
    intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    have hin := ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
    rw [Finset.image_insert] at hin
    refine .shrLoanRight rfl rfl (nf _ _) ?_
    rw [ExtLftCtx.restrict_ext]
    exact hin
  case adt =>
    intros
    rename_i T_a T_da αsa αs'a τsa τs'a hv₀ hv₁ hd hlenα hcomp hlenτ hargs ih T_d αs ρs Γ hΓ
      h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
    refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
      (fun i _ => ⟨nf _ _, nf _ _⟩) (fun j _ => ⟨nF _ _, nF _ _⟩) (fun j hj => ?_)
    · simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact LftComp.extSubstDecl hΓ.lft (hcomp i hi)
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      rw [ExtLftCtx.seal_ext]
      by_cases hcj : T_da.callable[j]? = some true
      · have hM : T_da.adtMode j .regular = .fnptr := by
          unfold TypeDecl.adtMode; rw [if_pos hcj]
        have hM' : T_da.extAdtMode j ExtSubtypeMode.regular.strict = .fnptr := by
          unfold TypeDecl.extAdtMode; rw [if_pos hcj]
        have haj := hargs j hj
        rw [hM] at haj
        rw [hM']
        exact (haj.substDeclFn hD hΓ.toS (by wf_sub) (by wf_sub)).toExtV
      · have hM : T_da.adtMode j .regular = .regular := by
          unfold TypeDecl.adtMode; rw [if_neg hcj]
        have hM' : T_da.extAdtMode j ExtSubtypeMode.regular.strict = .regular := by
          unfold TypeDecl.extAdtMode; rw [if_neg hcj]; rfl
        rw [hM']
        exact SubtypeMode.casesOn_of_eq_regular
          (Q := fun a => SubtypeMV D Δ_d _ a (T_da.tyVarVariance j) τsa[j] τs'a[j]) (ih j hj)
          hM T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case cons =>
    intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst hv₀; subst hv₁
    simp only [Value.substDecl]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
      (ExtLftCtx.split_replicate rfl _) List.length_replicate (fun k hk => ?_)
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
    · simp only [List.length_map] at hk
      simp only [List.getElem_map, List.getElem_replicate]
      exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case consAdt =>
    intros
    rename_i υs τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hex hτf hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    replace h₁ := hw₁.arityOk
    subst hv₀; subst hv₁
    simp only [Value.ArityOk] at h₁
    obtain ⟨T_d₁, hd₁, hlen₁, hτ₁⟩ := h₁
    obtain rfl := hd₁.unique hd
    have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormedLayout D Δ_d := by
      subst hτf; exact TypeDecl.fieldTypes_wellFormedLayout hD hd hw₁
    have hsub := le_of_eq hlen₁
    simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
    refine .consAdt (γs := []) (Γs := List.replicate υs.length (.ext Γ)) rfl rfl hd
      (by simpa using hlenα) (by simpa using hlenτ) ?_ hn (by simp [hex]) (by simp)
      List.nodup_nil (fun i _ => nf _ _) (fun j _ => nF _ _) rfl ?_ ?_ (by simp) ?_
    · intro j hj
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
    · rw [List.length_map, hlenυ, ← hτf]
      simp [TypeDecl.fieldTypes]
    · rw [ExtLftCtx.ext_withExists_nil]
      exact ExtLftCtx.split_replicate rfl _
    · intro k hk hk'
      simp only [List.length_map] at hk
      simp only [List.map_nil, ← TypeDecl.fieldTypes_substDecl_nil hD hd hsub, hτf,
        List.getElem_map, List.getElem_replicate]
      exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (hwτf k _)
  case adtStruct =>
    intros
    rename_i υs τf hv₀ hv₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    replace h₀ := hw₀.arityOk
    subst hv₀; subst hv₁
    simp only [Value.ArityOk] at h₀
    obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
    obtain rfl := hd₀.unique hd
    have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormedLayout D Δ_d := by
      subst hτf; exact TypeDecl.fieldTypes_wellFormedLayout hD hd hw₀
    have hsub := le_of_eq hlen₀
    simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
    refine .adtStruct (γs := []) (Γs := List.replicate υs.length (.ext Γ)) rfl rfl hd
      (by simpa using hlenα) hone (by simpa using hlenτ) ?_ (by simp [hex]) (by simp)
      List.nodup_nil (fun i _ => nf _ _) (fun j _ => nF _ _) rfl ?_ ?_ (by simp) ?_
    · intro j hj
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
    · rw [List.length_map, ← hlenυ, ← hτf]
      simp [TypeDecl.fieldTypes]
    · rw [ExtLftCtx.ext_withExists_nil]
      exact ExtLftCtx.split_replicate rfl _
    · intro k hk hk'
      simp only [List.length_map] at hk
      have hkf : k < τf.length := by omega
      simp only [List.map_nil, ← TypeDecl.fieldTypes_substDecl_nil hD hd hsub, hτf,
        List.getElem_map, List.getElem_replicate]
      exact ih k hkf T_d αs ρs Γ hΓ (hwτf k _) (by wf_sub)
  case fnPtr =>
    intros
    rename_i hγ hΓ_fb hv₀ hv₁ hlen hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hpa hpr
      T_d αs ρs Γ hΓ h₀ h₁
    have hn : SubtypeM D Δ_d _ ∅ .fnptr _ _ :=
      .fnPtr hγ hΓ_fb hv₀ hv₁ hlen hfr hC' hΓ' hδ hΓ₃ hιlen hιlive hC hsat hpa hpr
    exact (SubtypeM.toExt (hn.substDeclFn hD rfl T_d αs ρs Γ hΓ.toS h₀
      h₁).fnptr_toRegular).of_empty_alpha_ext
  case symbolicElim =>
    intros; subst_vars
    simp only [Value.substDecl]
    exact .symbolicElim rfl rfl nofun
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ hs ih T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst he₀; subst he₁
    simp only [Value.substDecl]
    exact .symbolicSubtype rfl rfl nofun
      (by simpa only [Value.substDecl] using ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case ifThenElse =>
    intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
    have hw₀ := h₀; have hw₁ := h₁
    subst he₀; subst he₁
    simp only [Value.substDecl]
    exact .ifThenElse rfl rfl (ih₀ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      (ih₁ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case covariant =>
    intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hs := ih T_d αs ρs Γ hΓ h₀ h₁
    rw [Finset.image_empty] at hs
    exact .covariant hs
  case contravariant =>
    intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
    have hs := ih T_d αs ρs Γ hΓ h₁ h₀
    rw [Finset.image_empty] at hs
    exact .contravariant hs
  case invariant =>
    intros; rename_i _ _ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
    have hs₀ := ih₀ T_d αs ρs Γ hΓ h₀ h₁
    have hs₁ := ih₁ T_d αs ρs Γ hΓ h₁ h₀
    rw [Finset.image_empty] at hs₀ hs₁
    exact .invariant hs₀ hs₁
  case fVar =>
    intros; rename_i _ ins _ nm hv htv T_d αs ρs Γ hΓ h₀ μ
    subst hv
    simp only [Value.substDecl]
    exact (hΓ.var nm htv Γ (Ctx.Le.refl Γ)).of_empty_ext
  case fBox =>
    intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    subst hv
    simp only [Value.substDecl]
    exact .box rfl (ih T_d αs ρs Γ hΓ (by wf_sub) μ)
  case fTuple =>
    intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    subst hv
    simp only [Value.substDecl]
    refine .tuple rfl (ExtLftCtx.split_replicate rfl _) List.length_replicate (fun i hi => ?_)
    simp only [List.length_map] at hi
    simp only [List.getElem_map, List.getElem_replicate]
    exact ih i hi T_d αs ρs Γ hΓ (by wf_sub) μ
  case fLit =>
    intros; rename_i hv T_d αs ρs Γ hΓ h₀ μ
    subst hv
    simp only [Value.substDecl]
    exact .lit rfl
  case fMutBorrow =>
    intros; rename_i hv _ _ ihsub ihf T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    subst hv
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    have hsub := ihsub T_d αs ρs _ (hΓ.kill _) (by wf_sub) (by wf_sub)
    have hfc := ihf T_d αs ρs Γ hΓ (by wf_sub)
    rw [Finset.image_empty] at hsub
    refine .mutBorrow rfl (nf _ _) ?_ (hfc _).change_alpha_inside
    rw [ExtLftCtx.kill_ext]
    exact hsub
  case fShrBorrow =>
    intros; rename_i hv T_d αs ρs Γ hΓ h₀ μ
    subst hv
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact .shrBorrow rfl (nF _ _)
  case fMutLoan =>
    intros; rename_i hv _ hcond ih T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    subst hv
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    refine .mutLoan rfl (nf _ _) ?_ (hcond.imp id (fun hd => hΓ.lft.2 hd))
    rw [ExtLftCtx.seal_ext]
    exact ih T_d αs ρs Γ hΓ (by wf_sub) μ
  case fShrLoan =>
    intros; rename_i hv _ hcond ih T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    subst hv
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    have hin := ih T_d αs ρs Γ hΓ (by wf_sub) μ
    rw [Finset.image_insert] at hin
    refine .shrLoan rfl (nf _ _) ?_ (hcond.imp id (fun hc => hc.imp
      (fun hd => hΓ.lft.2 hd)
      (fun ⟨γ, hγ, hle⟩ => ⟨_, Finset.mem_image_of_mem _ hγ, nf _ _, hΓ.lft.1 hle⟩)))
    rw [ExtLftCtx.restrict_ext]
    exact hin
  case fResBorrow =>
    intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    subst hv
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact .resBorrow rfl (by
      simpa only [Value.substDecl, TypeDecl.substLftVar_bind] using
        ih T_d αs ρs Γ hΓ (by wf_sub) μ)
  case fResLoan =>
    intros; rename_i hv _ _ ihc ihf T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    subst hv
    simp only [Value.substDecl, TypeDecl.substLftVar_bind]
    exact .resLoan rfl
      (by simpa only [Value.substDecl, TypeDecl.substLftVar_bind] using
        ihc T_d αs ρs Γ hΓ (by wf_sub) μ)
      (by simpa only [Value.substDecl, TypeDecl.substLftVar_bind] using
        ihf T_d αs ρs Γ hΓ (by wf_sub) μ)
  case fAdt =>
    intros; rename_i hv hd hlenα hlenτ hlftE _ ih T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    subst hv
    simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
    refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) (fun i _ => nf _ _) (fun j _ => nF _ _) ?_
      (fun j hj hcj => ?_)
    · obtain ⟨T_dβ, hdβ, βs', hlenβ, hcompβ, hconsβ⟩ := hlftE
      refine ⟨T_dβ, hdβ, βs'.map (·.bind (T_d.lftArg αs)), by simpa only [List.length_map],
        fun i hi => ?_, fun i _ => nf _ _, fun c hc => ?_⟩
      · simp only [List.length_map] at hi
        simpa only [List.getElem_map, ExtLftCtx.ext_ctx] using
          LftComp.extSubstDecl hΓ.lft (hcompβ i hi)
      · have hle := hΓ.lft.1 (hconsβ c hc)
        simpa only [TypeDecl.lftArg_map (f := (·.bind (T_d.lftArg αs))) rfl,
          ExtLftCtx.ext_ctx] using hle
    · simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have hfj := ih j hj hcj T_d αs ρs Γ hΓ (by wf_sub) none
      rw [Finset.image_empty] at hfj
      rw [ExtLftCtx.seal_ext]
      exact hfj
  case fCons =>
    intros; rename_i hv hd hlenτ hn hlenυ _ ih T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    subst hv
    simp only [Value.substDecl]
    refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
      (by simpa only [List.length_map] using hlenυ) (ExtLftCtx.split_replicate rfl _)
      List.length_replicate (fun k hk => ?_)
    simp only [List.length_map] at hk
    simp only [List.getElem_map, List.getElem_replicate]
    exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) μ
  case fStruct =>
    intros; rename_i τf hv hd hlenα hlenτ hone hex hτf _ ih T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    replace h₀ := hw₀.arityOk
    subst hv; subst hτf
    simp only [Value.ArityOk] at h₀
    obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
    obtain rfl := hd₀.unique hd
    simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
    refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) hone hex (fun i _ => nf _ _)
      (fun j _ => nF _ _) (TypeDecl.fieldTypes_substDecl_nil hD hd (le_of_eq hlen₀)).symm
      (ExtLftCtx.split_replicate rfl _) List.length_replicate (fun k _ hk' => ?_)
    simp only [List.length_map] at hk'
    simp only [List.getElem_map, List.getElem_replicate]
    exact ih k hk' T_d αs ρs Γ hΓ
      (TypeDecl.fieldTypes_wellFormedLayout_of_args hD hd hlen₀
        (Value.WellFormedLayout.adt_iff.mp hw₀).2.1 k hk') μ
  case fBot =>
    intros; rename_i hv T_d αs ρs Γ hΓ h₀ μ
    subst hv
    simp only [Value.substDecl]
    exact .bot rfl
  case fFnPtr =>
    intros; rename_i hv T_d αs ρs Γ hΓ h₀ μ
    subst hv
    simp only [Value.substDecl]
    exact .fnPtr rfl (nF _ _)
  case fSymbolic =>
    intros; subst_vars
    simp only [Value.substDecl]
    exact .symbolic rfl
  case fIfThenElse =>
    intros; rename_i he hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ μ
    have hw₀ := h₀
    subst he
    simp only [Value.substDecl]
    exact .ifThenElse rfl (ih₀ T_d αs ρs Γ hΓ (by wf_sub) μ) (ih₁ T_d αs ρs Γ hΓ (by wf_sub) μ)

end BorrowCheck.BC
