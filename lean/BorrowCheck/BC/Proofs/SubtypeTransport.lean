/-
  BorrowCheck.BC.Proofs.SubtypeTransport — composing an ADT header's variance
  transport onto one side of an arbitrary `Subtype` or `Forgettable` derivation.

  The full-subtyping twin of `SharedSubtype.substDeclTrans` follows by primitive
  transitivity, and its `Forgettable` companion by Forgettable-Subtype.

  The header retains its already-composed, Γ-generalized type-argument
  premises (`SubstHdrT`).
-/
module

public import BorrowCheck.BC.Proofs.SharedTransitivity
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.VarianceTransport

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- The instantiated `j`-th type argument of `T_d`, as `WfVariance.substDecl`
    reads it. -/
def tyDT (T_d : TypeDecl) (τs : List Value) (j : Nat)
    (hj : j < T_d.typeVars.length) : Value :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-- The header data relating the two instantiations `(αs, τs)` and `(αs', τs')`
    of `T_d` at the full subtyping level.

    It carries the four composed subtyping transports of `SubstHdr` at the
    full subtyping level. -/
structure SubstHdrT (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  /-- `Subtype-SharedBorrow` reads its inner type with *shared* subtyping, so the
      shared header travels along. -/
  shared : SubstHdr D Δ Γ T_d αs αs' τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α w (tyDT T_d τs j hj) →
      Subtype D Δ Γ' Α w (tyDT T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α w (tyDT T_d τs' j hj) →
      Subtype D Δ Γ' Α w (tyDT T_d τs j hj)
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α (tyDT T_d τs' j hj) w →
      Subtype D Δ Γ' Α (tyDT T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α (tyDT T_d τs j hj) w →
      Subtype D Δ Γ' Α (tyDT T_d τs' j hj) w

  /-- The variance transport of the header: the two instantiations of a declared type are
      compared according to its variance. Data rather than derived from the core variance
      (`SubstHdrT.ofCore`), so that a lifetime-only header (`SubstHdrT.ofLft`) gets it
      without transporting the core subtyping hypotheses along `replace_dead`. -/
  tr : ∀ {Γ' : LftCtx} {p : Variance} {f : Value}, Ctx.Le Γ Γ' → WfDeclTy D p T_d f →
    SubtypeV D Δ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-- The two argument lists have equal shapes. -/
private theorem SubstHdrT.shape {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') :
    τs.map Value.shape = τs'.map Value.shape :=
  hdr.shared.shape

/-- Two instantiations of the same well-formed declared type are compatible. -/
private theorem SubstHdrT.compat {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hdr.shared.compat hg

/-- The header's variance transport itself. -/
private theorem SubstHdrT.transport {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D p T_d f) :
    SubtypeV D Δ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  hdr.tr hΓ hf

/-- A header whose variance transport is the core variance (`WfVariance.substDecl`), from
    its other components. -/
theorem SubstHdrT.ofCore {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h_shared : SubstHdr D Δ Γ T_d αs αs' τs τs')
    (h_lft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (h_post : ∀ j (hj : j < T_d.typeVars.length),
      .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α w (tyDT T_d τs j hj) →
      Subtype D Δ Γ' Α w (tyDT T_d τs' j hj))
    (h_postRev : ∀ j (hj : j < T_d.typeVars.length),
      .contravariant ≤ (T_d.typeVars[j]).variance →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α w (tyDT T_d τs' j hj) →
      Subtype D Δ Γ' Α w (tyDT T_d τs j hj))
    (h_pre : ∀ j (hj : j < T_d.typeVars.length),
      .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α (tyDT T_d τs' j hj) w →
      Subtype D Δ Γ' Α (tyDT T_d τs j hj) w)
    (h_preRev : ∀ j (hj : j < T_d.typeVars.length),
      .contravariant ≤ (T_d.typeVars[j]).variance →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' Α (tyDT T_d τs j hj) w →
      Subtype D Δ Γ' Α (tyDT T_d τs' j hj) w) :
    SubstHdrT D Δ Γ T_d αs αs' τs τs' := by
  have htyV : ∀ j (hj : j < T_d.typeVars.length),
      SubtypeV D Δ Γ (T_d.typeVars[j]).variance (tyDT T_d τs j hj) (tyDT T_d τs' j hj) := by
    intro j hj
    cases hv : (T_d.typeVars[j]).variance with
    | covariant =>
        exact .covariant
          (h_post j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
    | contravariant =>
        exact .contravariant
          (h_preRev j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
    | invariant =>
        exact .invariant
          (h_post j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
          (h_postRev j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
  exact ⟨h_shared, h_lft, h_post, h_postRev, h_pre, h_preRev,
    fun hΓ hf => hf.variance.substDecl (fun a ha => hf.fnv a ha) h_shared.shape
      (fun l hl => (h_lft l hl).mono hΓ)
      (fun j hj => by
        unfold TypeDecl.adtMode
        by_cases hc : T_d.call[j]? = some true
        · rw [if_pos hc]
          exact h_shared.fn j hj hc hΓ
        · rw [if_neg hc]
          exact (htyV j hj).mono hΓ)
      h_shared.wf hf.wf hf.arity hf.noEmpty⟩

/-- The header comparison for a lifetime binder, read at the polarity the
    position demands. -/
private theorem SubstHdrT.lftAt {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ)

/-- **The `f = .var a` case.**  No recursion at all: the composed header
    hypotheses *are* the six statements, and the `WfVariance-Var` premise
    `p ≤ variance` upgrades the polarity side condition. -/
private theorem SubstHdrT.varTrans {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D p T_d (.var a))
    {Α : LftSet} {v w : Value} (d : Subtype D Δ Γ' Α v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       Subtype D Δ Γ' Α v ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       Subtype D Δ Γ' Α v ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       Subtype D Δ Γ' Α ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       Subtype D Δ Γ' Α ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option LftVar)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDT T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDT, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.post i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.postRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.pre i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.preRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

/-- The header of a *lifetime-only* comparison. With the same type arguments on
    both sides every type-argument transport is the identity, so only the
    lifetime comparisons have to be supplied. -/
theorem SubstHdrT.ofLft {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) :
    SubstHdrT D Δ Γ T_d αs αs' τs τs where
  shared :=
    { wf := ⟨hwf, hargs, hargs, hnd⟩
      lft := hlft
      post := by intro _ _ _ _ _ _ h; exact h
      postRev := by intro _ _ _ _ _ _ h; exact h
      pre := by intro _ _ _ _ _ _ h; exact h
      preRev := by intro _ _ _ _ _ _ h; exact h
      fn := fun _ _ _ _ _ => SubtypeMV.refl_self }
  lft := hlft
  post := by intro _ _ _ _ _ _ _ h; exact h
  postRev := by intro _ _ _ _ _ _ _ h; exact h
  pre := by intro _ _ _ _ _ _ _ h; exact h
  preRev := by intro _ _ _ _ _ _ _ h; exact h
  tr := fun hΓ hf =>
    (hf.variance.substDeclBoth (fun a ha => hf.fnv a ha)).2 rfl
      (fun l hl => (hlft l hl).mono hΓ)
      (fun _ _ _ => SubtypeMV.refl_self)
      (fun _ _ _ => SubtypeMV.refl_self)
      ⟨hwf, hargs, hargs, hnd⟩ hf.wf hf.arity hf.noEmpty

/-- **Composing an arbitrary derivation with an ADT header's variance transport,
at the full subtyping level.**

Writing `A = σ(f)` and `B = σ'(f)` for the two instantiations of a well-varianced
declared type `f`, `WfVariance.substDecl` gives `SubtypeV p A B`. The conjuncts
below are the ways of composing that transport onto one side of an arbitrary
derivation; `.covariant ≤ p` is exactly "the transport supplies `A ≤ B`".

The one-sided conclusions compose the header's variance comparison with the
arbitrary derivation. The two-sided conclusions compose once more at the other
endpoint. Primitive transitivity avoids recursion through the derivation. -/
private theorem Subtype.substDeclTrans
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {Α : LftSet} {v₀ w₀ : Value} (d : Subtype D Δ Γ₀ Α v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
      ((.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
          Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
       (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
          Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
       (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
          Subtype D Δ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
       (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
          Subtype D Δ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀)) ∧
      (((.covariant ≤ p → w₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
         (.contravariant ≤ p → w₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            Subtype D Δ Γ₀ Α v₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
         (.covariant ≤ p → v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            Subtype D Δ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
         (.contravariant ≤ p → v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
            Subtype D Δ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀)) →
        ∀ {p₂ : Variance} {f₂ : Value}, WfDeclTy D p₂ T_d f₂ →
        ((.covariant ≤ p₂ → w₀ = f₂.substDecl T_d (αs.map LftVar.ofOpt) τs →
            Subtype D Δ Γ₀ Α v₀ (f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
         (.contravariant ≤ p₂ → w₀ = f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            Subtype D Δ Γ₀ Α v₀ (f₂.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
         (.covariant ≤ p₂ → v₀ = f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
            Subtype D Δ Γ₀ Α (f₂.substDecl T_d (αs.map LftVar.ofOpt) τs) w₀) ∧
         (.contravariant ≤ p₂ → v₀ = f₂.substDecl T_d (αs.map LftVar.ofOpt) τs →
            Subtype D Δ Γ₀ Α (f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs') w₀)) →
        (.covariant ≤ p → .contravariant ≤ p₂ →
           v₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' → w₀ = f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
           Subtype D Δ Γ₀ Α (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f₂.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
        (.contravariant ≤ p → .covariant ≤ p₂ →
           v₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs → w₀ = f₂.substDecl T_d (αs.map LftVar.ofOpt) τs →
           Subtype D Δ Γ₀ Α (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') (f₂.substDecl T_d (αs'.map LftVar.ofOpt) τs'))) := by
  intro hΓ p f hf
  have ht := hdr.tr hΓ hf
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro hp he
      rw [he] at d
      exact SubtypeM.transRule d (ht.of_le hp).out_cov.of_empty_alpha
    · intro hp he
      rw [he] at d
      exact SubtypeM.transRule d (ht.of_le hp).out_contra.of_empty_alpha
    · intro hp he
      rw [he] at d
      exact SubtypeM.transRule (ht.of_le hp).out_cov.of_empty_alpha d
    · intro hp he
      rw [he] at d
      exact SubtypeM.transRule (ht.of_le hp).out_contra.of_empty_alpha d
  · intro hleft p₂ f₂ hf₂ hright
    have ht₂ := hdr.tr hΓ hf₂
    constructor
    · intro hp hp₂ he₀ he₁
      have hd := hleft.2.2.1 hp he₀
      rw [he₁] at hd
      exact SubtypeM.transRule hd (ht₂.of_le hp₂).out_contra.of_empty_alpha
    · intro hp hp₂ he₀ he₁
      have hd := hright.1 hp₂ he₁
      rw [he₀] at hd
      exact SubtypeM.transRule (ht.of_le hp).out_contra.of_empty_alpha hd

/-- Inversion of `fn_vars` at a mutable borrow. -/
theorem Value.InFnVars.mutBorrow_inv {α : Option LftVar} {τ_p τ_c : Value} {a : String}
    (h : Value.InFnVars D (.mutBorrow α τ_p τ_c) a) :
    Value.InFnVars D τ_p a ∨ Value.InFnVars D τ_c a := by
  cases h with
  | tuple he => nomatch he
  | box he => nomatch he
  | shrBorrow he => nomatch he
  | mutLoan he => nomatch he
  | shrLoan he => nomatch he
  | mutBorrowPromised he h' =>
      injection he
      subst_vars
      exact .inl h'
  | mutBorrowCurrent he h' =>
      injection he
      subst_vars
      exact .inr h'
  | resBorrowPromised he => nomatch he
  | resBorrowFuture he => nomatch he
  | resLoanPromised he => nomatch he
  | resLoanCurrent he => nomatch he
  | resLoanFuture he => nomatch he
  | ifThenElseLeft he => nomatch he
  | ifThenElseRight he => nomatch he
  | adtCall he => nomatch he
  | adtNotCall he => nomatch he
  | cons he => nomatch he
  | fnPtr he => nomatch he

/-- Inversion of `fn_vars` at a mutable loan. -/
theorem Value.InFnVars.mutLoan_inv {α : Option LftVar} {τ : Value} {a : String}
    (h : Value.InFnVars D (.mutLoan α τ) a) : Value.InFnVars D τ a := by
  cases h with
  | tuple he => nomatch he
  | box he => nomatch he
  | shrBorrow he => nomatch he
  | mutLoan he h' =>
      injection he
      subst_vars
      exact h'
  | shrLoan he => nomatch he
  | mutBorrowPromised he => nomatch he
  | mutBorrowCurrent he => nomatch he
  | resBorrowPromised he => nomatch he
  | resBorrowFuture he => nomatch he
  | resLoanPromised he => nomatch he
  | resLoanCurrent he => nomatch he
  | resLoanFuture he => nomatch he
  | ifThenElseLeft he => nomatch he
  | ifThenElseRight he => nomatch he
  | adtCall he => nomatch he
  | adtNotCall he => nomatch he
  | cons he => nomatch he
  | fnPtr he => nomatch he

/-- **The `Forgettable` companion of `Subtype.substDeclTrans`**: the header's
variance transport relates the two instantiations of `f`, and
Forgettable-Subtype moves forgettability backwards along it. -/
theorem Forgettable.substDeclTrans
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {Α₀ : LftSet} {ins₀ : Bool} {g₀ : Value}
    (d : Forgettable D Δ Γ₀ Α₀ ins₀ g₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D p T_d f →
      (Variance.covariant ≤ p → g₀ = f.substDecl T_d (αs'.map LftVar.ofOpt) τs' →
         Forgettable D Δ Γ₀ Α₀ ins₀ (f.substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
      (Variance.contravariant ≤ p → g₀ = f.substDecl T_d (αs.map LftVar.ofOpt) τs →
         Forgettable D Δ Γ₀ Α₀ ins₀ (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
  intro hΓ p f hf
  have ht := hdr.tr hΓ hf
  refine ⟨fun hp he => ?_, fun hp he => ?_⟩
  · rw [he] at d
    exact .subtype (ht.of_le hp).out_cov.of_empty_alpha d
  · rw [he] at d
    exact .subtype (ht.of_le hp).out_contra.of_empty_alpha d

end BorrowCheck.BC

end
