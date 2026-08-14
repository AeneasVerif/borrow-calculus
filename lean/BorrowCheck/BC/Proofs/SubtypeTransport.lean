/-
  BorrowCheck.BC.Proofs.SubtypeTransport — composing an ADT header's variance
  transport onto one side of an arbitrary `Subtype` or `Forgettable` derivation.

  This is the full-subtyping twin of `SharedSubtype.substDeclTrans`, proved
  simultaneously with its `Forgettable` companion.  The two must be mutual:

    * `Subtype-Bot` and the two `-Dead-Right` rules carry a `Forgettable`
      premise on the source, which moves in the third and fourth conjuncts, so
      the `Subtype` transport needs the `Forgettable` one;
    * `Forgettable-MutableBorrow` and `-MutableBorrow-Endable` carry `Subtype`
      premises, so the `Forgettable` transport needs the `Subtype` one.

  Neither needs *transitivity*: both merely compose a transport onto one side of
  an arbitrary derivation, and the header's type-argument premises are taken in
  already-composed, Γ-generalized form (`SubstHdrT`).  That is what lets
  `TypeDecl.fieldTypes_forgettable` be proved here rather than downstream of
  `Subtype.forgettable_left`, which is what breaks the cycle blocking
  `Subtype.trans`.
-/
import BorrowCheck.BC.Proofs.VarianceTransport

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- The instantiated `j`-th type argument of `T_d`, as `WfVariance.substDecl`
    reads it. -/
private def tyDT (T_d : TypeDecl) (τs : List Value) (j : Nat)
    (hj : j < T_d.typeVars.length) : Value :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-- The header data relating the two instantiations `(αs, τs)` and `(αs', τs')`
    of `T_d` at the full subtyping level.

    Besides the four composed subtyping transports of `SubstHdr` it carries two
    *forgettability* transports.  Those cannot be derived from the subtyping
    ones — deriving them is exactly `Subtype.forgettable_left`, which is
    downstream of this module.  At a lifetime-only header (`τs = τs'`) they are
    the identity, which is all `TypeDecl.fieldTypes_forgettable` needs. -/
structure SubstHdrT (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  /-- `Subtype-SharedBorrow` reads its inner type with *shared* subtyping, so the
      shared header travels along. -/
  shared : SubstHdr D Δ Γ T_d αs αs' τs τs'
  shape : τs.map Value.shape = τs'.map Value.shape
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' w (tyDT T_d τs j hj) → Subtype D Δ Γ' w (tyDT T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' w (tyDT T_d τs' j hj) → Subtype D Δ Γ' w (tyDT T_d τs j hj)
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' (tyDT T_d τs' j hj) w → Subtype D Δ Γ' (tyDT T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      Subtype D Δ Γ' (tyDT T_d τs j hj) w → Subtype D Δ Γ' (tyDT T_d τs' j hj) w
  forget : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {ins : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' ins (tyDT T_d τs' j hj) →
      Forgettable D Δ Γ' ins (tyDT T_d τs j hj)
  forgetRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {ins : Bool}, Ctx.Le Γ Γ' →
      Forgettable D Δ Γ' ins (tyDT T_d τs j hj) →
      Forgettable D Δ Γ' ins (tyDT T_d τs' j hj)

/-- The *raw* variance-indexed header premises, recovered by feeding
    `Subtype.refl` to the composed forms. -/
theorem SubstHdrT.tyV {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') :
    ∀ j (hj : j < T_d.typeVars.length),
      SubtypeV D Δ Γ (T_d.typeVars[j]).variance
        (tyDT T_d τs j hj) (tyDT T_d τs' j hj) := by
  intro j hj
  cases hv : (T_d.typeVars[j]).variance with
  | covariant =>
      exact .covariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | contravariant =>
      exact .contravariant
        (hdr.preRev j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | invariant =>
      exact .invariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
        (hdr.postRev j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))

/-- The header's variance transport itself. -/
theorem SubstHdrT.transport {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfVariance D false p T_d f) :
    SubtypeV D Δ Γ' p (f.substDecl T_d αs τs) (f.substDecl T_d αs' τs') :=
  hf.substDecl hdr.shape
    (fun l hl => (hdr.lft l hl).mono hΓ)
    (fun j hj => (hdr.tyV j hj).mono hΓ) rfl

/-- The header comparison for a lifetime binder, read at the polarity the
    position demands. -/
theorem SubstHdrT.lftAt {Γ Γ' : LftCtx} {T_d : TypeDecl}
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
theorem SubstHdrT.varTrans {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfVariance D false p T_d (.var a))
    {v w : Value} (d : Subtype D Δ Γ' v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d αs τs →
       Subtype D Δ Γ' v ((Value.var a).substDecl T_d αs' τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d αs' τs' →
       Subtype D Δ Γ' v ((Value.var a).substDecl T_d αs τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d αs' τs' →
       Subtype D Δ Γ' ((Value.var a).substDecl T_d αs τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d αs τs →
       Subtype D Δ Γ' ((Value.var a).substDecl T_d αs' τs') w) := by
  cases hf with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDT T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDT, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.post i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.postRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.pre i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.preRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d)⟩
  | _ => simp_all

/-- The `f = .var a` case for the forgettability half. -/
theorem SubstHdrT.varForget {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfVariance D false p T_d (.var a))
    {ins : Bool} {g : Value} (h : Forgettable D Δ Γ' ins g) :
    (.covariant ≤ p → g = (Value.var a).substDecl T_d αs' τs' →
       Forgettable D Δ Γ' ins ((Value.var a).substDecl T_d αs τs)) ∧
    (.contravariant ≤ p → g = (Value.var a).substDecl T_d αs τs →
       Forgettable D Δ Γ' ins ((Value.var a).substDecl T_d αs' τs')) := by
  cases hf with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDT T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDT, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.forget i hi (Variance.le_trans hp hle) hΓ (he ▸ h),
        fun hp he => hdr.forgetRev i hi (Variance.le_trans hp hle) hΓ (he ▸ h)⟩
  | _ => simp_all

/-- **Composing an arbitrary derivation with an ADT header's variance transport,
at the full subtyping level.**

Writing `A = σ(f)` and `B = σ'(f)` for the two instantiations of a well-varianced
declared type `f`, `WfVariance.substDecl` gives `SubtypeV p A B`.  The conjuncts
below are the ways of composing that transport onto one side of an arbitrary
derivation; `.covariant ≤ p` is exactly "the transport supplies `A ≤ B`".

Proved simultaneously for `Subtype`, `SubtypeV` and `Forgettable`: `Subtype-Bot`
and the two `-Dead-Right` rules move a `Forgettable` premise, and
`Forgettable-MutableBorrow` moves a `Subtype` premise. -/
theorem Subtype.substDeclTrans (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdrT D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {v₀ w₀ : Value} (d : Subtype D Δ Γ₀ v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfVariance D false p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d αs τs →
         Subtype D Δ Γ₀ v₀ (f.substDecl T_d αs' τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d αs' τs' →
         Subtype D Δ Γ₀ v₀ (f.substDecl T_d αs τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d αs' τs' →
         Subtype D Δ Γ₀ (f.substDecl T_d αs τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d αs τs →
         Subtype D Δ Γ₀ (f.substDecl T_d αs' τs') w₀) := by
  have hsh : ∀ g : Value,
      (Value.substDecl T_d αs τs g).shape = (Value.substDecl T_d αs' τs' g).shape :=
    Value.shape_substDecl hdr.shape
  refine Subtype.rec
    (motive_1 := fun Γ' v w _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfVariance D false p T_d f →
        (.covariant ≤ p → w = f.substDecl T_d αs τs →
           Subtype D Δ Γ' v (f.substDecl T_d αs' τs')) ∧
        (.contravariant ≤ p → w = f.substDecl T_d αs' τs' →
           Subtype D Δ Γ' v (f.substDecl T_d αs τs)) ∧
        (.covariant ≤ p → v = f.substDecl T_d αs' τs' →
           Subtype D Δ Γ' (f.substDecl T_d αs τs) w) ∧
        (.contravariant ≤ p → v = f.substDecl T_d αs τs →
           Subtype D Δ Γ' (f.substDecl T_d αs' τs') w))
    (motive_2 := fun Γ' q a b _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfVariance D false p T_d f →
        (q ≤ p → b = f.substDecl T_d αs τs →
           SubtypeV D Δ Γ' q a (f.substDecl T_d αs' τs')) ∧
        (q.reverse ≤ p → b = f.substDecl T_d αs' τs' →
           SubtypeV D Δ Γ' q a (f.substDecl T_d αs τs)) ∧
        (q ≤ p → a = f.substDecl T_d αs' τs' →
           SubtypeV D Δ Γ' q (f.substDecl T_d αs τs) b) ∧
        (q.reverse ≤ p → a = f.substDecl T_d αs τs →
           SubtypeV D Δ Γ' q (f.substDecl T_d αs' τs') b))
    (motive_3 := fun Γ' ins g _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfVariance D false p T_d f →
        (.covariant ≤ p → g = f.substDecl T_d αs' τs' →
           Forgettable D Δ Γ' ins (f.substDecl T_d αs τs)) ∧
        (.contravariant ≤ p → g = f.substDecl T_d αs τs →
           Forgettable D Δ Γ' ins (f.substDecl T_d αs' τs')))
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?fvar ?fbox ?ftuple ?flit ?fmutBorrow ?fmutBorrowEndable ?fshrBorrow
    ?fmutLoan ?fshrLoan ?fadt ?fcons ?fstruct ?fbot
    d
  case refl =>
      intro Γ' v w heq hΓ p f hf
      subst heq
      exact ⟨fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra⟩
  case mutBorrow =>
      intro Γ' v w α β τp τ'p τc τ'c he0 he1 hle hprom hcur ihp ihc hΓ p f hf
      have d : Subtype D Δ Γ' v w := .mutBorrow he0 he1 hle hprom hcur
      subst he0; subst he1
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
          have hgp := hf.mutBorrow_inv_promise
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.2 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).1 hp hgce)
          · injection he with hβ hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle))
              ((ihp hΓ hgp).2.2.1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).2.1 hp hgce)
          · injection he with hα hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp))
              ((ihp hΓ hgp).2.1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).2.2.1 hp hgce)
          · injection he with hα hgpe hgce
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp))
              ((ihp hΓ hgp).1 (Variance.reverse_le_reverse hp) hgpe)
              ((ihc hΓ hg).2.2.2 hp hgce)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrBorrow =>
      intro Γ' v w α β τ τ' he0 he1 hle hss hΓ p f hf
      have d : Subtype D Δ Γ' v w := .shrBorrow he0 he1 hle hss
      subst he0; subst he1
      cases f with
      | shrBorrow γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hst := SharedSubtype.substDeclTrans hD hdr.shared hss hΓ hg
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .shrBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle)) (hst.1 hp hge)
          · injection he with hβ hge
            exact .shrBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle)) (hst.2.1 hp hge)
          · injection he with hα hge
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp)) (hst.2.2.1 hp hge)
          · injection he with hα hge
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp)) (hst.2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case mutLoan =>
      intro Γ' v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : Subtype D Δ Γ' v w := .mutLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | mutLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp)) ((ih hΓ hg).1 hp hge)
          · injection he with hβ hge
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp)) ((ih hΓ hg).2.1 hp hge)
          · injection he with hα hge
            exact .mutLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.1 hp hge)
          · injection he with hα hge
            exact .mutLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrLoan =>
      intro Γ' v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : Subtype D Δ Γ' v w := .shrLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | shrLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hge
            exact .shrLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp)) ((ih hΓ hg).1 hp hge)
          · injection he with hβ hge
            exact .shrLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp)) ((ih hΓ hg).2.1 hp hge)
          · injection he with hα hge
            exact .shrLoan rfl rfl (LftLe.trans (hfwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.1 hp hge)
          · injection he with hα hge
            exact .shrLoan rfl rfl (LftLe.trans (hbwd hp) (hα ▸ hle)) ((ih hΓ hg).2.2.2 hp hge)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case box =>
      intro Γ' v w τ τ' he0 he1 hs ih hΓ p f hf
      have d : Subtype D Δ Γ' v w := .box he0 he1 hs
      subst he0; subst he1
      cases f with
      | box g =>
          have hg := hf.box_inv
          simp only [Value.substDecl]
          exact ⟨fun hp he => .box rfl rfl ((ih hΓ hg).1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.2.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.2.2 hp (by injection he))⟩
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case tuple =>
      intro Γ' v w as bs he0 he1 hlen hss ih hΓ p f hf
      have d : Subtype D Δ Γ' v w := .tuple he0 he1 hlen hss
      subst he0; subst he1
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1 hp (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).2.1 hp (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case bot =>
      intro Γ' v w τ τb he0 he1 hforget hcompat ihfg hΓ p f hf
      have d : Subtype D Δ Γ' v w := .bot he0 he1 hforget hcompat
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he => .bot rfl rfl ((ihfg hΓ hf).1 hp he)
          (Compat.trans (he ▸ hcompat) (Compat.ofShape (hsh f).symm)),
        fun hp he => .bot rfl rfl ((ihfg hΓ hf).2 hp he)
          (Compat.trans (he ▸ hcompat) (Compat.ofShape (hsh f)))⟩
      · intro hp he
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans (Compat.ofShape (hsh g).symm) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl hforget
              (Compat.trans (Compat.ofShape (hsh g)) (hg ▸ hcompat))
        | _ => simp [Value.substDecl] at he
  case mutBorrowDeadRight =>
      intro Γ' v w α τp τc he1 hd hforget hpc hc ihfg hΓ p f hf
      have d : Subtype D Δ Γ' v w := .mutBorrowDeadRight he1 hd hforget hpc hc
      subst he1
      refine ⟨?_, ?_,
        fun hp he => .mutBorrowDeadRight rfl hd ((ihfg hΓ hf).1 hp he) hpc
          (Compat.trans (Compat.ofShape (hsh f)) (he ▸ hc)),
        fun hp he => .mutBorrowDeadRight rfl hd ((ihfg hΓ hf).2 hp he) hpc
          (Compat.trans (Compat.ofShape (hsh f).symm) (he ▸ hc))⟩
      · intro hp he
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.mutBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (Compat.ofShape (hsh _))
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα hgp hgc
            subst hgp; subst hgc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget
              (Compat.trans (Compat.ofShape (hsh gp).symm)
                (Compat.trans hpc (Compat.ofShape (hsh gc)))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.mutBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (Compat.ofShape (hsh _).symm)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα hgp hgc
            subst hgp; subst hgc
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget
              (Compat.trans (Compat.ofShape (hsh gp))
                (Compat.trans hpc (Compat.ofShape (hsh gc).symm))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case shrBorrowDeadRight =>
      intro Γ' v w α τ he1 hd hforget hc ihfg hΓ p f hf
      have d : Subtype D Δ Γ' v w := .shrBorrowDeadRight he1 hd hforget hc
      subst he1
      refine ⟨?_, ?_,
        fun hp he => .shrBorrowDeadRight rfl hd ((ihfg hΓ hf).1 hp he)
          (Compat.trans (Compat.ofShape (hsh f)) (he ▸ hc)),
        fun hp he => .shrBorrowDeadRight rfl hd ((ihfg hΓ hf).2 hp he)
          (Compat.trans (Compat.ofShape (hsh f).symm) (he ▸ hc))⟩
      · intro hp he
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (Compat.ofShape (hsh _))
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (Compat.ofShape (hsh _).symm)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hforget hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanDeadLeft =>
      intro Γ' v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : Subtype D Δ Γ' v w := .mutLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he),
        fun hp he => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case shrLoanDeadLeft =>
      intro Γ' v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : Subtype D Δ Γ' v w := .shrLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      refine ⟨fun hp he => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he),
        fun hp he => .shrLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .shrLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanRight =>
      intro Γ' v w α τ τ' he0 he1 hs hforget ih ihfg hΓ p f hf
      have d : Subtype D Δ Γ' v w := .mutLoanRight he0 he1 hs hforget
      subst he0; subst he1
      have hkill : Ctx.Le Γ (Γ'.kill α) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' α)
      refine ⟨?_, ?_,
        fun hp he => .mutLoanRight rfl rfl ((ih hkill hf).2.2.1 hp he)
          ((ihfg hΓ hf).1 hp he),
        fun hp he => .mutLoanRight rfl rfl ((ih hkill hf).2.2.2 hp he)
          ((ihfg hΓ hf).2 hp he)⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).1 hp hτ').mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).2.1 hp hτ').mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
              hforget
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanSame =>
      intro Γ' v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : Subtype D Δ Γ' v w := .mutLoanSame he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .mutLoanSame rfl rfl ((ih hΓ hf).2.2.2 hp he)⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with _ hτ'
            exact .mutLoanSame rfl rfl ((ih hΓ hg).2.1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case shrLoanRight =>
      intro Γ' v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : Subtype D Δ Γ' v w := .shrLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.2 hp he)⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with _ hτ'
            exact .shrLoanRight rfl rfl ((ih hΓ hg).1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrLoanRegular_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with _ hτ'
            exact .shrLoanRight rfl rfl ((ih hΓ hg).2.1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case adt =>
      intro Γ' v w U bs bs' σs σs' he0 he1 hlenb hlft hlenσ hsv ihv hΓ p f hf
      have d : Subtype D Δ Γ' v w := .adt he0 he1 hlenb hlft hlenσ hsv
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv
          /- the header comparison for the `i`-th lifetime argument of `U'`, read
             at the variance `U'` declares for that position -/
          have hlfwd : Variance.covariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' ((D.lookup U').lftVariance i)
                (cs[i].bind (T_d.lftArg αs)) (cs[i].bind (T_d.lftArg αs')) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
            rw [hcli]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          have hlbwd : Variance.contravariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' ((D.lookup U').lftVariance i)
                (cs[i].bind (T_d.lftArg αs')) (cs[i].bind (T_d.lftArg αs)) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
            rw [hcli]
            exact LftComp.of_reverse
              (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlfwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).1 (Variance.le_compose hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlbwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).2.1 (Variance.reverse_le_compose hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlfwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.1
                (Variance.le_compose hp) (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlbwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.2
                (Variance.reverse_le_compose hp) (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case cons =>
      intro Γ' v w U n bs bs' σs σs' us us' he0 he1 hadtp hlenu hus ihadt ihus hΓ p f hf
      have d : Subtype D Δ Γ' v w := .cons he0 he1 hadtp hlenu hus
      subst he0; subst he1
      cases f with
      | cons U' n' cs gs ws =>
          obtain ⟨hfa, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case consAdt =>
      intro Γ' v w U n bs bs' σs σs' us tf he0 he1 hadtp hn htf hlenu hus ihadt ihus hΓ p f hf
      have d : Subtype D Δ Γ' v w := .consAdt he0 he1 hadtp hn htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : ((D.lookup U).typeVars.length ≤ gs.length) :=
              Nat.le_of_eq hf.adt_inv.2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := n) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : us.length = ((D.lookup U).fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hadt' hn
              (TypeDecl.fieldTypes_substDecl hD (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            refine (ihus k hk hΓ (WfVariance.fieldType_wf_false hD hf (by omega))).1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : ((D.lookup U).typeVars.length ≤ gs.length) :=
              Nat.le_of_eq hf.adt_inv.2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := n) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : us.length = ((D.lookup U).fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hadt' hn
              (TypeDecl.fieldTypes_substDecl hD (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            refine (ihus k hk hΓ (WfVariance.fieldType_wf_false hD hf (by omega))).2.1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .consAdt rfl rfl hadt' hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .consAdt rfl rfl hadt' hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case adtStruct =>
      intro Γ' v w U bs bs' σs σs' us tf he0 he1 hone hadtp htf hlenu hus ihadt ihus hΓ p f hf
      have d : Subtype D Δ Γ' v w := .adtStruct he0 he1 hone hadtp htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .adtStruct rfl rfl hone hadt' htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .adtStruct rfl rfl hone hadt' htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).2.1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : ((D.lookup U).typeVars.length ≤ gs.length) :=
              Nat.le_of_eq hf.adt_inv.2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : ((D.lookup U).fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hone hadt'
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
              (WfVariance.fieldType_wf_false hD hf hk)).2.2.1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : ((D.lookup U).typeVars.length ≤ gs.length) :=
              Nat.le_of_eq hf.adt_inv.2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : ((D.lookup U).fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hone hadt'
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
              (WfVariance.fieldType_wf_false hD hf hk)).2.2.2 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case covariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he => .covariant ((ih hΓ hf).1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.2.2 hp he)⟩
  case contravariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he => .contravariant ((ih hΓ hf).2.2.2 hp he),
        fun hp he => .contravariant ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .contravariant ((ih hΓ hf).2.1 hp he),
        fun hp he => .contravariant ((ih hΓ hf).1 hp he)⟩
  case invariant =>
      intro Γ' a b _ _ ih₀ ih₁ hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      exact ⟨fun hp he => .invariant ((ih₀ hΓ hf).1 (hco hp) he) ((ih₁ hΓ hf).2.2.2 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.1 (hco hp) he) ((ih₁ hΓ hf).2.2.1 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.2.1 (hco hp) he) ((ih₁ hΓ hf).2.1 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.2.2 (hco hp) he) ((ih₁ hΓ hf).1 (hco hp) he)⟩
  all_goals sorry

end BorrowCheck.BC
