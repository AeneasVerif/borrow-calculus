/-
  BorrowCheck.BC.Proofs.DeepTF.Header — the ADT header data of the deep
  substitution transport (`DeepTF/SubstDeclTrans.lean`).

  `SubstHdrD … G SG` relates two instantiations `(αs, τs)` and `(αs', τs')` of a
  declaration `T_d`. It carries the *raw* comparisons of the type arguments as height
  certificates below a height `n` at which every certificate composes
  (`DTFHComposable`, the induction hypothesis of the cut): shared ones at the binders
  with `SG j = true`, regular ones at those with `G j = true` (`G ≤ SG`). The four
  one-sided compositions of each comparison (`SubstHdrD.post`, …, `SubstHdrD.spreRev`)
  follow. A header built from `Subtype-Adt` has `G` and `SG` true everywhere; one built
  from `SharedSubtype-Adt` has `G` false everywhere, since its type arguments are only
  related by shared subtyping.

  Since the raw comparisons are certificates, a header moves under a binder
  (`SubstHdrD.addLives`) and along `replace_dead(Γ', γ, ·)` at the binders of `callable`
  type variables (`SubstHdrD.repl`, by the height-preserving `SubtypeVDTFH.replaceDead`):
  the comparison of two instantiations of a declared function pointer walks down the
  components after `replace_dead`, which are instantiations at the replaced arguments.

  The declared types the transports walk down are bundled with a *guard*
  (`WfDeclTyG`, `WfDeclTyS`: every type variable of the type has `G`, resp. `SG`).
  Inversions keep the guards, including through ADT unfolding
  (`Value.tyvars_substDecl`).
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Variance

@[expose] public section

namespace BorrowCheck.BC

/-- The instantiated `j`-th type argument of `T_d`. -/
def tyDDTF (T_d : TypeDecl) (τs : List Value) (j : Nat)
    (hj : j < T_d.typeVars.length) : Value :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-! ### Composition packages (moved from `DeepTF/CutPrelude.lean`) -/

/-- Every regular certificate of height `n` composes, on either side, with any
    partner, given the `callable` part of the well-formedness of the composite's
    source. -/
def DTFHComposableR (D : DeclCtx) (Δ : TyVarCtx) (n : Nat) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {a b : Value},
    SubtypeDTFH D Δ n Γ Α a b →
    (a.WellFormedL D Δ → ∀ {c : Value}, a.Closed → c.Closed →
      SubtypeDTF D Δ Γ Α b c → (hcs : a.WellFormedCS D Δ := by cs_close) →
      SubtypeDTF D Δ Γ Α a c) ∧
    (b.WellFormedL D Δ → ∀ {c : Value}, c.Closed → b.Closed →
      SubtypeDTF D Δ Γ Α c a → (hcs : c.WellFormedCS D Δ := by cs_close) →
      SubtypeDTF D Δ Γ Α c b)

/-- Every shared certificate of height `n` composes, on either side, with any
    partner. The shared cut needs only this half: shared rules have shared premises
    only, so it is independent of the regular cut. -/
def DTFHComposableS (D : DeclCtx) (Δ : TyVarCtx) (n : Nat) : Prop :=
  ∀ {Γ : LftCtx} {a b : Value},
    SharedDTFH D Δ n Γ a b →
    (a.WellFormedL D Δ → ∀ {c : Value}, a.Closed → c.Closed →
      SharedDTF D Δ Γ b c → SharedDTF D Δ Γ a c) ∧
    (b.WellFormedL D Δ → ∀ {c : Value}, c.Closed → b.Closed →
      SharedDTF D Δ Γ c a → SharedDTF D Δ Γ c b)

/-- Every regular and every shared certificate of height `n` composes, on
    either side, with any partner. -/
def DTFHComposable (D : DeclCtx) (Δ : TyVarCtx) (n : Nat) : Prop :=
  DTFHComposableR D Δ n ∧ DTFHComposableS D Δ n

theorem SubtypeVDTFH.compX_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposableR D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SubtypeVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ)
    (hcsa : a.WellFormedCS D Δ) (hcsb : b.WellFormedCS D Δ) :
    SubtypeVDTF.CompX D Δ Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z Z hΓ hA hla hlz hbz
      exact ((ih _ (by omega)) ((h.transportX hΓ hA.1 hA.2.1 hA.2.2 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w Z hΓ hA hlw hlb hwa' hcs
      exact ((ih _ (by omega)) ((h.transportX hΓ hA.1 hA.2.1 hA.2.2 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).2 hwb hlw hlb hwa'
    · intro hq
      exfalso
      exact Variance.contravariant_not_le_covariant hq
    · intro hq
      exfalso
      exact Variance.contravariant_not_le_covariant hq
  | contravariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq
      exfalso
      exact Variance.covariant_not_le_contravariant hq
    · intro hq
      exfalso
      exact Variance.covariant_not_le_contravariant hq
    · intro hq Γ' Α z Z hΓ hA hlb hlz haz
      exact ((ih _ (by omega)) ((h.transportX hΓ hA.1 hA.2.2 hA.2.1 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w Z hΓ hA hlw hla hwb' hcs
      exact ((ih _ (by omega)) ((h.transportX hΓ hA.1 hA.2.2 hA.2.1 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).2 hwa hlw hla hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z Z hΓ hA hla hlz hbz
      exact ((ih _ (by omega)) ((h.transportX hΓ hA.1 hA.2.1 hA.2.2 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w Z hΓ hA hlw hlb hwa' hcs
      exact ((ih _ (by omega)) ((h.transportX hΓ hA.1 hA.2.1 hA.2.2 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).2 hwb hlw hlb hwa'
    · intro hq Γ' Α z Z hΓ hA hlb hlz haz
      exact ((ih _ (by omega)) ((h'.transportX hΓ hA.1 hA.2.2 hA.2.1 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w Z hΓ hA hlw hla hwb' hcs
      exact ((ih _ (by omega)) ((h'.transportX hΓ hA.1 hA.2.2 hA.2.1 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).2 hwa hlw hla hwb'

theorem SharedVDTFH.compX_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposableS D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SharedVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) :
    SharedVDTF.CompX D Δ Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' z Z hΓ hA hla hlz hbz
      exact ((ih _ (by omega)) (h.transportX hΓ hA.1 hA.2.1 hA.2.2)).1 hwa hla hlz hbz
    · intro hq Γ' w Z hΓ hA hlw hlb hwa'
      exact ((ih _ (by omega)) (h.transportX hΓ hA.1 hA.2.1 hA.2.2)).2 hwb hlw hlb hwa'
    · intro hq
      exact False.elim (Variance.contravariant_not_le_covariant hq)
    · intro hq
      exact False.elim (Variance.contravariant_not_le_covariant hq)
  | contravariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq
      exact False.elim (Variance.covariant_not_le_contravariant hq)
    · intro hq
      exact False.elim (Variance.covariant_not_le_contravariant hq)
    · intro hq Γ' z Z hΓ hA hlb hlz haz
      exact ((ih _ (by omega)) (h.transportX hΓ hA.1 hA.2.2 hA.2.1)).1 hwb hlb hlz haz
    · intro hq Γ' w Z hΓ hA hlw hla hwb'
      exact ((ih _ (by omega)) (h.transportX hΓ hA.1 hA.2.2 hA.2.1)).2 hwa hlw hla hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' z Z hΓ hA hla hlz hbz
      exact ((ih _ (by omega)) (h.transportX hΓ hA.1 hA.2.1 hA.2.2)).1 hwa hla hlz hbz
    · intro hq Γ' w Z hΓ hA hlw hlb hwa'
      exact ((ih _ (by omega)) (h.transportX hΓ hA.1 hA.2.1 hA.2.2)).2 hwb hlw hlb hwa'
    · intro hq Γ' z Z hΓ hA hlb hlz haz
      exact ((ih _ (by omega)) (h'.transportX hΓ hA.1 hA.2.2 hA.2.1)).1 hwb hlb hlz haz
    · intro hq Γ' w Z hΓ hA hlw hla hwb'
      exact ((ih _ (by omega)) (h'.transportX hΓ hA.1 hA.2.2 hA.2.1)).2 hwa hlw hla hwb'

/-- Header data relating two instantiations of `T_d`, for the deep forms: the raw
    comparisons of the type arguments, as certificates below a height at which every
    certificate composes. -/
structure SubstHdrD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) (G SG : Nat → Bool) : Prop where
  wf : SubstWfOkC D T_d Δ τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  /- A regular comparison is also a shared one. -/
  gsg : ∀ j, j < T_d.typeVars.length → G j = true → SG j = true
  /- The raw comparisons: regular ones at the binders with `G`, shared ones at the
     binders with `SG`. -/
  raw : ∃ n, (∀ m < n, DTFHComposableS D Δ m) ∧
    (∀ j (hj : j < T_d.typeVars.length), G j = true → (∀ m < n, DTFHComposableR D Δ m) ∧
      ∃ k < n, SubtypeVDTFH D Δ k Γ (T_d.typeVars[j]).variance (tyDDTF T_d τs j hj)
        (tyDDTF T_d τs' j hj)) ∧
    (∀ j (hj : j < T_d.typeVars.length), SG j = true → ∃ k < n,
      SharedVDTFH D Δ k Γ (T_d.typeVars[j]).variance (tyDDTF T_d τs j hj)
        (tyDDTF T_d τs' j hj))

/-- A declared type walked by the regular transport: every type variable has
    the guard. -/
structure WfDeclTyG (D : DeclCtx) (G : Nat → Bool) (p : Variance) (T_d : TypeDecl)
    (f : Value) : Prop where
  ty : WfDeclTy D false p T_d f
  guard : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ f.tyvars → G j = true

/-- A declared type walked by the shared transport: every type variable has the
    shared guard. -/
structure WfDeclTyS (D : DeclCtx) (SG : Nat → Bool) (p : Variance) (T_d : TypeDecl)
    (f : Value) : Prop where
  ty : WfDeclTy D true p T_d f
  guard : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ f.tyvars → SG j = true

/-! ### Header projections -/

section Hdr

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {G SG : Nat → Bool}

/-- An instantiated type argument is an argument (the arities agree). -/
theorem SubstHdrD.tyDDTF_mem (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) : tyDDTF T_d τs j hj ∈ τs ∧ tyDDTF T_d τs' j hj ∈ τs' := by
  obtain ⟨v, hv⟩ := TypeDecl.tyArg_isSome_of_lt hj hdr.wf.len
  obtain ⟨v', hv'⟩ := TypeDecl.tyArg_isSome_of_lt hj hdr.wf.len'
  simp only [tyDDTF, hv, hv', Option.getD_some]
  exact ⟨TypeDecl.tyArg_some_mem hv, TypeDecl.tyArg_some_mem hv'⟩

/-- The regular composition package at a guarded binder. -/
theorem SubstHdrD.compX (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hG : G j = true) :
    SubtypeVDTF.CompX D Δ Γ (T_d.typeVars[j]).variance (tyDDTF T_d τs j hj)
      (tyDDTF T_d τs' j hj) := by
  obtain ⟨n, -, hreg, -⟩ := hdr.raw
  obtain ⟨ih, k, hk, h⟩ := hreg j hj hG
  exact h.compX_of_smaller ih hk (hdr.wf.args _ (hdr.tyDDTF_mem j hj).1)
    (hdr.wf.args' _ (hdr.tyDDTF_mem j hj).2)
    (hdr.wf.argsWF _ (hdr.tyDDTF_mem j hj).1).toCS (hdr.wf.argsWF' _ (hdr.tyDDTF_mem j hj).2).toCS

/-- The shared composition package at a binder with the shared guard. -/
theorem SubstHdrD.scompX (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hSG : SG j = true) :
    SharedVDTF.CompX D Δ Γ (T_d.typeVars[j]).variance (tyDDTF T_d τs j hj)
      (tyDDTF T_d τs' j hj) := by
  obtain ⟨n, ih, -, hsh⟩ := hdr.raw
  obtain ⟨k, hk, h⟩ := hsh j hj hSG
  exact h.compX_of_smaller ih hk (hdr.wf.args _ (hdr.tyDDTF_mem j hj).1)
    (hdr.wf.args' _ (hdr.tyDDTF_mem j hj).2)

/-- The raw regular type-argument comparison at a guarded binder. -/
theorem SubstHdrD.tyV (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hG : G j = true) :
    SubtypeVDTF D Δ Γ (T_d.typeVars[j]).variance (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj) := by
  obtain ⟨n, -, hreg, -⟩ := hdr.raw
  obtain ⟨-, k, -, h⟩ := hreg j hj hG
  exact h.erase

/-- The raw shared type-argument comparison at a binder with the shared guard. -/
theorem SubstHdrD.styV (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hSG : SG j = true) :
    SharedVDTF D Δ Γ (T_d.typeVars[j]).variance (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj) := by
  obtain ⟨n, -, -, hsh⟩ := hdr.raw
  obtain ⟨k, -, h⟩ := hsh j hj hSG
  exact h.erase

/- The regular compositions produce derivations between values closed outside
   their layout annotations, as the forgettability premises need. -/

theorem SubstHdrD.post (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hG : G j = true)
    (hp : .covariant ≤ (T_d.typeVars[j]).variance)
    {Γ' : LftCtx} {Α : LftSet} {w : Value} {Z : Finset Lifetime} (hΓ : Ctx.LeExcept Z Γ Γ')
    (hA : AvoidX Z Γ (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj))
    (hw : w.Closed) (hb : (tyDDTF T_d τs' j hj).Closed)
    (h : SubtypeDTF D Δ Γ' Α w (tyDDTF T_d τs j hj)) (hcs : w.WellFormedCS D Δ) :
    SubtypeDTF D Δ Γ' Α w (tyDDTF T_d τs' j hj) :=
  (hdr.compX j hj hG).2.1 hp hΓ hA hw hb h hcs

theorem SubstHdrD.postRev (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hG : G j = true)
    (hp : .contravariant ≤ (T_d.typeVars[j]).variance)
    {Γ' : LftCtx} {Α : LftSet} {w : Value} {Z : Finset Lifetime} (hΓ : Ctx.LeExcept Z Γ Γ')
    (hA : AvoidX Z Γ (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj))
    (hw : w.Closed) (ha : (tyDDTF T_d τs j hj).Closed)
    (h : SubtypeDTF D Δ Γ' Α w (tyDDTF T_d τs' j hj)) (hcs : w.WellFormedCS D Δ) :
    SubtypeDTF D Δ Γ' Α w (tyDDTF T_d τs j hj) :=
  (hdr.compX j hj hG).2.2.2 hp hΓ hA hw ha h hcs

theorem SubstHdrD.pre (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hG : G j = true)
    (hp : .covariant ≤ (T_d.typeVars[j]).variance)
    {Γ' : LftCtx} {Α : LftSet} {w : Value} {Z : Finset Lifetime} (hΓ : Ctx.LeExcept Z Γ Γ')
    (hA : AvoidX Z Γ (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj))
    (ha : (tyDDTF T_d τs j hj).Closed) (hw : w.Closed)
    (h : SubtypeDTF D Δ Γ' Α (tyDDTF T_d τs' j hj) w) :
    SubtypeDTF D Δ Γ' Α (tyDDTF T_d τs j hj) w :=
  (hdr.compX j hj hG).1 hp hΓ hA ha hw h

theorem SubstHdrD.preRev (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hG : G j = true)
    (hp : .contravariant ≤ (T_d.typeVars[j]).variance)
    {Γ' : LftCtx} {Α : LftSet} {w : Value} {Z : Finset Lifetime} (hΓ : Ctx.LeExcept Z Γ Γ')
    (hA : AvoidX Z Γ (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj))
    (hb : (tyDDTF T_d τs' j hj).Closed) (hw : w.Closed)
    (h : SubtypeDTF D Δ Γ' Α (tyDDTF T_d τs j hj) w) :
    SubtypeDTF D Δ Γ' Α (tyDDTF T_d τs' j hj) w :=
  (hdr.compX j hj hG).2.2.1 hp hΓ hA hb hw h

/- The shared compositions, between values closed outside their layout
   annotations, as the cut needs. -/

theorem SubstHdrD.spost (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hSG : SG j = true)
    (hp : .covariant ≤ (T_d.typeVars[j]).variance)
    {Γ' : LftCtx} {w : Value} {Z : Finset Lifetime} (hΓ : Ctx.LeExcept Z Γ Γ')
    (hA : AvoidX Z Γ (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj))
    (hw : w.Closed) (hb : (tyDDTF T_d τs' j hj).Closed)
    (h : SharedDTF D Δ Γ' w (tyDDTF T_d τs j hj)) :
    SharedDTF D Δ Γ' w (tyDDTF T_d τs' j hj) :=
  (hdr.scompX j hj hSG).2.1 hp hΓ hA hw hb h

theorem SubstHdrD.spostRev (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hSG : SG j = true)
    (hp : .contravariant ≤ (T_d.typeVars[j]).variance)
    {Γ' : LftCtx} {w : Value} {Z : Finset Lifetime} (hΓ : Ctx.LeExcept Z Γ Γ')
    (hA : AvoidX Z Γ (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj))
    (hw : w.Closed) (ha : (tyDDTF T_d τs j hj).Closed)
    (h : SharedDTF D Δ Γ' w (tyDDTF T_d τs' j hj)) :
    SharedDTF D Δ Γ' w (tyDDTF T_d τs j hj) :=
  (hdr.scompX j hj hSG).2.2.2 hp hΓ hA hw ha h

theorem SubstHdrD.spre (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hSG : SG j = true)
    (hp : .covariant ≤ (T_d.typeVars[j]).variance)
    {Γ' : LftCtx} {w : Value} {Z : Finset Lifetime} (hΓ : Ctx.LeExcept Z Γ Γ')
    (hA : AvoidX Z Γ (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj))
    (ha : (tyDDTF T_d τs j hj).Closed) (hw : w.Closed)
    (h : SharedDTF D Δ Γ' (tyDDTF T_d τs' j hj) w) :
    SharedDTF D Δ Γ' (tyDDTF T_d τs j hj) w :=
  (hdr.scompX j hj hSG).1 hp hΓ hA ha hw h

theorem SubstHdrD.spreRev (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) (j : Nat)
    (hj : j < T_d.typeVars.length) (hSG : SG j = true)
    (hp : .contravariant ≤ (T_d.typeVars[j]).variance)
    {Γ' : LftCtx} {w : Value} {Z : Finset Lifetime} (hΓ : Ctx.LeExcept Z Γ Γ')
    (hA : AvoidX Z Γ (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj))
    (hb : (tyDDTF T_d τs' j hj).Closed) (hw : w.Closed)
    (h : SharedDTF D Δ Γ' (tyDDTF T_d τs j hj) w) :
    SharedDTF D Δ Γ' (tyDDTF T_d τs' j hj) w :=
  (hdr.scompX j hj hSG).2.2.1 hp hΓ hA hb hw h

theorem SubstHdrD.lftAt (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ)

/-- `SubstHdrD.compat` for a declared well-formed layout (e.g. an annotation). -/
theorem SubstHdrD.compatL (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {g : Value}
    (hg : g.WellFormedLayout D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  Value.compat_substDecl hdr.wf.toSubstWfOk hg.toBound

theorem SubstHdrD.compat (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  Value.compat_substDecl hdr.wf.toSubstWfOk hg.toLayoutBound

theorem SubstHdrD.wfInst (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) : (g.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedL D Δ :=
  Value.WellFormedL.substDecl hdr.wf.decls g αs τs hdr.wf.len hdr.wf.args hg.toLayoutBound.toL
    hdr.wf.closed (hg.closed g)

theorem SubstHdrD.wfInst' (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {g : Value}
    (hg : g.WellFormed D T_d.tyVarCtx) : (g.substDecl T_d (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ :=
  Value.WellFormedL.substDecl hdr.wf.decls g αs' τs' hdr.wf.len' hdr.wf.args' hg.toLayoutBound.toL
    hdr.wf.closed' (hg.closed g)

/-- The header's regular variance transport. -/
theorem SubstHdrD.transport (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {p : Variance} {f : Value} (hf : WfDeclTyG D G p T_d f) :
    SubtypeVDTF D Δ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  ((hf.ty.variance.substDeclBothD hf.ty.outerCS).2 rfl) hdr.wf.shape
    (fun l hl => (hdr.lft l hl).mono hΓ)
    (fun j hj hm => (hdr.tyV j hj (hf.guard j hj hm)).mono hΓ)
    (fun j hj hm => (hdr.styV j hj (hdr.gsg j hj (hf.guard j hj hm))).mono hΓ)
    hdr.wf hf.ty.wf hf.ty.arity hf.ty.noEmpty

/-- The header's shared variance transport. -/
theorem SubstHdrD.stransport (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {p : Variance} {f : Value} (hf : WfDeclTyS D SG p T_d f) :
    SharedVDTF D Δ Γ' p (f.substDecl T_d (αs.map LftVar.ofOpt) τs) (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') :=
  (hf.ty.variance.substDeclBothD hf.ty.outerCS).1 hdr.wf.shape
    (fun l hl => (hdr.lft l hl).mono hΓ)
    (fun j hj hm => (hdr.styV j hj (hf.guard j hj hm)).mono hΓ)
    hdr.wf hf.ty.wf hf.ty.arity hf.ty.noEmpty

/-- The `f = .var a` case of the regular transport. -/
theorem SubstHdrD.varTrans (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {p : Variance} {a : String} (hf : WfDeclTyG D G p T_d (.var a))
    {Α : LftSet} {v w : Value} (d : SubtypeDTF D Δ Γ' Α v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       v.Closed → ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
       (hcs : v.WellFormedCS D Δ := by cs_close) →
       SubtypeDTF D Δ Γ' Α v ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       v.Closed → ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
       (hcs : v.WellFormedCS D Δ := by cs_close) →
       SubtypeDTF D Δ Γ' Α v ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
       SubtypeDTF D Δ Γ' Α ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
       SubtypeDTF D Δ Γ' Α ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
  have hguard := hf.guard
  cases hf.ty.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hG : G i = true := hguard i hi (by simp [Value.tyvars, hname])
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d (βs.map LftVar.ofOpt) ρs = tyDDTF T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDDTF, hname]
      simp only [hsub]
      exact ⟨fun hp he hl hl' hcs => hdr.post i hi hG (Variance.le_trans hp hle) (hΓ.leExcept ∅) AvoidX.empty hl hl'
          (he ▸ d) hcs,
        fun hp he hl hl' hcs => hdr.postRev i hi hG (Variance.le_trans hp hle) (hΓ.leExcept ∅) AvoidX.empty hl hl'
          (he ▸ d) hcs,
        fun hp he hl hl' => hdr.pre i hi hG (Variance.le_trans hp hle) (hΓ.leExcept ∅) AvoidX.empty hl hl'
          (he ▸ d),
        fun hp he hl hl' => hdr.preRev i hi hG (Variance.le_trans hp hle) (hΓ.leExcept ∅) AvoidX.empty hl hl'
          (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

/-- The `f = .var a` case of the shared transport. -/
theorem SubstHdrD.svarTrans (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {p : Variance} {a : String} (hf : WfDeclTyS D SG p T_d (.var a))
    {v w : Value} (d : SharedDTF D Δ Γ' v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       v.Closed → ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed →
       SharedDTF D Δ Γ' v ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       v.Closed → ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs).Closed →
       SharedDTF D Δ Γ' v ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs' →
       ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs).Closed → w.Closed →
       SharedDTF D Δ Γ' ((Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d (αs.map LftVar.ofOpt) τs →
       ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs').Closed → w.Closed →
       SharedDTF D Δ Γ' ((Value.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') w) := by
  have hguard := hf.guard
  cases hf.ty.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hSG : SG i = true := hguard i hi (by simp [Value.tyvars, hname])
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d (βs.map LftVar.ofOpt) ρs = tyDDTF T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDDTF, hname]
      simp only [hsub]
      exact ⟨fun hp he hl hl' => hdr.spost i hi hSG (Variance.le_trans hp hle) (hΓ.leExcept ∅) AvoidX.empty hl hl'
          (he ▸ d),
        fun hp he hl hl' => hdr.spostRev i hi hSG (Variance.le_trans hp hle) (hΓ.leExcept ∅) AvoidX.empty hl hl'
          (he ▸ d),
        fun hp he hl hl' => hdr.spre i hi hSG (Variance.le_trans hp hle) (hΓ.leExcept ∅) AvoidX.empty hl hl'
          (he ▸ d),
        fun hp he hl hl' => hdr.spreRev i hi hSG (Variance.le_trans hp hle) (hΓ.leExcept ∅) AvoidX.empty hl hl'
          (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

end Hdr

/-! ### Guarded inversions -/

section Inv

variable {D : DeclCtx} {G : Nat → Bool} {p : Variance} {T_d : TypeDecl}

/-- A guard is inherited along an inclusion of type variables. -/
private theorem guard_sub {f g : Value} {X : Value → Finset String}
    (hg : X g ⊆ X f)
    (h : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X f → G j = true) :
    ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X g → G j = true :=
  fun j hj hm => h j hj (hg hm)

theorem WfDeclTyG.ofTrue {f : Value} (h : WfDeclTy D false p T_d f) :
    WfDeclTyG D (fun _ => true) p T_d f :=
  ⟨h, fun _ _ _ => rfl⟩

theorem WfDeclTyG.box_inv {g : Value} (h : WfDeclTyG D G p T_d (.box g)) :
    WfDeclTyG D G p T_d g :=
  ⟨h.ty.box_inv, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩

theorem WfDeclTyG.tuple_inv {gs : List Value} (h : WfDeclTyG D G p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfDeclTyG D G p T_d gs[i] := fun i hi =>
  ⟨h.ty.tuple_inv i hi,
    guard_sub (X := Value.tyvars) (Value.tyvars_tuple_sub (List.getElem_mem hi)) h.guard⟩

theorem WfDeclTyG.mutBorrow_inv {α : Option LftVar} {gp gc : Value}
    (h : WfDeclTyG D G p T_d (.mutBorrow α gp gc)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyG D G p T_d gc := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.mutBorrow_inv
  exact ⟨i, hi, hα, hle, ⟨hg, guard_sub (X := Value.tyvars)
    (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyG.mutBorrow_inv_promise {α : Option LftVar} {gp gc : Value}
    (h : WfDeclTyG D G p T_d (.mutBorrow α gp gc)) : WfDeclTyG D G p.reverse T_d gp :=
  ⟨h.ty.mutBorrow_inv_promise, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩

theorem WfDeclTyG.shrBorrow_inv {α : Option LftVar} {g : Value}
    (h : WfDeclTyG D G p T_d (.shrBorrow α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyS D G p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.shrBorrow_inv
  exact ⟨i, hi, hα, hle, ⟨hg, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyG.mutLoan_inv {α : Option LftVar} {g : Value}
    (h : WfDeclTyG D G p T_d (.mutLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyG D G p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.mutLoan_inv
  exact ⟨i, hi, hα, hle, ⟨hg, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyG.shrLoanRegular_inv {α : Option LftVar} {g : Value}
    (h : WfDeclTyG D G p T_d (.shrLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyG D G p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.shrLoanRegular_inv
  exact ⟨i, hi, hα, hle, ⟨hg, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyG.adt_inv {U : String} {U_d : TypeDecl}
    {cs : List (Option LftVar)} {gs : List Value} (hd : D.HasTypeDecl U U_d)
    (h : WfDeclTyG D G p T_d (.adt U cs gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose (U_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length), WfDeclTyG D G (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := h.ty.adt_inv hd
  exact ⟨hlα, hcl, hlτ, fun j hj => ⟨hgl j hj, guard_sub (X := Value.tyvars)
    (Value.tyvars_adt_sub (List.getElem_mem hj)) h.guard⟩⟩

theorem WfDeclTyG.cons_inv {U : String} {n : Nat} {gs ws : List Value}
    (h : WfDeclTyG D G p T_d (.cons U n gs ws)) :
    (∀ g ∈ gs, g.WellFormedLayout D T_d.tyVarCtx) ∧
      ∀ k (hk : k < ws.length), WfDeclTyG D G p T_d ws[k] := by
  obtain ⟨hargs, hws⟩ := h.ty.cons_inv
  exact ⟨hargs, fun k hk => ⟨hws k hk, guard_sub (X := Value.tyvars)
    (Value.tyvars_cons_sub (List.getElem_mem hk)) h.guard⟩⟩

theorem WfDeclTyG.resLoan_inv {α β : Option LftVar} {gp gc gf : Value}
    (h : WfDeclTyG D G p T_d (.resLoan α gp gc β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ β = some (T_d.lifetimes[j]).name ∧
      p ≤ (T_d.lifetimes[i]).variance ∧ p.reverse ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTyG D G p.reverse T_d gp ∧ WfDeclTyG D G p T_d gc ∧ WfDeclTyG D G p T_d gf := by
  obtain ⟨i, hi, j, hj, hα, hβ, hqα, hqβ, hgp, hgc, hgf⟩ := h.ty.resLoan_invTF
  exact ⟨i, hi, j, hj, hα, hβ, hqα, hqβ,
    ⟨hgp, guard_sub (X := Value.tyvars) (fun y hy => by simp [Value.tyvars, hy]) h.guard⟩,
    ⟨hgc, guard_sub (X := Value.tyvars) (fun y hy => by simp [Value.tyvars, hy]) h.guard⟩,
    ⟨hgf, guard_sub (X := Value.tyvars) (fun y hy => by simp [Value.tyvars, hy]) h.guard⟩⟩

theorem WfDeclTyG.resBorrow_inv {α β : Option LftVar} {gp gf : Value}
    (h : WfDeclTyG D G p T_d (.resBorrow α gp β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ β = some (T_d.lifetimes[j]).name ∧
      p.reverse ≤ (T_d.lifetimes[i]).variance ∧ p ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTyG D G p T_d gp ∧ WfDeclTyG D G p.reverse T_d gf := by
  obtain ⟨i, hi, j, hj, hα, hβ, hqα, hqβ, hgp, hgf⟩ := h.ty.resBorrow_invTF
  exact ⟨i, hi, j, hj, hα, hβ, hqα, hqβ,
    ⟨hgp, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩,
    ⟨hgf, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩⟩

/-- The position of a bound type variable. -/
theorem TypeDecl.tyArg_of_bound {D : DeclCtx} {U_d : TypeDecl} {υs : List Value}
    (hlen : U_d.typeVars.length ≤ υs.length) {a : String}
    (ha : (Value.var a).WellFormedL D U_d.boundTyVarCtx) :
    ∃ j, ∃ hj : j < U_d.typeVars.length, (U_d.typeVars[j]).name = a ∧
      (U_d.tyArg υs a).getD (.var a) = υs[j]'(by omega) := by
  rw [Value.WellFormedL.var_iff] at ha
  change a ∈ U_d.boundTypeVars at ha
  simp only [TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have hsome : (U_d.typeVars.findIdx? (fun x => x.name = b.name)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨b, hb, by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  have hj' := List.findIdx?_eq_some_iff_getElem.mp hj
  obtain ⟨hjlt, hjname, -⟩ := hj'
  refine ⟨j, hjlt, by simpa using hjname, ?_⟩
  simp only [TypeDecl.tyArg, hj, List.getElem?_eq_getElem (show j < υs.length by omega),
    Option.getD_some]

/-- Shifting lifetimes does not change the type variables. -/
private theorem Value.tyvars_shiftLft :
    ∀ v : Value, ∀ c : Nat, (v.shiftLft c).tyvars = v.tyvars := by
  have hlist : ∀ {vs : List Value}, (∀ v ∈ vs, ∀ c : Nat, (v.shiftLft c).tyvars = v.tyvars) →
      ∀ c : Nat, (vs.map (Value.shiftLft c)).foldl (fun acc τ => acc ∪ τ.tyvars) ∅ =
        vs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅ := by
    intro vs ih c
    ext x
    simp only [foldl_union_mem, List.mem_map]
    constructor
    · rintro (hx | ⟨τ, ⟨v, hv, rfl⟩, hx⟩)
      · exact .inl hx
      · exact .inr ⟨v, hv, by rwa [ih v hv c] at hx⟩
    · rintro (hx | ⟨v, hv, hx⟩)
      · exact .inl hx
      · exact .inr ⟨_, ⟨v, hv, rfl⟩, by rwa [ih v hv c]⟩
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _; simp only [Value.shiftLft]
  case var => intro _ _; simp only [Value.shiftLft]
  case tuple => intro _ ih c; simp only [Value.shiftLft, Value.tyvars]; exact hlist ih c
  case mutBorrow => intro _ _ _ ihp ihc c; simp only [Value.shiftLft, Value.tyvars, ihp, ihc]
  case shrBorrow => intro _ _ ih c; simp only [Value.shiftLft, Value.tyvars, ih]
  case mutLoan => intro _ _ ih c; simp only [Value.shiftLft, Value.tyvars, ih]
  case shrLoan => intro _ _ ih c; simp only [Value.shiftLft, Value.tyvars, ih]
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf c; simp only [Value.shiftLft, Value.tyvars, ihp, ihc, ihf]
  case resBorrow => intro _ _ _ _ ihp ihf c; simp only [Value.shiftLft, Value.tyvars, ihp, ihf]
  case box => intro _ ih c; simp only [Value.shiftLft, Value.tyvars, ih]
  case adt => intro _ _ _ ih c; simp only [Value.shiftLft, Value.tyvars]; exact hlist ih c
  case cons => intro _ _ _ _ _ ih c; simp only [Value.shiftLft, Value.tyvars]; exact hlist ih c
  case bot => intro _ _ _; simp only [Value.shiftLft, Value.tyvars]
  case fnPtr =>
    intro _ _ _ _ ihs ih c
    simp only [Value.shiftLft, Value.tyvars, ih, hlist ihs (c + 1)]
  case symbolic => intro _ _ _; simp only [Value.shiftLft]
  case ifThenElse => intro _ _ _ ih₀ ih₁ c; simp only [Value.shiftLft, Value.tyvars, ih₀, ih₁]

/-- Opening lifetimes does not change the type variables. -/
private theorem Value.tyvars_openLft (βs : List (Option Lifetime)) :
    ∀ v : Value, ∀ k : Nat, (v.openLft k βs).tyvars = v.tyvars := by
  have hlist : ∀ {vs : List Value}, (∀ v ∈ vs, ∀ k : Nat, (v.openLft k βs).tyvars = v.tyvars) →
      ∀ k : Nat, (vs.map (Value.openLft k βs)).foldl (fun acc τ => acc ∪ τ.tyvars) ∅ =
        vs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅ := by
    intro vs ih k
    ext x
    simp only [foldl_union_mem, List.mem_map]
    constructor
    · rintro (hx | ⟨τ, ⟨v, hv, rfl⟩, hx⟩)
      · exact .inl hx
      · exact .inr ⟨v, hv, by rwa [ih v hv k] at hx⟩
    · rintro (hx | ⟨v, hv, hx⟩)
      · exact .inl hx
      · exact .inr ⟨_, ⟨v, hv, rfl⟩, by rwa [ih v hv k]⟩
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _; simp only [Value.openLft]
  case var => intro _ _; simp only [Value.openLft]
  case tuple => intro _ ih k; simp only [Value.openLft, Value.tyvars]; exact hlist ih k
  case mutBorrow => intro _ _ _ ihp ihc k; simp only [Value.openLft, Value.tyvars, ihp, ihc]
  case shrBorrow => intro _ _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case mutLoan => intro _ _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case shrLoan => intro _ _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf k; simp only [Value.openLft, Value.tyvars, ihp, ihc, ihf]
  case resBorrow => intro _ _ _ _ ihp ihf k; simp only [Value.openLft, Value.tyvars, ihp, ihf]
  case box => intro _ ih k; simp only [Value.openLft, Value.tyvars, ih]
  case adt => intro _ _ _ ih k; simp only [Value.openLft, Value.tyvars]; exact hlist ih k
  case cons => intro _ _ _ _ _ ih k; simp only [Value.openLft, Value.tyvars]; exact hlist ih k
  case bot => intro _ _ _; simp only [Value.openLft, Value.tyvars]
  case fnPtr =>
    intro _ _ _ _ ihs ih k
    simp only [Value.openLft, Value.tyvars, ih, hlist ihs (k + 1)]
  case symbolic => intro _ _ _; simp only [Value.openLft]
  case ifThenElse => intro _ _ _ ih₀ ih₁ k; simp only [Value.openLft, Value.tyvars, ih₀, ih₁]

/-- The type variables of a `WellFormedL` type are bound by its context. -/
private theorem Value.WellFormedL.tyvars_sub {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ g : Value, g.WellFormedL D Δ → ∀ a ∈ g.tyvars, a ∈ Δ.names := by
  have hlist : ∀ {vs : List Value}, (∀ v ∈ vs, v.WellFormedL D Δ → ∀ a ∈ v.tyvars, a ∈ Δ.names) →
      (∀ v ∈ vs, v.WellFormedL D Δ) →
      ∀ a ∈ vs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅, a ∈ Δ.names := by
    intro vs ih hw x hx
    obtain (hx | ⟨v, hv, hx⟩) := foldl_union_mem.mp hx
    · simp at hx
    · exact ih v hv (hw v hv) x hx
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _ x hx; simp [Value.tyvars] at hx
  case var => intro a hw x hx; simp only [Value.tyvars, Finset.mem_singleton] at hx; subst hx; simpa using hw
  case tuple => intro _ ih hw; simpa only [Value.tyvars] using hlist ih (Value.WellFormedL.tuple_iff.mp hw)
  case mutBorrow =>
    intro _ _ _ ihp ihc hw x hx
    rw [Value.WellFormedL.mutBorrow_iff] at hw
    simp only [Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ihp hw.2.1 x hx
    · exact ihc hw.2.2 x hx
  case shrBorrow => intro _ _ ih hw; simpa only [Value.tyvars] using ih (Value.WellFormedL.shrBorrow_iff.mp hw)
  case mutLoan => intro _ _ ih hw; simpa only [Value.tyvars] using ih (Value.WellFormedL.mutLoan_iff.mp hw)
  case shrLoan => intro _ _ ih hw; simpa only [Value.tyvars] using ih (Value.WellFormedL.shrLoan_iff.mp hw)
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf hw x hx
    rw [Value.WellFormedL.resLoan_iff] at hw
    simp only [Value.tyvars, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact ihp hw.2.2.1 x hx
    · exact ihc hw.2.2.2.1 x hx
    · exact ihf hw.2.2.2.2 x hx
  case resBorrow =>
    intro _ _ _ _ ihp ihf hw x hx
    rw [Value.WellFormedL.resBorrow_iff] at hw
    simp only [Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ihp hw.2.1 x hx
    · exact ihf hw.2.2 x hx
  case box => intro _ ih hw; simpa only [Value.tyvars] using ih (Value.WellFormedL.box_iff.mp hw)
  case adt => intro _ _ _ ih hw; simpa only [Value.tyvars] using hlist ih (Value.WellFormedL.adt_iff.mp hw).2
  case cons => intro _ _ _ _ _ ih hw; simpa only [Value.tyvars] using hlist ih (Value.WellFormedL.cons_iff.mp hw).2.2
  case bot => intro _ _ _ x hx; simp [Value.tyvars] at hx
  case fnPtr =>
    intro n C gs g _ _ ihopen hw x hx
    obtain ⟨βs, -, -, hgs, hg⟩ := Value.WellFormedL.fnPtr_iff.mp hw
    obtain ⟨ihs, ih⟩ := ihopen 0 (βs.map some)
    simp only [Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain (hx | ⟨v, hv, hx⟩) := foldl_union_mem.mp hx
      · simp at hx
      · rw [← Value.tyvars_openLft (βs.map some) v 0] at hx
        exact ihs v hv (hgs v hv) x hx
    · rw [← Value.tyvars_openLft (βs.map some) g 0] at hx
      exact ih hg x hx
  case symbolic => intro _ _ _ x hx; simp [Value.tyvars] at hx
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁ hw x hx
    rw [Value.WellFormedL.ifThenElse_iff] at hw
    simp only [Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ih₀ hw.2.1 x hx
    · exact ih₁ hw.2.2 x hx

/-- The type-variable statement of `Value.tyvars_substDecl`, at a fixed value. -/
private def TyvarsSubstStmt (_D : DeclCtx) (U_d : TypeDecl) (g : Value) : Prop :=
  ∀ (βs : List (Option Lifetime)) (υs : List Value) (hlen : U_d.typeVars.length ≤ υs.length),
    (∀ a ∈ g.tyvars, a ∈ U_d.boundTyVarCtx.names) →
      ∀ x ∈ (g.substDecl U_d (βs.map LftVar.ofOpt) υs).tyvars,
        ∃ j, ∃ hj : j < U_d.typeVars.length,
          (U_d.typeVars[j]).name ∈ g.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars

private theorem TyvarsSubstStmt.list {D : DeclCtx} {U_d : TypeDecl} {gs : List Value}
    (ih : ∀ g ∈ gs, TyvarsSubstStmt D U_d g) (βs : List (Option Lifetime)) (υs : List Value)
    (hlen : U_d.typeVars.length ≤ υs.length)
    (hw : ∀ g ∈ gs, ∀ a ∈ g.tyvars, a ∈ U_d.boundTyVarCtx.names) :
    ∀ x ∈ (gs.map (Value.substDecl U_d (βs.map LftVar.ofOpt) υs)).foldl (fun acc τ => acc ∪ τ.tyvars) ∅,
      ∃ j, ∃ hj : j < U_d.typeVars.length,
        (U_d.typeVars[j]).name ∈ gs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅ ∧
          x ∈ (υs[j]'(by omega)).tyvars := by
  intro x hx
  obtain (hx | ⟨τ, hτ, hx⟩) := foldl_union_mem.mp hx
  · simp at hx
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hτ
    obtain ⟨j, hj, hn, hx⟩ := ih g hg βs υs hlen (hw g hg) x hx
    exact ⟨j, hj, foldl_union_mem.mpr (.inr ⟨g, hg, hn⟩), hx⟩

private theorem TyvarsSubstStmt.sub {U_d : TypeDecl} {g g' : Value}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hlen : U_d.typeVars.length ≤ υs.length) (hgg' : g.tyvars ⊆ g'.tyvars)
    (h : ∀ x ∈ (g.substDecl U_d (βs.map LftVar.ofOpt) υs).tyvars, ∃ j, ∃ hj : j < U_d.typeVars.length,
      (U_d.typeVars[j]).name ∈ g.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars) :
    ∀ x ∈ (g.substDecl U_d (βs.map LftVar.ofOpt) υs).tyvars, ∃ j, ∃ hj : j < U_d.typeVars.length,
      (U_d.typeVars[j]).name ∈ g'.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars := by
  intro x hx
  obtain ⟨j, hj, hn, hx⟩ := h x hx
  exact ⟨j, hj, hgg' hn, hx⟩

private theorem Value.tyvarsSubstStmt {D : DeclCtx} {U_d : TypeDecl} :
    ∀ g : Value, TyvarsSubstStmt D U_d g := by
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _ _ _ _ x hx; simp [Value.substDecl, Value.tyvars] at hx
  case var =>
    intro a _ υs hlen hw x hx
    obtain ⟨j, hj, hn, he⟩ := TypeDecl.tyArg_of_bound (D := D) (υs := υs) hlen
      (Value.WellFormedL.var_iff.mpr (hw a (by simp [Value.tyvars])))
    simp only [Value.substDecl, he] at hx
    exact ⟨j, hj, by simp [Value.tyvars, hn], hx⟩
  case tuple =>
    intro gs ih βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx ⊢
    exact TyvarsSubstStmt.list ih βs υs hlen (fun v hv y hy => hw y (Value.tyvars_tuple_sub hv hy)) x hx
  case mutBorrow =>
    intro α gp gc ihp ihc βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact TyvarsSubstStmt.sub hlen (by simp [Value.tyvars]) (ihp βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
    · exact TyvarsSubstStmt.sub hlen (by simp [Value.tyvars]) (ihc βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
  case shrBorrow =>
    intro α g ih βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact TyvarsSubstStmt.sub hlen (by simp [Value.tyvars])
      (ih βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
  case mutLoan =>
    intro α g ih βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact TyvarsSubstStmt.sub hlen (by simp [Value.tyvars])
      (ih βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
  case shrLoan =>
    intro α g ih βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact TyvarsSubstStmt.sub hlen (by simp [Value.tyvars])
      (ih βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
  case resLoan =>
    intro α gp gc β gf ihp ihc ihf βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact TyvarsSubstStmt.sub hlen (fun y hy => by simp [Value.tyvars, hy])
        (ihp βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
    · exact TyvarsSubstStmt.sub hlen (fun y hy => by simp [Value.tyvars, hy])
        (ihc βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
    · exact TyvarsSubstStmt.sub hlen (fun y hy => by simp [Value.tyvars, hy])
        (ihf βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
  case resBorrow =>
    intro α gp β gf ihp ihf βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact TyvarsSubstStmt.sub hlen (by simp [Value.tyvars]) (ihp βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
    · exact TyvarsSubstStmt.sub hlen (by simp [Value.tyvars]) (ihf βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
  case box =>
    intro g ih βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact TyvarsSubstStmt.sub hlen (by simp [Value.tyvars])
      (ih βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
  case adt =>
    intro U cs gs ih βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx ⊢
    exact TyvarsSubstStmt.list ih βs υs hlen (fun v hv y hy => hw y (Value.tyvars_adt_sub hv hy)) x hx
  case cons =>
    intro U n ts gs _ ih βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx ⊢
    exact TyvarsSubstStmt.list ih βs υs hlen (fun v hv y hy => hw y (Value.tyvars_cons_sub hv hy)) x hx
  case bot => intro _ _ _ _ _ _ x hx; simp [Value.substDecl, Value.tyvars] at hx
  case fnPtr =>
    intro n C gs g ihs ih βs υs hlen hw x hx
    have hlen' : U_d.typeVars.length ≤ (υs.map (Value.shiftLft 0)).length := by simpa using hlen
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union, LftVar.map_map_ofOpt_shift] at hx
    rcases hx with hx | hx
    · obtain ⟨j, hj, hn, hx⟩ := TyvarsSubstStmt.list ihs _ _ hlen'
        (fun v hv y hy => hw y (Value.tyvars_fnPtr_in_sub hv hy)) x hx
      rw [List.getElem_map, Value.tyvars_shiftLft] at hx
      exact ⟨j, hj, by simp only [Value.tyvars, Finset.mem_union]; exact .inl hn, hx⟩
    · obtain ⟨j, hj, hn, hx⟩ := ih _ _ hlen' (fun y hy => hw y (Value.tyvars_fnPtr_out_sub hy)) x hx
      rw [List.getElem_map, Value.tyvars_shiftLft] at hx
      exact ⟨j, hj, by simp only [Value.tyvars, Finset.mem_union]; exact .inr hn, hx⟩
  case symbolic => intro _ _ _ _ _ _ x hx; simp [Value.substDecl, Value.tyvars] at hx
  case ifThenElse =>
    intro s g₀ g₁ ih₀ ih₁ βs υs hlen hw x hx
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact TyvarsSubstStmt.sub hlen (by simp [Value.tyvars]) (ih₀ βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx
    · exact TyvarsSubstStmt.sub hlen (by simp [Value.tyvars]) (ih₁ βs υs hlen (fun y hy => hw y (by simp [Value.tyvars, hy]))) x hx

/-- Every type variable of an instantiated declared type is a type variable of
    the argument at a binder used by the declared type. -/
theorem Value.tyvars_substDecl {D : DeclCtx} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hlen : U_d.typeVars.length ≤ υs.length) :
    ∀ g : Value, g.WellFormedL D U_d.boundTyVarCtx →
      ∀ x ∈ (g.substDecl U_d (βs.map LftVar.ofOpt) υs).tyvars,
        ∃ j, ∃ hj : j < U_d.typeVars.length,
          (U_d.typeVars[j]).name ∈ g.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars :=
  fun g hw => Value.tyvarsSubstStmt (D := D) g βs υs hlen (Value.WellFormedL.tyvars_sub g hw)

/-- An instantiated field of an ADT walked by the regular transport. -/
theorem WfDeclTyG.fieldType (hD : D.WellFormed) {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value} (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTyG D G p T_d (.adt U (βs.map LftVar.ofOpt) υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfDeclTyG D G p T_d ((U_d.fieldTypes n βs υs)[k]) := by
  refine ⟨WfDeclTy.fieldType_false hD hd hadt.ty hk, fun j hj hm => hadt.guard j hj ?_⟩
  obtain ⟨⟨U_d', hd', -, hlτ⟩, -⟩ := Value.WellFormed.adt_iff.mp hadt.ty.wf
  obtain rfl := hd.unique hd'
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  have hn : n < U_d.constructors.length := TypeDecl.lt_of_fieldTypes hk
  have hwf := hD.ctor_wellFormed hd n (List.getElem_mem hk)
  simp only [TypeDecl.fieldTypes, List.getElem_map] at hm
  obtain ⟨i, hi, -, hx⟩ := Value.tyvars_substDecl (βs := βs) (υs := υs) (by omega) _ hwf.toLayoutBound.toL _ hm
  exact Value.tyvars_adt_sub (List.getElem_mem (by omega)) hx

theorem WfDeclTyS.box_inv {g : Value} (h : WfDeclTyS D G p T_d (.box g)) :
    WfDeclTyS D G p T_d g :=
  ⟨h.ty.box_inv, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩

theorem WfDeclTyS.tuple_inv {gs : List Value} (h : WfDeclTyS D G p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfDeclTyS D G p T_d gs[i] := fun i hi =>
  ⟨h.ty.tuple_inv i hi,
    guard_sub (X := Value.tyvars) (Value.tyvars_tuple_sub (List.getElem_mem hi)) h.guard⟩

theorem WfDeclTyS.mutBorrow_inv {α : Option LftVar} {gp gc : Value}
    (h : WfDeclTyS D G p T_d (.mutBorrow α gp gc)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyS D G p T_d gc := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.mutBorrow_inv
  exact ⟨i, hi, hα, hle, ⟨hg, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyS.mutBorrow_inv_promise {α : Option LftVar} {gp gc : Value}
    (h : WfDeclTyS D G p T_d (.mutBorrow α gp gc)) : WfDeclTyS D G p.reverse T_d gp :=
  ⟨h.ty.mutBorrow_inv_promise, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩

theorem WfDeclTyS.shrBorrow_inv {α : Option LftVar} {g : Value}
    (h : WfDeclTyS D G p T_d (.shrBorrow α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyS D G p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.shrBorrow_inv
  exact ⟨i, hi, hα, hle, ⟨hg, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyS.mutLoan_inv {α : Option LftVar} {g : Value}
    (h : WfDeclTyS D G p T_d (.mutLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyS D G p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.mutLoan_inv
  exact ⟨i, hi, hα, hle, ⟨hg, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyS.shrLoan_inv {α : Option LftVar} {g : Value}
    (h : WfDeclTyS D G p T_d (.shrLoan α g)) : WfDeclTyS D G p T_d g :=
  ⟨h.ty.shrLoan_inv, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩

theorem WfDeclTyS.resLoan_inv {α β : Option LftVar} {gp gc gf : Value}
    (h : WfDeclTyS D G p T_d (.resLoan α gp gc β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ β = some (T_d.lifetimes[j]).name ∧
      p ≤ (T_d.lifetimes[i]).variance ∧ p.reverse ≤ (T_d.lifetimes[j]).variance ∧
      gp.WellFormed D T_d.tyVarCtx ∧
      WfDeclTyS D G p T_d gc ∧ WfDeclTyS D G p T_d gf := by
  obtain ⟨hv, hw, hne, hsc, hocs⟩ := h.ty
  rw [Value.WellFormed.resLoan_iff] at hw
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2.2.1
  obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2.2.2
  rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt] at hv
  cases hv with
  | resLoan he hℓ hℓ' _ hc hf =>
      injection he with hα hpe hce hβ hfe
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hβ hpe hce hfe
      obtain ⟨i, hi, hαi, hαle⟩ := hℓ.binder_of_ofOpt hne.1
        (fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
      obtain ⟨j, hj, hβj, hβle⟩ := hℓ'.binder_of_ofOpt hne.2.1
        (fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
      exact ⟨i, hi, j, hj, hαi, hβj, hαle, hβle, hw.2.2.1,
        ⟨⟨hc, hw.2.2.2.1, hne.2.2.2.1,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
          hocs.child (by simp [Value.outermostChildren])⟩,
          guard_sub (X := Value.tyvars) (fun y hy => by simp [Value.tyvars, hy]) h.guard⟩, ⟨⟨hf, hw.2.2.2.2.1, hne.2.2.2.2,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
          hocs.child (by simp [Value.outermostChildren])⟩,
          guard_sub (X := Value.tyvars) (fun y hy => by simp [Value.tyvars, hy]) h.guard⟩⟩
  | _ => simp only [reduceCtorEq] at *

theorem WfDeclTyS.resBorrow_inv {α β : Option LftVar} {gp gf : Value}
    (h : WfDeclTyS D G p T_d (.resBorrow α gp β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ β = some (T_d.lifetimes[j]).name ∧
      p.reverse ≤ (T_d.lifetimes[i]).variance ∧ p ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTyS D G p T_d gp ∧ WfDeclTyS D G p.reverse T_d gf := by
  obtain ⟨hv, hw, hne, hsc, hocs⟩ := h.ty
  rw [Value.WellFormed.resBorrow_iff] at hw
  simp only [Value.noEmptyLifetime] at hne
  obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.1
  obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hw.2.2.2.2
  rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt] at hv
  cases hv with
  | resBorrow he hℓ hℓ' hp hf =>
      injection he with hα hpe hβ hfe
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hβ hpe hfe
      obtain ⟨i, hi, hαi, hαle⟩ := hℓ.binder_of_ofOpt hne.1
        (fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
      obtain ⟨j, hj, hβj, hβle⟩ := hℓ'.binder_of_ofOpt hne.2.1
        (fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union]; tauto))
      exact ⟨i, hi, j, hj, hαi, hβj, hαle, hβle, ⟨⟨hp, hw.2.1, hne.2.2.1,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
          hocs.child (by simp [Value.outermostChildren])⟩,
          guard_sub (X := Value.tyvars) (fun y hy => by simp [Value.tyvars, hy]) h.guard⟩,
        ⟨⟨hf, hw.2.2.1, hne.2.2.2,
          fun x hx => hsc x (by simp only [Value.allLifetimes, Finset.mem_union] at hx ⊢; tauto),
          hocs.child (by simp [Value.outermostChildren])⟩,
          guard_sub (X := Value.tyvars) (fun y hy => by simp [Value.tyvars, hy]) h.guard⟩⟩
  | _ => simp only [reduceCtorEq] at *

theorem WfDeclTyS.cons_inv {U : String} {n : Nat} {gs ws : List Value}
    (h : WfDeclTyS D G p T_d (.cons U n gs ws)) :
    (∀ g ∈ gs, g.WellFormedLayout D T_d.tyVarCtx) ∧
      ∀ k (hk : k < ws.length), WfDeclTyS D G p T_d ws[k] := by
  obtain ⟨hargs, hws⟩ := h.ty.cons_inv
  exact ⟨hargs, fun k hk => ⟨hws k hk, guard_sub (X := Value.tyvars)
    (Value.tyvars_cons_sub (List.getElem_mem hk)) h.guard⟩⟩

theorem WfDeclTyS.adt_inv {U : String} {U_d : TypeDecl}
    {cs : List (Option LftVar)} {gs : List Value} (hd : D.HasTypeDecl U U_d)
    (h : WfDeclTyS D G p T_d (.adt U cs gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose (U_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length), WfDeclTyS D G (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := h.ty.adt_inv hd
  exact ⟨hlα, hcl, hlτ, fun j hj => ⟨hgl j hj, guard_sub (X := Value.tyvars)
    (Value.tyvars_adt_sub (List.getElem_mem hj)) h.guard⟩⟩

/-- An instantiated field of an ADT walked by the shared transport. -/
theorem WfDeclTyS.fieldType (hD : D.WellFormed) {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value} (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTyS D G p T_d (.adt U (βs.map LftVar.ofOpt) υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfDeclTyS D G p T_d ((U_d.fieldTypes n βs υs)[k]) := by
  refine ⟨WfDeclTy.fieldType hD hd hadt.ty hk, fun j hj hm => hadt.guard j hj ?_⟩
  obtain ⟨⟨U_d', hd', -, hlτ⟩, -⟩ := Value.WellFormed.adt_iff.mp hadt.ty.wf
  obtain rfl := hd.unique hd'
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  have hn : n < U_d.constructors.length := TypeDecl.lt_of_fieldTypes hk
  have hwf := hD.ctor_wellFormed hd n (List.getElem_mem hk)
  simp only [TypeDecl.fieldTypes, List.getElem_map] at hm
  obtain ⟨i, hi, -, hx⟩ := Value.tyvars_substDecl (βs := βs) (υs := υs) (by omega) _ hwf.toLayoutBound.toL _ hm
  exact Value.tyvars_adt_sub (List.getElem_mem (by omega)) hx

/-- A shared walk at a weaker guard. -/
theorem WfDeclTyS.mono {G' : Nat → Bool} {f : Value} (h : WfDeclTyS D G p T_d f)
    (hG : ∀ j, j < T_d.typeVars.length → G j = true → G' j = true) :
    WfDeclTyS D G' p T_d f :=
  ⟨h.ty, fun j hj hm => hG j hj (h.guard j hj hm)⟩

end Inv

/-! ### Building a header from positional premises -/

/-- A header from positional height certificates, below a height at which every
    certificate composes: the comparisons are supplied at the argument positions and
    lifted to binder positions (the arities agree). -/
theorem SubstHdrD.ofPositionalH {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {G SG : Nat → Bool}
    (hndl : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ (τs'[j]'(hlenτ ▸ hj)).Callable D Δ)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ)
    (hgsg : ∀ j, j < T_d.typeVars.length → G j = true → SG j = true)
    {n : Nat} (ihS : ∀ m < n, DTFHComposableS D Δ m)
    (ihR : (∃ j, j < T_d.typeVars.length ∧ G j = true) → ∀ m < n, DTFHComposableR D Δ m)
    (htyV : ∀ j (hj : j < τs.length), G j = true → ∃ k < n,
      SubtypeVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj)))
    (hstyV : ∀ j (hj : j < τs.length), SG j = true → ∃ k < n,
      SharedVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) :
    SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG := by
  have hin : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      tyDDTF T_d τs j hj = τs[j] ∧ tyDDTF T_d τs' j hj = τs'[j]'(by omega) := by
    intro j hj hlt
    constructor
    · simp only [tyDDTF, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp only [tyDDTF, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
  have hvar : ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).variance = T_d.tyVarVariance j :=
    fun j hj => (TypeDecl.tyVarVariance_getElem hj).symm
  refine ⟨SubstWfOkC.of_positional hndt hwf hlenτ hcall hargs hargs',
    TypeDecl.lftArg_bridge hndl hlenα hα, hgsg, n, ihS, fun j hj hG => ⟨ihR ⟨j, hj, hG⟩, ?_⟩,
    fun j hj hSG => ?_⟩
  · have hlt : j < τs.length := hwf.len ▸ hj
    rw [(hin j hj hlt).1, (hin j hj hlt).2, hvar j hj]
    exact htyV j hlt hG
  · have hlt : j < τs.length := hwf.len ▸ hj
    rw [(hin j hj hlt).1, (hin j hj hlt).2, hvar j hj]
    exact hstyV j hlt hSG

/-! ### Moving a header under a binder -/

/-- Weakenings except on sets compose. -/
theorem Ctx.LeExcept.comp {Z₁ Z₂ : Finset Lifetime} {Γ Γ₁ Γ₂ : LftCtx}
    (h₁ : Ctx.LeExcept Z₁ Γ Γ₁) (h₂ : Ctx.LeExcept Z₂ Γ₁ Γ₂) (hZ₂ : ∀ z ∈ Z₂, z ∉ Γ.live) :
    Ctx.LeExcept (Z₁ ∪ Z₂) Γ Γ₂ := by
  refine ⟨fun c hc => h₂.lftLe (h₁.1 c hc) ?_, fun x hx hl => h₂.lftDead
    (h₁.2 x (fun h => hx (Finset.mem_union_left _ h)) hl) ?_⟩
  · intro z hz he
    cases he
    exact hZ₂ _ hz (Γ.liveValid c hc).1
  · intro z hz he
    cases he
    exact hx (Finset.mem_union_right _ hz)

/-- The lifetimes of an instantiated type argument are lifetimes of an argument. -/
theorem TypeDecl.tyArg_getD_avoid {T_d : TypeDecl} {ρs : List Value} {Z : Finset Lifetime}
    (h : ∀ z ∈ Z, ∀ v ∈ ρs, z ∉ v.allLifetimes) (a : String) :
    ∀ z ∈ Z, z ∉ ((T_d.tyArg ρs a).getD (.var a)).allLifetimes := by
  intro z hz
  cases hta : T_d.tyArg ρs a with
  | none => simp [Value.allLifetimes]
  | some v => simpa using h z hz v (TypeDecl.tyArg_some_mem hta)

section HdrLives

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {G SG : Nat → Bool}

/-- **A header under a binder**: the header of `T_d` in `Γ` is a header of the
    declaration extended with fresh lifetimes `γ⃗` (sent to themselves), in `Γ`
    where `γ⃗` are made live. -/
theorem SubstHdrD.addLives (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {γs : List Lifetime}
    (hγΓ : ∀ γ ∈ γs, γ ∉ Γ.live) (hγT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes)
    (hγα : ∀ γ ∈ γs, some γ ∉ αs) (hγα' : ∀ γ ∈ γs, some γ ∉ αs')
    (hγτ : ∀ γ ∈ γs, ∀ v ∈ τs, γ ∉ v.allLifetimes)
    (hγτ' : ∀ γ ∈ γs, ∀ v ∈ τs', γ ∉ v.allLifetimes) :
    SubstHdrD D Δ (Γ.addLives γs) (T_d.extendLfts γs) (T_d.extendArgsOpt αs γs)
      (T_d.extendArgsOpt αs' γs) τs τs' G SG := by
  have hle : Ctx.LeExcept γs.toFinset Γ (Γ.addLives γs) := Ctx.LeExcept.extend_self Γ []
  have hZ : ∀ z ∈ γs.toFinset, z ∉ Γ.live := fun z hz => hγΓ z (List.mem_toFinset.mp hz)
  have hτZ : ∀ z ∈ γs.toFinset, ∀ v ∈ τs, z ∉ v.allLifetimes :=
    fun z hz => hγτ z (List.mem_toFinset.mp hz)
  have hτZ' : ∀ z ∈ γs.toFinset, ∀ v ∈ τs', z ∉ v.allLifetimes :=
    fun z hz => hγτ' z (List.mem_toFinset.mp hz)
  obtain ⟨n, ih, hreg, hsh⟩ := hdr.raw
  refine ⟨⟨⟨hdr.wf.decls, hdr.wf.len, hdr.wf.len', hdr.wf.args, hdr.wf.args', hdr.wf.shape,
      hdr.wf.closed, hdr.wf.closed'⟩, hdr.wf.callable, hdr.wf.callable', hdr.wf.argsWF,
      hdr.wf.argsWF'⟩, ?_, hdr.gsg, n, ih, fun j hj hG => ?_, fun j hj hSG => ?_⟩
  · intro l hl
    by_cases hl₀ : l < T_d.lifetimes.length
    · have hget : (T_d.extendLfts γs).lifetimes[l] = T_d.lifetimes[l] := by
        simp only [TypeDecl.extendLfts, List.getElem_append_left hl₀]
      have hb : (T_d.lifetimes[l]).name ∈ T_d.boundLifetimes := by
        simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
        exact ⟨_, List.getElem_mem hl₀, rfl⟩
      rw [hget, TypeDecl.lftArg_extendArgsOpt, TypeDecl.lftArg_extendArgsOpt, if_pos hb,
        if_pos hb]
      refine LftComp.leExcept hle (hdr.lft l hl₀) ?_ ?_
      · intro z hz heq
        exact hγα z (List.mem_toFinset.mp hz) (TypeDecl.lftArg_some_mem heq)
      · intro z hz heq
        exact hγα' z (List.mem_toFinset.mp hz) (TypeDecl.lftArg_some_mem heq)
    · have hl' : l < T_d.lifetimes.length + γs.length := by
        simpa [TypeDecl.extendLfts] using hl
      have hj : l - T_d.lifetimes.length < γs.length := by omega
      have hget : (T_d.extendLfts γs).lifetimes[l] =
          ⟨γs[l - T_d.lifetimes.length], .invariant⟩ := by
        simp only [TypeDecl.extendLfts,
          List.getElem_append_right (Nat.le_of_not_lt hl₀), List.getElem_map]
      have hmem := List.getElem_mem hj
      rw [hget, TypeDecl.lftArg_extendArgsOpt, TypeDecl.lftArg_extendArgsOpt]
      simp only [if_neg (hγT _ hmem), if_pos hmem]
      exact LftComp.refl_self
  · obtain ⟨ihR, k, hk, h⟩ := hreg j hj hG
    exact ⟨ihR, k, hk, h.transportX hle hZ (TypeDecl.tyArg_getD_avoid hτZ _)
      (TypeDecl.tyArg_getD_avoid hτZ' _)⟩
  · obtain ⟨k, hk, h⟩ := hsh j hj hSG
    exact ⟨k, hk, h.transportX hle hZ (TypeDecl.tyArg_getD_avoid hτZ _)
      (TypeDecl.tyArg_getD_avoid hτZ' _)⟩

end HdrLives

/-! ### Moving a header along `replace_dead` -/

theorem TypeDecl.extendLfts_nil_eq (U : TypeDecl) : U.extendLfts [] = U := by
  cases U
  simp [TypeDecl.extendLfts]

/-- Instantiating at mapped arguments maps the instantiated type argument. -/
theorem tyDDTF_map (T_d : TypeDecl) (τs : List Value) (g : Option Lifetime → Option Lifetime)
    (j : Nat) (hj : j < T_d.typeVars.length) :
    tyDDTF T_d (τs.map (Value.mapOptLifetimes g)) j hj = (tyDDTF T_d τs j hj).mapOptLifetimes g := by
  simp only [tyDDTF, TypeDecl.tyArg_map_ext, Option.getD_map_mapOpt]

/-- The lifetime argument of a bound lifetime at the replaced arguments. -/
theorem TypeDecl.lftArg_replArgs_nil {T_d : TypeDecl} (g : Option Lifetime → Option Lifetime)
    (αs : List (Option Lifetime)) {x : Lifetime} (hx : x ∈ T_d.boundLifetimes) :
    T_d.lftArg (T_d.replArgs [] g αs) x = g (T_d.lftArg αs x) := by
  have h := TypeDecl.lftArg_replArgs (T_d := T_d) (ηs := []) g αs (Or.inl hx)
  rwa [TypeDecl.extendLfts_nil_eq] at h

section HdrRepl

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {G SG : Nat → Bool}

/-- **A header along `replace_dead`.** For `Γ'` weakening `Γ` and `γ` fresh, the header
    in `Γ` gives one in `Γ'.freshBelow γ` between the arguments mapped by
    `replace_dead(Γ', γ, ·)`, at the binders of `callable` type variables (whose
    arguments are `callable`, so their certificates map, at the same height:
    `SubtypeVDTFH.replaceDead`). -/
theorem SubstHdrD.repl (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G SG) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {γ : Lifetime} (hγ : γ ∉ Γ'.lifetimes)
    (hγs : ∀ v ∈ τs, γ ∉ v.allLifetimes) (hγs' : ∀ v ∈ τs', γ ∉ v.allLifetimes)
    {G' SG' : Nat → Bool}
    (hG' : ∀ j (hj : j < T_d.typeVars.length), G' j = true →
      G j = true ∧ TyVarCallable T_d.tyVarCtx (T_d.typeVars[j]).name)
    (hSG' : ∀ j (hj : j < T_d.typeVars.length), SG' j = true →
      SG j = true ∧ TyVarCallable T_d.tyVarCtx (T_d.typeVars[j]).name)
    (hgsg : ∀ j, j < T_d.typeVars.length → G' j = true → SG' j = true) :
    SubstHdrD D Δ (Γ'.freshBelow γ) T_d (T_d.replArgs [] (Γ'.substDead γ) αs)
      (T_d.replArgs [] (Γ'.substDead γ) αs')
      (τs.map (Value.mapOptLifetimes (Γ'.substDead γ)))
      (τs'.map (Value.mapOptLifetimes (Γ'.substDead γ))) G' SG' := by
  have hwf := hdr.wf.mapOpt (Γ'.substDead γ) []
  rw [TypeDecl.extendLfts_nil_eq] at hwf
  obtain ⟨n, ih, hreg, hsh⟩ := hdr.raw
  have hfr : ∀ j (hj : j < T_d.typeVars.length),
      γ ∉ Γ'.lifetimes ∪ (tyDDTF T_d τs j hj).allLifetimes ∪
        (tyDDTF T_d τs' j hj).allLifetimes := fun j hj =>
    fresh_join hγ (hγs _ (hdr.tyDDTF_mem j hj).1) (hγs' _ (hdr.tyDDTF_mem j hj).2)
  refine ⟨hwf, fun l hl => ?_, hgsg, n, ih, fun j hj hG => ?_, fun j hj hSG => ?_⟩
  · have hb : (T_d.lifetimes[l]).name ∈ T_d.boundLifetimes := by
      simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
      exact ⟨_, List.getElem_mem hl, rfl⟩
    rw [TypeDecl.lftArg_replArgs_nil _ _ hb, TypeDecl.lftArg_replArgs_nil _ _ hb]
    exact LftComp.replaceDead ((hdr.lft l hl).mono hΓ) γ
  · obtain ⟨hGj, hcj⟩ := hG' j hj hG
    obtain ⟨ihR, k, hk, h⟩ := hreg j hj hGj
    rw [tyDDTF_map, tyDDTF_map]
    exact ⟨ihR, k, hk, SubtypeVDTFH.replaceDead hdr.wf.decls (h.transport (Nat.le_refl _) hΓ)
      (hfr j hj) (hdr.wf.callable _ hcj) (hdr.wf.callable' _ hcj)
      (hdr.wf.argsWF _ (hdr.tyDDTF_mem j hj).1) (hdr.wf.argsWF' _ (hdr.tyDDTF_mem j hj).2)⟩
  · obtain ⟨hSGj, hcj⟩ := hSG' j hj hSG
    obtain ⟨k, hk, h⟩ := hsh j hj hSGj
    rw [tyDDTF_map, tyDDTF_map]
    exact ⟨k, hk, SharedVDTFH.replaceDead hdr.wf.decls (h.transport (Nat.le_refl _) hΓ)
      (hfr j hj) (hdr.wf.callable _ hcj) (hdr.wf.callable' _ hcj)
      (hdr.wf.argsWF _ (hdr.tyDDTF_mem j hj).1) (hdr.wf.argsWF' _ (hdr.tyDDTF_mem j hj).2)⟩

end HdrRepl

end BorrowCheck.BC

end
