/-
  BorrowCheck.BC.Proofs.ExtFieldTypes — variance soundness for extended subtyping.

  `TypeDecl.fieldTypes_extSubtype`: in `ext(Γ)` and a shared mode, the field types of a
  constructor are monotone in the lifetime and type arguments compared as by ExtSubtype-Adt
  (lifetimes at their declared variance, type arguments by extended subtyping at
  `adt_mode(T_d, j, shared-strict)` and their declared variance), the existential lifetimes
  being instantiated with the same lifetimes on both sides. The extended counterpart of
  `TypeDecl.fieldTypes_sharedSubtype` / `TypeDecl.fieldTypes_subtype_exists`.

  The proof is an induction on the variance derivation of the declared field type. The
  type variables compared in the `fnptr` mode (function pointers, `Callable` arguments of
  nested ADTs) are handled by the plain variance soundness `WfVariance.substDeclM`, since
  extended subtyping in `fnptr` mode in `ext(Γ)` is plain subtyping
  (`ExtSubtype.fnptr_toPlain`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtModeChange

@[expose] public section

namespace BorrowCheck.BC

/-! ### Variance-indexed extended subtyping -/

namespace ExtSubtypeV

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : ExtSubtypeMode}

/-- Variance-indexed extended subtyping from both directions. -/
theorem of_both' {τ τ' : Value} (h₁ : ExtSubtype D Δ Γ ∅ m τ τ') (h₂ : ExtSubtype D Δ Γ ∅ m τ' τ) :
    ∀ p : Variance, ExtSubtypeV D Δ Γ m p τ τ'
  | .covariant => .covariant h₁
  | .contravariant => .contravariant h₂
  | .invariant => .invariant h₁ h₂

theorem cov {a b : Value} (h : ExtSubtypeV D Δ Γ m .covariant a b) :
    ExtSubtype D Δ Γ ∅ m a b := by
  cases h with | covariant h => exact h

theorem contra {a b : Value} (h : ExtSubtypeV D Δ Γ m .contravariant a b) :
    ExtSubtype D Δ Γ ∅ m b a := by
  cases h with | contravariant h => exact h

theorem inv {a b : Value} (h : ExtSubtypeV D Δ Γ m .invariant a b) :
    ExtSubtype D Δ Γ ∅ m a b ∧ ExtSubtype D Δ Γ ∅ m b a := by
  cases h with | invariant h₀ h₁ => exact ⟨h₀, h₁⟩

/-- A variance-indexed comparison at an invariance-above variance. -/
theorem of_le {p q : Variance} {τ τ' : Value} (hpq : p ≤ q) (h : ExtSubtypeV D Δ Γ m q τ τ') :
    ExtSubtypeV D Δ Γ m p τ τ' := by
  rcases Variance.le_elim hpq with rfl | rfl
  · cases h with
    | invariant h₀ h₁ => exact ExtSubtypeV.of_both' h₀ h₁ p
  · exact h

theorem of_reverse {p : Variance} {τ τ' : Value} (h : ExtSubtypeV D Δ Γ m p.reverse τ τ') :
    ExtSubtypeV D Δ Γ m p τ' τ := by
  cases p with
  | covariant => cases h with | contravariant h₀ => exact .covariant h₀
  | contravariant => cases h with | covariant h₀ => exact .contravariant h₀
  | invariant => cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

/-- A variance-indexed comparison transported along a mode change of its derivations. -/
theorem map {m' : ExtSubtypeMode} {p : Variance} {τ τ' : Value}
    (f : ∀ {a b : Value}, ExtSubtype D Δ Γ ∅ m a b → ExtSubtype D Δ Γ ∅ m' a b)
    (h : ExtSubtypeV D Δ Γ m p τ τ') : ExtSubtypeV D Δ Γ m' p τ τ' := by
  cases h with
  | covariant h => exact .covariant (f h)
  | contravariant h => exact .contravariant (f h)
  | invariant h₀ h₁ => exact .invariant (f h₀) (f h₁)

theorem refl_ext {Γ₀ : LftCtx} {p : Variance} (τ : Value) :
    ExtSubtypeV D Δ (.ext Γ₀) m p τ τ :=
  ExtSubtypeV.of_both' (ExtSubtype.refl_ext τ) (ExtSubtype.refl_ext τ) p

end ExtSubtypeV

/-- Variance-indexed extended subtyping in `fnptr` mode in `ext(Γ)` is plain. -/
theorem ExtSubtypeV.fnptr_toPlain {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : ExtSubtypeV D Δ (.ext Γ) .fnptr p τ τ') :
    SubtypeMV D Δ Γ .fnptr p τ τ' := by
  have hP : (ExtLftCtx.ext Γ).Plain := ⟨rfl, rfl⟩
  cases h with
  | covariant h => exact .covariant (h.fnptr_toPlain hP rfl)
  | contravariant h => exact .contravariant (h.fnptr_toPlain hP rfl)
  | invariant h₀ h₁ => exact .invariant (h₀.fnptr_toPlain hP rfl) (h₁.fnptr_toPlain hP rfl)

/-- Plain variance-indexed subtyping is extended subtyping in `ext(Γ)`. -/
theorem SubtypeMV.toExtV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Value} (h : SubtypeMV D Δ Γ m p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) m.toExt p τ τ' := by
  cases h with
  | covariant h => exact .covariant (SubtypeM.toExt h)
  | contravariant h => exact .contravariant (SubtypeM.toExt h)
  | invariant h₀ h₁ => exact .invariant (SubtypeM.toExt h₀) (SubtypeM.toExt h₁)

/-- A plain comparison in `fnptr` mode is an extended one in every shared mode of `ext(Γ)`. -/
theorem SubtypeMV.fnptr_toExtShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : ExtSubtypeMode} (hm : m.IsShared) {p : Variance} {τ τ' : Value}
    (h : SubtypeMV D Δ Γ .fnptr p τ τ') : ExtSubtypeV D Δ (.ext Γ) m p τ τ' :=
  ((h.mode_mono (m := .shared) trivial).toExtV).map
    (fun hab => ExtSubtype.strict_to_shared hm hab)

/-- An ExtSubtype-Adt argument premise at `adt_mode(T_d, j, shared-strict)`, read in a
    shared mode. -/
theorem ExtSubtypeV.of_extAdtMode {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : ExtSubtypeMode} (hm : m.IsShared) {T_d : TypeDecl} {j : Nat} {p : Variance}
    {τ τ' : Value} (h : ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .sharedStrict) p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) m p τ τ' := by
  unfold TypeDecl.extAdtMode at h
  by_cases hc : T_d.callable[j]? = some true
  case pos =>
    rw [if_pos hc] at h
    exact h.fnptr_toPlain.fnptr_toExtShared hm
  case neg =>
    rw [if_neg hc] at h
    exact h.map (fun hab => ExtSubtype.strict_to_shared hm hab)

/-! ### Congruences in `ext(Γ)`, in a shared mode -/

section Congruences

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : ExtSubtypeMode}

private theorem nf (α : Option Lifetime) : (ExtLftCtx.ext Γ).NotForbidden α :=
  ExtLftCtx.notForbidden_ext Γ α

private theorem nF (τ : Value) : (ExtLftCtx.ext Γ).NoForbidden τ :=
  ExtLftCtx.noForbidden_ext Γ τ

private theorem toStrict (hm : m.IsShared) {Γ' : ExtLftCtx} {Α Α' : LftSet} {a b : Value}
    (h : ExtSubtype D Δ Γ' Α .sharedStrict a b) : ExtSubtype D Δ Γ' Α' m.strict a b := by
  rw [hm.strict_eq]
  exact ExtSubtype.shared_change_alpha (Or.inl rfl) h Α'

private theorem mbE (hm : m.IsShared) {α β : Option Lifetime} {p p' c c' : Value}
    (hge : LftGe Γ α β) (hp : ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict p' p)
    (hc : ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict c c') :
    ExtSubtype D Δ (.ext Γ) ∅ m (.mutBorrow α p c) (.mutBorrow β p' c') := by
  refine .mutBorrow rfl rfl hge ⟨nf _, nf _⟩ ?_ (toStrict hm hc)
  rw [ExtLftCtx.seal_ext]
  exact toStrict hm hp

private theorem sbE (hm : m.IsShared) {α β : Option Lifetime} {c c' : Value}
    (hge : LftGe Γ α β) (hc : ExtSubtype D Δ (.ext Γ) ∅ (.sharedExists β) c c') :
    ExtSubtype D Δ (.ext Γ) ∅ m (.shrBorrow α c) (.shrBorrow β c') := by
  refine .shrBorrow rfl rfl hge ⟨nf _, nf _⟩ ?_
  rw [ExtLftCtx.seal_ext, hm.share_eq]
  exact hc

private theorem mlE (hm : m.IsShared) {α β : Option Lifetime} {c c' : Value}
    (hle : LftLe Γ α β) (hc : ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict c c') :
    ExtSubtype D Δ (.ext Γ) ∅ m (.mutLoan α c) (.mutLoan β c') := by
  refine .mutLoan rfl rfl hle ⟨nf _, nf _⟩ ?_
  rw [ExtLftCtx.seal_ext]
  exact toStrict hm hc

private theorem slE (hm : m.IsShared) {α β : Option Lifetime} {c c' : Value}
    (hle : LftLe Γ α β) (hc : ExtSubtype D Δ (.ext Γ) ∅ m c c') :
    ExtSubtype D Δ (.ext Γ) ∅ m (.shrLoan α c) (.shrLoan β c') := by
  refine .shrLoan rfl rfl hle ⟨nf _, nf _⟩ ?_
  rw [ExtLftCtx.restrict_ext]
  exact ExtSubtype.shared_change_alpha hm hc _

private theorem rbE (hm : m.IsShared) {α α' β β' : Option Lifetime} {p p' f f' : Value}
    (hα : LftLe Γ α α') (hβ : LftGe Γ β β')
    (hp : ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict p p')
    (hf : ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict f' f) :
    ExtSubtype D Δ (.ext Γ) ∅ m (.resBorrow α p β f) (.resBorrow α' p' β' f') := by
  refine .resBorrow rfl rfl hα hβ ⟨nf _, nf _, nf _, nf _⟩ ?_ ?_
  · rw [ExtLftCtx.seal_ext]
    exact toStrict hm hp
  · rw [ExtLftCtx.seal_ext]
    exact toStrict hm hf

private theorem rlE (hm : m.IsShared) {α α' β β' : Option Lifetime} {p p' c c' f f' : Value}
    (hα : LftGe Γ α α') (hβ : LftLe Γ β β')
    (hp : ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict p' p)
    (hc : ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict c c')
    (hf : ExtSubtype D Δ (.ext Γ) ∅ .sharedStrict f f') :
    ExtSubtype D Δ (.ext Γ) ∅ m (.resLoan α p c β f) (.resLoan α' p' c' β' f') := by
  refine .resLoan rfl rfl hα hβ ⟨nf _, nf _, nf _, nf _⟩ ?_ (toStrict hm hc) ?_
  · rw [ExtLftCtx.seal_ext]
    exact toStrict hm hp
  · rw [ExtLftCtx.seal_ext]
    exact toStrict hm hf

private theorem tupleE {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), ExtSubtype D Δ (.ext Γ) ∅ m τs[i] τs'[i]) :
    ExtSubtype D Δ (.ext Γ) ∅ m (.tuple τs) (.tuple τs') :=
  .tuple rfl rfl hlen (ExtLftCtx.split_replicate rfl τs.length) (by simp)
    fun i hi => by
      rw [List.getElem_replicate]
      exact h i hi

private theorem consE {U : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length) (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), ExtSubtype D Δ (.ext Γ) ∅ m υs[k] υs'[k]) :
    ExtSubtype D Δ (.ext Γ) ∅ m (.cons U n τs υs) (.cons U n τs' υs') :=
  .cons rfl rfl hlenτ hτ hlen (ExtLftCtx.split_replicate rfl υs.length) (by simp)
    fun k hk => by
      rw [List.getElem_replicate]
      exact h k hk

private theorem tupleV {p : Variance} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), ExtSubtypeV D Δ (.ext Γ) m p τs[i] τs'[i]) :
    ExtSubtypeV D Δ (.ext Γ) m p (.tuple τs) (.tuple τs') := by
  cases p with
  | covariant => exact .covariant (tupleE hlen fun i hi => (h i hi).cov)
  | contravariant =>
      exact .contravariant (tupleE hlen.symm fun i hi => (h i (by omega)).contra)
  | invariant =>
      exact .invariant (tupleE hlen fun i hi => (h i hi).inv.1)
        (tupleE hlen.symm fun i hi => (h i (by omega)).inv.2)

private theorem boxV {p : Variance} {τ τ' : Value} (h : ExtSubtypeV D Δ (.ext Γ) m p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) m p (.box τ) (.box τ') := by
  cases h with
  | covariant h => exact .covariant (.box rfl rfl h)
  | contravariant h => exact .contravariant (.box rfl rfl h)
  | invariant h₀ h₁ => exact .invariant (.box rfl rfl h₀) (.box rfl rfl h₁)

private theorem mutBorrowV (hm : m.IsShared) {p : Variance} {α β : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c : Value} (hlft : LftComp Γ p α β)
    (hp : ExtSubtypeV D Δ (.ext Γ) .sharedStrict p.reverse τ_p τ'_p)
    (hc : ExtSubtypeV D Δ (.ext Γ) .sharedStrict p τ_c τ'_c) :
    ExtSubtypeV D Δ (.ext Γ) m p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p with
  | covariant => exact .covariant (mbE hm hlft hp.contra hc.cov)
  | contravariant => exact .contravariant (mbE hm hlft hp.cov hc.contra)
  | invariant =>
      exact .invariant (mbE hm hlft.2 hp.inv.2 hc.inv.1) (mbE hm hlft.1 hp.inv.1 hc.inv.2)

private theorem shrBorrowV (hm : m.IsShared) {p : Variance} {α β : Option Lifetime}
    {τ τ' : Value} (hlft : LftComp Γ p α β)
    (h : ∀ ρ : Option Lifetime, ExtSubtypeV D Δ (.ext Γ) (.sharedExists ρ) p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) m p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p with
  | covariant => exact .covariant (sbE hm hlft (h β).cov)
  | contravariant => exact .contravariant (sbE hm hlft (h α).contra)
  | invariant => exact .invariant (sbE hm hlft.2 (h β).inv.1) (sbE hm hlft.1 (h α).inv.2)

private theorem mutLoanV (hm : m.IsShared) {p : Variance} {α β : Option Lifetime}
    {τ τ' : Value} (hlft : LftComp Γ p.reverse α β)
    (h : ExtSubtypeV D Δ (.ext Γ) .sharedStrict p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) m p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p with
  | covariant => exact .covariant (mlE hm hlft h.cov)
  | contravariant => exact .contravariant (mlE hm hlft h.contra)
  | invariant => exact .invariant (mlE hm hlft.1 h.inv.1) (mlE hm hlft.2 h.inv.2)

private theorem shrLoanV (hm : m.IsShared) {p : Variance} {α β : Option Lifetime}
    {τ τ' : Value} (hlft : LftComp Γ p.reverse α β)
    (h : ExtSubtypeV D Δ (.ext Γ) m p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) m p (.shrLoan α τ) (.shrLoan β τ') := by
  cases p with
  | covariant => exact .covariant (slE hm hlft h.cov)
  | contravariant => exact .contravariant (slE hm hlft h.contra)
  | invariant => exact .invariant (slE hm hlft.1 h.inv.1) (slE hm hlft.2 h.inv.2)

private theorem resBorrowV (hm : m.IsShared) {p : Variance} {α α' β β' : Option Lifetime}
    {τ_p τ'_p τ_f τ'_f : Value} (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : ExtSubtypeV D Δ (.ext Γ) .sharedStrict p τ_p τ'_p)
    (hf : ExtSubtypeV D Δ (.ext Γ) .sharedStrict p.reverse τ_f τ'_f) :
    ExtSubtypeV D Δ (.ext Γ) m p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (rbE hm hα hβ hp.cov hf.contra)
  | contravariant => exact .contravariant (rbE hm hα hβ hp.contra hf.cov)
  | invariant =>
      exact .invariant (rbE hm hα.1 hβ.2 hp.inv.1 hf.inv.2)
        (rbE hm hα.2 hβ.1 hp.inv.2 hf.inv.1)

private theorem resLoanV (hm : m.IsShared) {p : Variance} {α α' β β' : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value} (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : ExtSubtypeV D Δ (.ext Γ) .sharedStrict p.reverse τ_p τ'_p)
    (hc : ExtSubtypeV D Δ (.ext Γ) .sharedStrict p τ_c τ'_c)
    (hf : ExtSubtypeV D Δ (.ext Γ) .sharedStrict p τ_f τ'_f) :
    ExtSubtypeV D Δ (.ext Γ) m p (.resLoan α τ_p τ_c β τ_f)
      (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (rlE hm hα hβ hp.contra hc.cov hf.cov)
  | contravariant => exact .contravariant (rlE hm hα hβ hp.cov hc.contra hf.contra)
  | invariant =>
      exact .invariant (rlE hm hα.2 hβ.1 hp.inv.2 hc.inv.1 hf.inv.1)
        (rlE hm hα.1 hβ.2 hp.inv.1 hc.inv.2 hf.inv.2)

private theorem consV {p : Variance} {U : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length) (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), ExtSubtypeV D Δ (.ext Γ) m p υs[k] υs'[k]) :
    ExtSubtypeV D Δ (.ext Γ) m p (.cons U n τs υs) (.cons U n τs' υs') := by
  have hτ' : ∀ j (hj : j < τs'.length), Compat D τs'[j] τs[j] :=
    fun j hj => (hτ j (by omega)).symm
  cases p with
  | covariant => exact .covariant (consE hlenτ hτ hlen fun k hk => (h k hk).cov)
  | contravariant =>
      exact .contravariant (consE hlenτ.symm hτ' hlen.symm fun k hk => (h k (by omega)).contra)
  | invariant =>
      exact .invariant (consE hlenτ hτ hlen fun k hk => (h k hk).inv.1)
        (consE hlenτ.symm hτ' hlen.symm fun k hk => (h k (by omega)).inv.2)

private theorem adtE (hm : m.IsShared) {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d) (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (U_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeV D Δ (.ext Γ) (U_d.extAdtMode j .sharedStrict) (U_d.tyVarVariance j)
        τs[j] τs'[j]) :
    ExtSubtype D Δ (.ext Γ) ∅ m (.adt U (αs.map LftVar.ofOpt) τs)
      (.adt U (αs'.map LftVar.ofOpt) τs') := by
  refine .adt rfl rfl hd hlenα hlenτ hα (fun i _ => ⟨nf _, nf _⟩) (fun j _ => ⟨nF _, nF _⟩)
    fun j hj => ?_
  rw [ExtLftCtx.seal_ext, hm.strict_eq]
  exact hτ j hj

private theorem adtV (hm : m.IsShared) {p : Variance} {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d) (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeV D Δ (.ext Γ) (U_d.extAdtMode j .sharedStrict)
        (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    ExtSubtypeV D Δ (.ext Γ) m p (.adt U (αs.map LftVar.ofOpt) τs)
      (.adt U (αs'.map LftVar.ofOpt) τs') := by
  cases p with
  | covariant => exact .covariant (adtE hm hd hlenα hα hlenτ hτ)
  | contravariant =>
      refine .contravariant (adtE hm hd hlenα.symm (fun i hi => ?_) hlenτ.symm fun j hj => ?_)
      · exact LftComp.of_reverse (hα i (by omega))
      · exact ExtSubtypeV.of_reverse (hτ j (by omega))
  | invariant =>
      refine .invariant (adtE hm hd hlenα (fun i hi => ?_) hlenτ fun j hj => ?_)
        (adtE hm hd hlenα.symm (fun i hi => ?_) hlenτ.symm fun j hj => ?_)
      · exact LftComp.of_le Variance.le_invariant (hα i hi)
      · exact ExtSubtypeV.of_le Variance.le_invariant (hτ j hj)
      · exact LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
      · exact ExtSubtypeV.of_reverse (p := U_d.tyVarVariance j)
          (ExtSubtypeV.of_le Variance.le_invariant (hτ j (by omega)))

private theorem botV {p : Variance} {a b : Value} (hc : Compat D a b) :
    ExtSubtypeV D Δ (.ext Γ) m p (.bot a) (.bot b) :=
  ExtSubtypeV.of_both'
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)) fun _ => ⟨a, rfl⟩)
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc)))
      fun _ => ⟨b, rfl⟩) p

end Congruences

/-! ### Variance soundness -/

/-- The binder-indexed hypothesis on the type arguments of the type variables in `X`, as in
    ExtSubtype-Adt in a shared mode of `ext(Γ)` (proof-only). -/
def ExtVarHyp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (τs τs' : List Value) (X : Finset String) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X →
    ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .sharedStrict) (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

theorem ExtVarHyp.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X Y : Finset String} (h : ExtVarHyp D Δ Γ T_d τs τs' X)
    (hXY : Y ⊆ X) : ExtVarHyp D Δ Γ T_d τs τs' Y :=
  fun j hj hm => h j hj (hXY hm)

/-- The hypotheses at `Callable`-marked type variables are plain, in the `fnptr` mode. -/
theorem ExtVarHyp.toFnptr {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X : Finset String}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) (h : ExtVarHyp D Δ Γ T_d τs τs' X)
    (hX : ∀ a ∈ X, a ∈ T_d.callableVars) : VarHyp D Δ Γ T_d .fnptr τs τs' X := by
  intro j hj hm
  have h₀ := h j hj hm
  unfold TypeDecl.extAdtMode at h₀
  rw [if_pos (TypeDecl.callable_of_mem_callableVars hnd hj (hX _ hm))] at h₀
  rw [TypeDecl.adtMode_fnptr]
  exact h₀.fnptr_toPlain

/-- Variance soundness for extended subtyping in a shared mode of `ext(Γ)`: instantiating a
    type that uses the binders of `T_d` at their declared variances is monotone in arguments
    compared as by ExtSubtype-Adt. -/
theorem WfVariance.extSubstDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {p : Variance} {τ : Value} (h : WfVariance D p T_d τ) :
    Value.fnVars D τ ⊆ T_d.callableVars →
    ∀ {m : ExtSubtypeMode}, m.IsShared →
    ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    ExtVarHyp D Δ Γ T_d τs τs' τ.tyvars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    ExtSubtypeV D Δ (.ext Γ) m p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') := by
  induction h with
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact ExtSubtypeV.refl_ext _
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ _ hok hw _ _
      rw [Value.WellFormed.bot_iff] at hw
      simp only [Value.substDecl]
      exact botV (Value.compat_substDecl hok.toSubstWfOk hw.toLayout.toBound)
  | @var _ T_d _ a i hi heq hname hle =>
      subst heq hname
      intro _ _ hm _ _ _ _ _ _ hτ _ _ _ _
      simp only [Value.substDecl]
      exact ExtSubtypeV.of_le hle
        (ExtSubtypeV.of_extAdtMode hm (hτ i hi (by simp [Value.tyvars])))
  | @tuple _ _ _ vs heq _ ih =>
      subst heq
      intro hfv _ hm _ _ _ _ hs hα hτ hok hw ha hne
      rw [Value.WellFormed.tuple_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.ArityOk] at ha
      simp only [Value.substDecl]
      refine tupleV (by simp) fun i hi => ?_
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' (fun a ha' => hfv (Value.InFnVars.tuple rfl hi' ha')) hm hs hα
        (hτ.mono (Value.tyvars_tuple_sub (List.getElem_mem hi'))) hok
        (hw vs[i] (List.getElem_mem hi')) (ha.get i hi') (hne _ (List.getElem_mem hi'))
  | @box _ _ _ v₀ heq _ ih =>
      subst heq
      intro hfv _ hm _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      exact boxV (ih (fun a ha' => hfv (Value.InFnVars.box rfl ha')) hm hs hα
        (hτ.mono (by simp only [Value.tyvars]; rfl)) hok hw ha hne)
  | @mutBorrow _ _ _ ℓ τ_p τ_c heq hℓ _ _ ihp ihc =>
      subst heq
      intro hfv _ hm _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.mutBorrow_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      exact mutBorrowV hm (hℓ.lftComp hα)
        (ihp (fun a ha' => hfv (Value.InFnVars.mutBorrowPromised rfl ha'))
          ExtSubtypeMode.isShared_sharedStrict hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1
          hne.2.1)
        (ihc (fun a ha' => hfv (Value.InFnVars.mutBorrowCurrent rfl ha'))
          ExtSubtypeMode.isShared_sharedStrict hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2
          hne.2.2)
  | @shrBorrow _ _ _ ℓ τ₀ heq hℓ _ ih =>
      subst heq
      intro hfv _ hm _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrBorrow_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      exact shrBorrowV hm (hℓ.lftComp hα) fun ρ =>
        ih (fun a ha' => hfv (Value.InFnVars.shrBorrow rfl ha'))
          (ExtSubtypeMode.isShared_sharedExists ρ) hs hα
          (hτ.mono (by simp only [Value.tyvars]; rfl)) hok hw.1 ha hne.2
  | @mutLoan _ _ _ ℓ τ₀ heq hℓ _ ih =>
      subst heq
      intro hfv _ hm _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.mutLoan_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      exact mutLoanV hm (hℓ.lftComp hα)
        (ih (fun a ha' => hfv (Value.InFnVars.mutLoan rfl ha'))
          ExtSubtypeMode.isShared_sharedStrict hs hα
          (hτ.mono (by simp only [Value.tyvars]; rfl)) hok hw.1 ha hne.2)
  | @shrLoan _ _ _ ℓ τ₀ heq hℓ _ ih =>
      subst heq
      intro hfv _ hm _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrLoan_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      exact shrLoanV hm (hℓ.lftComp hα)
        (ih (fun a ha' => hfv (Value.InFnVars.shrLoan rfl ha')) hm hs hα
          (hτ.mono (by simp only [Value.tyvars]; rfl)) hok hw.1 ha hne.2)
  | @resBorrow _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' _ _ ihp ihf =>
      subst heq
      intro hfv _ hm _ _ _ _ hs hα hτ hok hw ha hne
      rw [Value.WellFormed.resBorrow_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact resBorrowV hm (hℓ.lftComp hα) (hℓ'.lftComp hα)
        (ihp (fun a ha' => hfv (Value.InFnVars.resBorrowPromised rfl ha'))
          ExtSubtypeMode.isShared_sharedStrict hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1
          hne.2.2.1)
        (ihf (fun a ha' => hfv (Value.InFnVars.resBorrowFuture rfl ha'))
          ExtSubtypeMode.isShared_sharedStrict hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2
          hne.2.2.2)
  | @resLoan _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' _ _ _ ihp ihc ihf =>
      subst heq
      intro hfv _ hm _ _ _ _ hs hα hτ hok hw ha hne
      rw [Value.WellFormed.resLoan_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact resLoanV hm (hℓ.lftComp hα) (hℓ'.lftComp hα)
        (ihp (fun a ha' => hfv (Value.InFnVars.resLoanPromised rfl ha'))
          ExtSubtypeMode.isShared_sharedStrict hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inl hm)) hok hw.2.2.1
          ha.1 hne.2.2.1)
        (ihc (fun a ha' => hfv (Value.InFnVars.resLoanCurrent rfl ha'))
          ExtSubtypeMode.isShared_sharedStrict hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm)) hok
          hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
        (ihf (fun a ha' => hfv (Value.InFnVars.resLoanFuture rfl ha'))
          ExtSubtypeMode.isShared_sharedStrict hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok
          hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
  | @adt p T_d _ U U_d as ts heq hd _ _ hlftarg hts ih =>
      subst heq
      intro hfv _ hm αs αs' τs τs' hs hα hτ hok hw ha hne
      rw [Value.WellFormed.adt_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.ArityOk] at ha
      obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, -⟩ := hw
      have heq := hd.unique hd'
      subst U_d'
      obtain ⟨U_d', hd', _, hArityArgs⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine adtV hm hd (by simp) ?_ (by simp) ?_
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hlftarg i hi).lftComp hα
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        have hsub := Value.tyvars_adt_sub (T := U) (αs := as.map LftVar.ofOpt)
          (List.getElem_mem hj')
        unfold TypeDecl.extAdtMode
        by_cases hcj : U_d.callable[j]? = some true
        case pos =>
          rw [if_pos hcj]
          have hfvj : Value.fnVars D ts[j] ⊆ T_d.callableVars := fun a ha' =>
            hfv (Value.InFnVars.adtCallable rfl hd hj' hcj (Value.InFnVars.mem_tyvars ha'))
          have hτj : VarHyp D Δ Γ T_d .fnptr τs τs' ts[j].tyvars :=
            ExtVarHyp.toFnptr hok.nodup (hτ.mono hsub)
              (fun a ha' => hfv (Value.InFnVars.adtCallable rfl hd hj' hcj ha'))
          exact (WfVariance.substDeclM (Δ := Δ) (Γ := Γ) (hts j hj') hfvj .fnptr hs hα hτj
            hok (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))).toExtV
        case neg =>
          rw [if_neg hcj]
          exact ih j hj' (fun a ha' => hfv (Value.InFnVars.adtNotCallable rfl hd hj' hcj ha'))
            ExtSubtypeMode.isShared_sharedStrict hs hα (hτ.mono hsub) hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ υs heq hυs ih =>
      subst heq
      intro hfv _ hm _ _ _ _ hs hα hτ hok hw ha hne
      rw [Value.WellFormed.cons_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.ArityOk] at ha
      obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := ha
      simp only [Value.substDecl]
      refine consV (by simp) ?_ (by simp) ?_
      · intro j hj
        simp only [List.getElem_map]
        exact Value.compat_substDecl hok.toSubstWfOk
          (hw.1 _ (List.getElem_mem (by simpa using hj))).toLayout.toBound
      · intro k hk
        have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact ih k hk' (fun a ha' => hfv (Value.InFnVars.cons rfl hk' ha')) hm hs hα
          (hτ.mono (Value.tyvars_cons_sub (List.getElem_mem hk'))) hok
          (hw.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
          (hne.2 _ (List.getElem_mem hk'))
  | @fnPtr _ T_d _ n C fs f₀ βs₀ heq hfr₀ hfs hf₀ hcl₀ hC₀ _ _ =>
      subst heq
      intro hfv _ hm _ _ _ _ hs hα hτ hok hw ha hne
      have hall : ∀ a ∈ (Value.fnPtr n C fs f₀).tyvars, a ∈ T_d.callableVars :=
        fun a ha' => hfv (Value.InFnVars.fnPtr rfl ha')
      exact (WfVariance.substDeclM (Δ := Δ) (Γ := Γ) (.fnPtr rfl hfr₀ hfs hf₀ hcl₀ hC₀) hfv
        .fnptr hs hα (ExtVarHyp.toFnptr hok.nodup hτ hall) hok hw ha hne).fnptr_toExtShared hm

/-! ### Variance soundness in the regular mode -/

/-- The binder-indexed hypothesis on the type arguments of the type variables in `X`, as in
    ExtSubtype-Adt in the regular mode of `ext(Γ)` (proof-only). -/
def ExtVarHypR (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (τs τs' : List Value) (X : Finset String) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X →
    ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .regular) (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

theorem ExtVarHypR.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X Y : Finset String} (h : ExtVarHypR D Δ Γ T_d τs τs' X)
    (hXY : Y ⊆ X) : ExtVarHypR D Δ Γ T_d τs τs' Y :=
  fun j hj hm => h j hj (hXY hm)

/-- An ExtSubtype-Adt argument premise at `adt_mode(T_d, j, regular)`, read in `shared-strict`. -/
theorem ExtSubtypeV.extAdtMode_regular_toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {j : Nat} {p : Variance} {τ τ' : Value}
    (h : ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .regular) p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .sharedStrict) p τ τ' := by
  unfold TypeDecl.extAdtMode at h ⊢
  by_cases hc : T_d.callable[j]? = some true
  case pos =>
    rw [if_pos hc] at h ⊢
    exact h
  case neg =>
    rw [if_neg hc] at h ⊢
    exact h.map (fun hab => ExtSubtype.regular_to_shared ExtSubtypeMode.isShared_sharedStrict hab)

/-- An ExtSubtype-Adt argument premise at `adt_mode(T_d, j, regular)`, read in `regular`. -/
theorem ExtSubtypeV.extAdtMode_regular {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {j : Nat} {p : Variance} {τ τ' : Value}
    (h : ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .regular) p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) .regular p τ τ' := by
  unfold TypeDecl.extAdtMode at h
  by_cases hc : T_d.callable[j]? = some true
  case pos =>
    rw [if_pos hc] at h
    exact (h.fnptr_toPlain.mode_mono (m := .regular) trivial).toExtV
  case neg =>
    rw [if_neg hc] at h
    exact h

theorem ExtVarHypR.toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X : Finset String} (h : ExtVarHypR D Δ Γ T_d τs τs' X) :
    ExtVarHyp D Δ Γ T_d τs τs' X :=
  fun j hj hm => (h j hj hm).extAdtMode_regular_toShared

section RegularCongruences

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

private theorem nfR (α : Option Lifetime) : (ExtLftCtx.ext Γ).NotForbidden α :=
  ExtLftCtx.notForbidden_ext Γ α

private theorem nFR (τ : Value) : (ExtLftCtx.ext Γ).NoForbidden τ :=
  ExtLftCtx.noForbidden_ext Γ τ

private theorem ofEmpty {Γ' : LftCtx} {m : ExtSubtypeMode} {Α : LftSet} {a b : Value}
    (h : ExtSubtype D Δ (.ext Γ') ∅ m a b) : ExtSubtype D Δ (.ext Γ') Α m a b :=
  ExtSubtype.retarget_alpha_ext h (fun β hβ => absurd hβ (Finset.notMem_empty β))

private theorem mbR {α β : Option Lifetime} {p p' c c' : Value}
    (hge : LftGe Γ α β) (hp : ExtSubtype D Δ (.ext Γ) ∅ .regular p' p)
    (hc : ExtSubtype D Δ (.ext Γ) ∅ .regular c c') :
    ExtSubtype D Δ (.ext Γ) ∅ .regular (.mutBorrow α p c) (.mutBorrow β p' c') := by
  refine .mutBorrow rfl rfl hge ⟨nfR _, nfR _⟩ ?_ (ofEmpty hc)
  rw [ExtLftCtx.seal_ext]
  exact hp

private theorem sbR {α β : Option Lifetime} {c c' : Value}
    (hge : LftGe Γ α β) (hc : ExtSubtype D Δ (.ext Γ) ∅ (.sharedExists β) c c') :
    ExtSubtype D Δ (.ext Γ) ∅ .regular (.shrBorrow α c) (.shrBorrow β c') := by
  refine .shrBorrow rfl rfl hge ⟨nfR _, nfR _⟩ ?_
  rw [ExtLftCtx.seal_ext]
  simpa [ExtSubtypeMode.share] using hc

private theorem mlR {α β : Option Lifetime} {c c' : Value}
    (hle : LftLe Γ α β) (hc : ExtSubtype D Δ (.ext Γ) ∅ .regular c c') :
    ExtSubtype D Δ (.ext Γ) ∅ .regular (.mutLoan α c) (.mutLoan β c') := by
  refine .mutLoan rfl rfl hle ⟨nfR _, nfR _⟩ ?_
  rw [ExtLftCtx.seal_ext]
  exact hc

private theorem slR {α β : Option Lifetime} {c c' : Value}
    (hle : LftLe Γ α β) (hc : ExtSubtype D Δ (.ext Γ) ∅ .regular c c') :
    ExtSubtype D Δ (.ext Γ) ∅ .regular (.shrLoan α c) (.shrLoan β c') := by
  refine .shrLoan rfl rfl hle ⟨nfR _, nfR _⟩ ?_
  rw [ExtLftCtx.restrict_ext]
  exact ofEmpty hc

private theorem rbR {α α' β β' : Option Lifetime} {p p' f f' : Value}
    (hα : LftLe Γ α α') (hβ : LftGe Γ β β')
    (hp : ExtSubtype D Δ (.ext Γ) ∅ .regular p p')
    (hf : ExtSubtype D Δ (.ext Γ) ∅ .regular f' f) :
    ExtSubtype D Δ (.ext Γ) ∅ .regular (.resBorrow α p β f) (.resBorrow α' p' β' f') := by
  refine .resBorrow rfl rfl hα hβ ⟨nfR _, nfR _, nfR _, nfR _⟩ ?_ ?_
  · rw [ExtLftCtx.seal_ext]
    exact ofEmpty hp
  · rw [ExtLftCtx.seal_ext]
    exact hf

private theorem rlR {α α' β β' : Option Lifetime} {p p' c c' f f' : Value}
    (hα : LftGe Γ α α') (hβ : LftLe Γ β β')
    (hp : ExtSubtype D Δ (.ext Γ) ∅ .regular p' p)
    (hc : ExtSubtype D Δ (.ext Γ) ∅ .regular c c')
    (hf : ExtSubtype D Δ (.ext Γ) ∅ .regular f f') :
    ExtSubtype D Δ (.ext Γ) ∅ .regular (.resLoan α p c β f) (.resLoan α' p' c' β' f') := by
  refine .resLoan rfl rfl hα hβ ⟨nfR _, nfR _, nfR _, nfR _⟩ ?_ (ofEmpty hc) ?_
  · rw [ExtLftCtx.seal_ext]
    exact hp
  · rw [ExtLftCtx.seal_ext]
    exact hf

private theorem tupleR {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), ExtSubtype D Δ (.ext Γ) ∅ .regular τs[i] τs'[i]) :
    ExtSubtype D Δ (.ext Γ) ∅ .regular (.tuple τs) (.tuple τs') :=
  .tuple rfl rfl hlen (ExtLftCtx.split_replicate rfl τs.length) (by simp)
    fun i hi => by
      rw [List.getElem_replicate]
      exact h i hi

private theorem consR {U : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length) (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), ExtSubtype D Δ (.ext Γ) ∅ .regular υs[k] υs'[k]) :
    ExtSubtype D Δ (.ext Γ) ∅ .regular (.cons U n τs υs) (.cons U n τs' υs') :=
  .cons rfl rfl hlenτ hτ hlen (ExtLftCtx.split_replicate rfl υs.length) (by simp)
    fun k hk => by
      rw [List.getElem_replicate]
      exact h k hk

private theorem tupleVR {p : Variance} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), ExtSubtypeV D Δ (.ext Γ) .regular p τs[i] τs'[i]) :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.tuple τs) (.tuple τs') := by
  cases p with
  | covariant => exact .covariant (tupleR hlen fun i hi => (h i hi).cov)
  | contravariant =>
      exact .contravariant (tupleR hlen.symm fun i hi => (h i (by omega)).contra)
  | invariant =>
      exact .invariant (tupleR hlen fun i hi => (h i hi).inv.1)
        (tupleR hlen.symm fun i hi => (h i (by omega)).inv.2)

private theorem boxVR {p : Variance} {τ τ' : Value}
    (h : ExtSubtypeV D Δ (.ext Γ) .regular p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.box τ) (.box τ') := by
  cases h with
  | covariant h => exact .covariant (.box rfl rfl h)
  | contravariant h => exact .contravariant (.box rfl rfl h)
  | invariant h₀ h₁ => exact .invariant (.box rfl rfl h₀) (.box rfl rfl h₁)

private theorem mutBorrowVR {p : Variance} {α β : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c : Value} (hlft : LftComp Γ p α β)
    (hp : ExtSubtypeV D Δ (.ext Γ) .regular p.reverse τ_p τ'_p)
    (hc : ExtSubtypeV D Δ (.ext Γ) .regular p τ_c τ'_c) :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p with
  | covariant => exact .covariant (mbR hlft hp.contra hc.cov)
  | contravariant => exact .contravariant (mbR hlft hp.cov hc.contra)
  | invariant =>
      exact .invariant (mbR hlft.2 hp.inv.2 hc.inv.1) (mbR hlft.1 hp.inv.1 hc.inv.2)

private theorem shrBorrowVR {p : Variance} {α β : Option Lifetime}
    {τ τ' : Value} (hlft : LftComp Γ p α β)
    (h : ∀ ρ : Option Lifetime, ExtSubtypeV D Δ (.ext Γ) (.sharedExists ρ) p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p with
  | covariant => exact .covariant (sbR hlft (h β).cov)
  | contravariant => exact .contravariant (sbR hlft (h α).contra)
  | invariant => exact .invariant (sbR hlft.2 (h β).inv.1) (sbR hlft.1 (h α).inv.2)

private theorem mutLoanVR {p : Variance} {α β : Option Lifetime}
    {τ τ' : Value} (hlft : LftComp Γ p.reverse α β)
    (h : ExtSubtypeV D Δ (.ext Γ) .regular p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p with
  | covariant => exact .covariant (mlR hlft h.cov)
  | contravariant => exact .contravariant (mlR hlft h.contra)
  | invariant => exact .invariant (mlR hlft.1 h.inv.1) (mlR hlft.2 h.inv.2)

private theorem shrLoanVR {p : Variance} {α β : Option Lifetime}
    {τ τ' : Value} (hlft : LftComp Γ p.reverse α β)
    (h : ExtSubtypeV D Δ (.ext Γ) .regular p τ τ') :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.shrLoan α τ) (.shrLoan β τ') := by
  cases p with
  | covariant => exact .covariant (slR hlft h.cov)
  | contravariant => exact .contravariant (slR hlft h.contra)
  | invariant => exact .invariant (slR hlft.1 h.inv.1) (slR hlft.2 h.inv.2)

private theorem resBorrowVR {p : Variance} {α α' β β' : Option Lifetime}
    {τ_p τ'_p τ_f τ'_f : Value} (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : ExtSubtypeV D Δ (.ext Γ) .regular p τ_p τ'_p)
    (hf : ExtSubtypeV D Δ (.ext Γ) .regular p.reverse τ_f τ'_f) :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.resBorrow α τ_p β τ_f)
      (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (rbR hα hβ hp.cov hf.contra)
  | contravariant => exact .contravariant (rbR hα hβ hp.contra hf.cov)
  | invariant =>
      exact .invariant (rbR hα.1 hβ.2 hp.inv.1 hf.inv.2)
        (rbR hα.2 hβ.1 hp.inv.2 hf.inv.1)

private theorem resLoanVR {p : Variance} {α α' β β' : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value} (hα : LftComp Γ p α α')
    (hβ : LftComp Γ p.reverse β β')
    (hp : ExtSubtypeV D Δ (.ext Γ) .regular p.reverse τ_p τ'_p)
    (hc : ExtSubtypeV D Δ (.ext Γ) .regular p τ_c τ'_c)
    (hf : ExtSubtypeV D Δ (.ext Γ) .regular p τ_f τ'_f) :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.resLoan α τ_p τ_c β τ_f)
      (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (rlR hα hβ hp.contra hc.cov hf.cov)
  | contravariant => exact .contravariant (rlR hα hβ hp.cov hc.contra hf.contra)
  | invariant =>
      exact .invariant (rlR hα.2 hβ.1 hp.inv.2 hc.inv.1 hf.inv.1)
        (rlR hα.1 hβ.2 hp.inv.1 hc.inv.2 hf.inv.2)

private theorem consVR {p : Variance} {U : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length) (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), ExtSubtypeV D Δ (.ext Γ) .regular p υs[k] υs'[k]) :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.cons U n τs υs) (.cons U n τs' υs') := by
  have hτ' : ∀ j (hj : j < τs'.length), Compat D τs'[j] τs[j] :=
    fun j hj => (hτ j (by omega)).symm
  cases p with
  | covariant => exact .covariant (consR hlenτ hτ hlen fun k hk => (h k hk).cov)
  | contravariant =>
      exact .contravariant (consR hlenτ.symm hτ' hlen.symm fun k hk => (h k (by omega)).contra)
  | invariant =>
      exact .invariant (consR hlenτ hτ hlen fun k hk => (h k hk).inv.1)
        (consR hlenτ.symm hτ' hlen.symm fun k hk => (h k (by omega)).inv.2)

private theorem adtR {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d) (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (U_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeV D Δ (.ext Γ) (U_d.extAdtMode j .regular) (U_d.tyVarVariance j)
        τs[j] τs'[j]) :
    ExtSubtype D Δ (.ext Γ) ∅ .regular (.adt U (αs.map LftVar.ofOpt) τs)
      (.adt U (αs'.map LftVar.ofOpt) τs') := by
  refine .adt rfl rfl hd hlenα hlenτ hα (fun i _ => ⟨nfR _, nfR _⟩) (fun j _ => ⟨nFR _, nFR _⟩)
    fun j hj => ?_
  rw [ExtLftCtx.seal_ext]
  exact hτ j hj

private theorem adtVR {p : Variance} {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d) (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeV D Δ (.ext Γ) (U_d.extAdtMode j .regular)
        (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.adt U (αs.map LftVar.ofOpt) τs)
      (.adt U (αs'.map LftVar.ofOpt) τs') := by
  cases p with
  | covariant => exact .covariant (adtR hd hlenα hα hlenτ hτ)
  | contravariant =>
      refine .contravariant (adtR hd hlenα.symm (fun i hi => ?_) hlenτ.symm fun j hj => ?_)
      · exact LftComp.of_reverse (hα i (by omega))
      · exact ExtSubtypeV.of_reverse (hτ j (by omega))
  | invariant =>
      refine .invariant (adtR hd hlenα (fun i hi => ?_) hlenτ fun j hj => ?_)
        (adtR hd hlenα.symm (fun i hi => ?_) hlenτ.symm fun j hj => ?_)
      · exact LftComp.of_le Variance.le_invariant (hα i hi)
      · exact ExtSubtypeV.of_le Variance.le_invariant (hτ j hj)
      · exact LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
      · exact ExtSubtypeV.of_reverse (p := U_d.tyVarVariance j)
          (ExtSubtypeV.of_le Variance.le_invariant (hτ j (by omega)))

private theorem botVR {p : Variance} {a b : Value} (hc : Compat D a b) :
    ExtSubtypeV D Δ (.ext Γ) .regular p (.bot a) (.bot b) :=
  ExtSubtypeV.of_both'
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl hc)) fun _ => ⟨a, rfl⟩)
    (.bot rfl rfl (.bot rfl) (Compat.symm (Compat.bot rfl (Compat.symm hc)))
      fun _ => ⟨b, rfl⟩) p

end RegularCongruences

/-- Variance soundness for extended subtyping in the regular mode of `ext(Γ)`: instantiating
    a type that uses the binders of `T_d` at their declared variances is monotone in arguments
    compared as by ExtSubtype-Adt in the regular mode. The positions below shared borrows are
    compared in a shared mode (`WfVariance.extSubstDecl`, the arguments being read there by
    `ExtSubtype.regular_to_shared`). -/
theorem WfVariance.extSubstDeclRegular {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {p : Variance} {τ : Value} (h : WfVariance D p T_d τ) :
    Value.fnVars D τ ⊆ T_d.callableVars →
    ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    ExtVarHypR D Δ Γ T_d τs τs' τ.tyvars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    ExtSubtypeV D Δ (.ext Γ) .regular p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') := by
  induction h with
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact ExtSubtypeV.refl_ext _
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ hok hw _ _
      rw [Value.WellFormed.bot_iff] at hw
      simp only [Value.substDecl]
      exact botVR (Value.compat_substDecl hok.toSubstWfOk hw.toLayout.toBound)
  | @var _ T_d _ a i hi heq hname hle =>
      subst heq hname
      intro _ _ _ _ _ _ _ hτ _ _ _ _
      simp only [Value.substDecl]
      exact ExtSubtypeV.of_le hle
        (hτ i hi (by simp [Value.tyvars])).extAdtMode_regular
  | @tuple _ _ _ vs heq _ ih =>
      subst heq
      intro hfv _ _ _ _ hs hα hτ hok hw ha hne
      rw [Value.WellFormed.tuple_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.ArityOk] at ha
      simp only [Value.substDecl]
      refine tupleVR (by simp) fun i hi => ?_
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' (fun a ha' => hfv (Value.InFnVars.tuple rfl hi' ha')) hs hα
        (hτ.mono (Value.tyvars_tuple_sub (List.getElem_mem hi'))) hok
        (hw vs[i] (List.getElem_mem hi')) (ha.get i hi') (hne _ (List.getElem_mem hi'))
  | @box _ _ _ v₀ heq _ ih =>
      subst heq
      intro hfv _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      exact boxVR (ih (fun a ha' => hfv (Value.InFnVars.box rfl ha')) hs hα
        (hτ.mono (by simp only [Value.tyvars]; rfl)) hok hw ha hne)
  | @mutBorrow _ _ _ ℓ τ_p τ_c heq hℓ _ _ ihp ihc =>
      subst heq
      intro hfv _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.mutBorrow_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      exact mutBorrowVR (hℓ.lftComp hα)
        (ihp (fun a ha' => hfv (Value.InFnVars.mutBorrowPromised rfl ha'))
          hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1
          hne.2.1)
        (ihc (fun a ha' => hfv (Value.InFnVars.mutBorrowCurrent rfl ha'))
          hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2
          hne.2.2)
  | @shrBorrow _ _ _ ℓ τ₀ heq hℓ hsub _ =>
      subst heq
      intro hfv _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrBorrow_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      exact shrBorrowVR (hℓ.lftComp hα) fun ρ =>
        hsub.extSubstDecl (fun a ha' => hfv (Value.InFnVars.shrBorrow rfl ha'))
          (ExtSubtypeMode.isShared_sharedExists ρ) hs hα
          (hτ.toShared.mono (by simp only [Value.tyvars]; rfl)) hok hw.1 ha hne.2
  | @mutLoan _ _ _ ℓ τ₀ heq hℓ _ ih =>
      subst heq
      intro hfv _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.mutLoan_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      exact mutLoanVR (hℓ.lftComp hα)
        (ih (fun a ha' => hfv (Value.InFnVars.mutLoan rfl ha')) hs hα
          (hτ.mono (by simp only [Value.tyvars]; rfl)) hok hw.1 ha hne.2)
  | @shrLoan _ _ _ ℓ τ₀ heq hℓ _ ih =>
      subst heq
      intro hfv _ _ _ _ hs hα hτ hok hw ha hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrLoan_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      exact shrLoanVR (hℓ.lftComp hα)
        (ih (fun a ha' => hfv (Value.InFnVars.shrLoan rfl ha')) hs hα
          (hτ.mono (by simp only [Value.tyvars]; rfl)) hok hw.1 ha hne.2)
  | @resBorrow _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' _ _ ihp ihf =>
      subst heq
      intro hfv _ _ _ _ hs hα hτ hok hw ha hne
      rw [Value.WellFormed.resBorrow_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact resBorrowVR (hℓ.lftComp hα) (hℓ'.lftComp hα)
        (ihp (fun a ha' => hfv (Value.InFnVars.resBorrowPromised rfl ha'))
          hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1
          hne.2.2.1)
        (ihf (fun a ha' => hfv (Value.InFnVars.resBorrowFuture rfl ha'))
          hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2
          hne.2.2.2)
  | @resLoan _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' _ _ _ ihp ihc ihf =>
      subst heq
      intro hfv _ _ _ _ hs hα hτ hok hw ha hne
      rw [Value.WellFormed.resLoan_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact resLoanVR (hℓ.lftComp hα) (hℓ'.lftComp hα)
        (ihp (fun a ha' => hfv (Value.InFnVars.resLoanPromised rfl ha'))
          hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inl hm)) hok hw.2.2.1
          ha.1 hne.2.2.1)
        (ihc (fun a ha' => hfv (Value.InFnVars.resLoanCurrent rfl ha'))
          hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm)) hok
          hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
        (ihf (fun a ha' => hfv (Value.InFnVars.resLoanFuture rfl ha'))
          hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok
          hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
  | @adt p T_d _ U U_d as ts heq hd _ _ hlftarg hts ih =>
      subst heq
      intro hfv αs αs' τs τs' hs hα hτ hok hw ha hne
      rw [Value.WellFormed.adt_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.ArityOk] at ha
      obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, -⟩ := hw
      have heq := hd.unique hd'
      subst U_d'
      obtain ⟨U_d', hd', _, hArityArgs⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine adtVR hd (by simp) ?_ (by simp) ?_
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hlftarg i hi).lftComp hα
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        have hsub := Value.tyvars_adt_sub (T := U) (αs := as.map LftVar.ofOpt)
          (List.getElem_mem hj')
        unfold TypeDecl.extAdtMode
        by_cases hcj : U_d.callable[j]? = some true
        case pos =>
          rw [if_pos hcj]
          have hfvj : Value.fnVars D ts[j] ⊆ T_d.callableVars := fun a ha' =>
            hfv (Value.InFnVars.adtCallable rfl hd hj' hcj (Value.InFnVars.mem_tyvars ha'))
          have hτj : VarHyp D Δ Γ T_d .fnptr τs τs' ts[j].tyvars :=
            ExtVarHyp.toFnptr hok.nodup (hτ.toShared.mono hsub)
              (fun a ha' => hfv (Value.InFnVars.adtCallable rfl hd hj' hcj ha'))
          exact (WfVariance.substDeclM (Δ := Δ) (Γ := Γ) (hts j hj') hfvj .fnptr hs hα hτj
            hok (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))).toExtV
        case neg =>
          rw [if_neg hcj]
          exact ih j hj' (fun a ha' => hfv (Value.InFnVars.adtNotCallable rfl hd hj' hcj ha'))
            hs hα (hτ.mono hsub) hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ υs heq hυs ih =>
      subst heq
      intro hfv _ _ _ _ hs hα hτ hok hw ha hne
      rw [Value.WellFormed.cons_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.ArityOk] at ha
      obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := ha
      simp only [Value.substDecl]
      refine consVR (by simp) ?_ (by simp) ?_
      · intro j hj
        simp only [List.getElem_map]
        exact Value.compat_substDecl hok.toSubstWfOk
          (hw.1 _ (List.getElem_mem (by simpa using hj))).toLayout.toBound
      · intro k hk
        have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact ih k hk' (fun a ha' => hfv (Value.InFnVars.cons rfl hk' ha')) hs hα
          (hτ.mono (Value.tyvars_cons_sub (List.getElem_mem hk'))) hok
          (hw.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
          (hne.2 _ (List.getElem_mem hk'))
  | @fnPtr _ T_d _ n C fs f₀ βs₀ heq hfr₀ hfs hf₀ hcl₀ hC₀ _ _ =>
      subst heq
      intro hfv _ _ _ _ hs hα hτ hok hw ha hne
      have hall : ∀ a ∈ (Value.fnPtr n C fs f₀).tyvars, a ∈ T_d.callableVars :=
        fun a ha' => hfv (Value.InFnVars.fnPtr rfl ha')
      exact ((WfVariance.substDeclM (Δ := Δ) (Γ := Γ) (.fnPtr rfl hfr₀ hfs hf₀ hcl₀ hC₀) hfv
        .fnptr hs hα (ExtVarHyp.toFnptr hok.nodup hτ.toShared hall) hok hw ha hne).mode_mono
          (m := .regular) trivial).toExtV

/-- The two sides of a variance-indexed extended comparison have the same shape. -/
theorem ExtSubtypeV.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {m : ExtSubtypeMode}
    {p : Variance} {τ τ' : Value} (h : ExtSubtypeV D Δ Γ m p τ τ') : τ.shape = τ'.shape := by
  cases h with
  | covariant h => exact h.toShape
  | contravariant h => exact h.toShape.symm
  | invariant h _ => exact h.toShape

/-- The positional type-argument premises at the binders. -/
theorem TypeDecl.tyArg_extBridge {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .sharedStrict) (T_d.tyVarVariance j)
        τs[j] τs'[j]) (X : Finset String) :
    ExtVarHyp D Δ Γ T_d τs τs' X := by
  intro j hj _
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  case pos =>
    rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ j hlt
  case neg =>
    rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact ExtSubtypeV.refl_ext _

/-- **Extended-subtyping monotonicity of field types** (the extended counterpart of
    `TypeDecl.fieldTypes_subtype_exists`): in `ext(Γ)` and any shared mode, the field types
    of the `n`-th constructor of a declared type, the existential lifetimes instantiated with
    the same `γ?⃗` on both sides, are monotone in arguments compared as by ExtSubtype-Adt. -/
theorem TypeDecl.fieldTypes_extSubtype {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} (γs : List (Option Lifetime))
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlen : T_d.typeVars.length = τs.length) (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .sharedStrict) (T_d.tyVarVariance j)
        τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ)
    {m : ExtSubtypeMode} (hm : m.IsShared) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs γs).length),
      ExtSubtype D Δ (.ext Γ) ∅ m (T_d.fieldTypes n αs τs γs)[k]
        ((T_d.fieldTypes n αs' τs' γs)[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  obtain ⟨hcons, hctors, hvar, -, hcall, -, -⟩ := hD.1 T T_d hd
  have hshape : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toShape
  have hok : SubstWfOk D T_d Δ τs τs' :=
    ⟨hD, hlen, hlen.trans hlenτ, fun v hv => (hargs v hv).toL, fun v hv => (hargs' v hv).toL,
      hshape, fun v hv => (hargs v hv).toLayout.closed _,
      fun v hv => (hargs' v hv).toLayout.closed _⟩
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hmem := TypeDecl.ctor_mem hn
  have hwf : WfVariance D .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ hmem _ (List.getElem_mem hk)
  have hwf' : WfVariance D .covariant (T_d.ctorBinders n) ((T_d.ctor n).fields[k]'hk) :=
    WfVariance.extendLfts (γs := T_d.ctorExists n) _ _ (Nat.lt_succ_self _) hwf
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors _ hmem k hk
  have hnd : ((T_d.ctorBinders n).lifetimes.map LftBinder.name).Nodup := by
    simp only [TypeDecl.ctorBinders, List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨hcons.2.2.2.2.2.1, ?_, ?_⟩
    · simpa [Function.comp_def, TypeDecl.ctorExists] using (hcons.2.2.2.1 _ hmem).1
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_map, Function.comp_apply] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      exact (hcons.2.2.2.1 _ hmem).2 _ hb (by simpa [TypeDecl.boundLifetimes] using ha)
  have hpad : ∀ (ls : List (Option Lifetime)) i, i < T_d.lifetimes.length →
      ((T_d.lifetimes.mapIdx (fun i _ => (ls[i]?).getD none) ++ γs)[i]?).getD none =
        (ls[i]?).getD none := by
    intro ls i hi
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
  have hcomp : ∀ i (hi : i < (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).length),
      LftComp Γ ((T_d.ctorBinders n).lftVariance i)
        (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)[i]
        ((T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs)[i]'(by simpa using hi)) := by
    intro i hi
    have hi' : i < (T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs).length := by
      simpa using hi
    by_cases hiL : i < T_d.lifetimes.length
    case pos =>
      have h1 := hpad αs i hiL
      have h2 := hpad αs' i hiL
      rw [List.getElem?_eq_getElem hi, Option.getD_some] at h1
      rw [List.getElem?_eq_getElem hi', Option.getD_some] at h2
      rw [h1, h2]
      have hv : (T_d.ctorBinders n).lftVariance i = T_d.lftVariance i := by
        simp only [TypeDecl.lftVariance, TypeDecl.ctorBinders,
          List.getElem?_append_left hiL]
      rw [hv]
      by_cases hlt : i < αs.length
      case pos =>
        rw [List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem (show i < αs'.length by omega)]
        exact hα i hlt
      case neg =>
        rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (show αs'.length ≤ i by omega)]
        exact LftComp.refl_self
    case neg =>
      have hiL' : T_d.lifetimes.length ≤ i := by omega
      rw [List.getElem_append_right (by simpa using hiL'),
        List.getElem_append_right (by simpa using hiL')]
      simp only [List.length_mapIdx]
      exact LftComp.refl_self
  have hbridge := TypeDecl.lftArg_bridge (T_d := T_d.ctorBinders n) (Γ := Γ) hnd
    (αs := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)
    (αs' := T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs)
    (by simp) hcomp
  exact (hwf'.extSubstDecl (hcall.field hmem (List.getElem_mem hk)) hm hshape hbridge
    (TypeDecl.tyArg_extBridge hcons.2.2.2.2.2.2.1 hlenτ hτ _)
    (show SubstWfOkC D (T_d.ctorBinders n) Δ τs τs' from
      SubstWfOkC.of_positional ⟨hok.decls, hok.len, hok.len', hok.args, hok.args',
        hok.shape, hok.closed, hok.closed'⟩ hargs hargs' hcons.2.2.2.2.2.2.1) hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ hmem _ (List.getElem_mem hk))).cov


/-- The positional type-argument premises at the binders, in the regular mode. -/
theorem TypeDecl.tyArg_extBridgeR {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .regular) (T_d.tyVarVariance j)
        τs[j] τs'[j]) (X : Finset String) :
    ExtVarHypR D Δ Γ T_d τs τs' X := by
  intro j hj _
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  case pos =>
    rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ j hlt
  case neg =>
    rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact ExtSubtypeV.refl_ext _

/-- **Field types are monotone in the arguments of an ADT, for regular-mode extended
    subtyping in `ext(Γ)`**: the extended counterpart of `TypeDecl.fieldTypes_subtype_exists`
    (the existential lifetimes are instantiated with the same `γ⃗` on both sides). -/
theorem TypeDecl.fieldTypes_extSubtype_regular {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} (γs : List (Option Lifetime))
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlen : T_d.typeVars.length = τs.length) (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      ExtSubtypeV D Δ (.ext Γ) (T_d.extAdtMode j .regular) (T_d.tyVarVariance j)
        τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs γs).length),
      ExtSubtype D Δ (.ext Γ) Α .regular (T_d.fieldTypes n αs τs γs)[k]
        ((T_d.fieldTypes n αs' τs' γs)[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  obtain ⟨hcons, hctors, hvar, -, hcall, -, -⟩ := hD.1 T T_d hd
  have hshape : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toShape
  have hok : SubstWfOk D T_d Δ τs τs' :=
    ⟨hD, hlen, hlen.trans hlenτ, fun v hv => (hargs v hv).toL, fun v hv => (hargs' v hv).toL,
      hshape, fun v hv => (hargs v hv).toLayout.closed _,
      fun v hv => (hargs' v hv).toLayout.closed _⟩
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hmem := TypeDecl.ctor_mem hn
  have hwf : WfVariance D .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ hmem _ (List.getElem_mem hk)
  have hwf' : WfVariance D .covariant (T_d.ctorBinders n) ((T_d.ctor n).fields[k]'hk) :=
    WfVariance.extendLfts (γs := T_d.ctorExists n) _ _ (Nat.lt_succ_self _) hwf
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors _ hmem k hk
  have hnd : ((T_d.ctorBinders n).lifetimes.map LftBinder.name).Nodup := by
    simp only [TypeDecl.ctorBinders, List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨hcons.2.2.2.2.2.1, ?_, ?_⟩
    · simpa [Function.comp_def, TypeDecl.ctorExists] using (hcons.2.2.2.1 _ hmem).1
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_map, Function.comp_apply] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      exact (hcons.2.2.2.1 _ hmem).2 _ hb (by simpa [TypeDecl.boundLifetimes] using ha)
  have hpad : ∀ (ls : List (Option Lifetime)) i, i < T_d.lifetimes.length →
      ((T_d.lifetimes.mapIdx (fun i _ => (ls[i]?).getD none) ++ γs)[i]?).getD none =
        (ls[i]?).getD none := by
    intro ls i hi
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
  have hcomp : ∀ i (hi : i < (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).length),
      LftComp Γ ((T_d.ctorBinders n).lftVariance i)
        (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)[i]
        ((T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs)[i]'(by simpa using hi)) := by
    intro i hi
    have hi' : i < (T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs).length := by
      simpa using hi
    by_cases hiL : i < T_d.lifetimes.length
    case pos =>
      have h1 := hpad αs i hiL
      have h2 := hpad αs' i hiL
      rw [List.getElem?_eq_getElem hi, Option.getD_some] at h1
      rw [List.getElem?_eq_getElem hi', Option.getD_some] at h2
      rw [h1, h2]
      have hv : (T_d.ctorBinders n).lftVariance i = T_d.lftVariance i := by
        simp only [TypeDecl.lftVariance, TypeDecl.ctorBinders,
          List.getElem?_append_left hiL]
      rw [hv]
      by_cases hlt : i < αs.length
      case pos =>
        rw [List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem (show i < αs'.length by omega)]
        exact hα i hlt
      case neg =>
        rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (show αs'.length ≤ i by omega)]
        exact LftComp.refl_self
    case neg =>
      have hiL' : T_d.lifetimes.length ≤ i := by omega
      rw [List.getElem_append_right (by simpa using hiL'),
        List.getElem_append_right (by simpa using hiL')]
      simp only [List.length_mapIdx]
      exact LftComp.refl_self
  have hbridge := TypeDecl.lftArg_bridge (T_d := T_d.ctorBinders n) (Γ := Γ) hnd
    (αs := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)
    (αs' := T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs)
    (by simp) hcomp
  refine ExtSubtype.retarget_alpha_ext (Α := ∅) ?_
    (fun β hβ => absurd hβ (Finset.notMem_empty β))
  exact (hwf'.extSubstDeclRegular (hcall.field hmem (List.getElem_mem hk)) hshape hbridge
    (TypeDecl.tyArg_extBridgeR hcons.2.2.2.2.2.2.1 hlenτ hτ _)
    (show SubstWfOkC D (T_d.ctorBinders n) Δ τs τs' from
      SubstWfOkC.of_positional ⟨hok.decls, hok.len, hok.len', hok.args, hok.args',
        hok.shape, hok.closed, hok.closed'⟩ hargs hargs' hcons.2.2.2.2.2.2.1) hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ hmem _ (List.getElem_mem hk))).cov

end BorrowCheck.BC

end
