module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesReal
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFStep490

@[expose] public section

/-! # Existence lemmas inside REAL's coverage obligation (round m69D)

`reports/bc3-wD-m69.md`. `Env.RealCover_m68D` asks, at every unrealized EC state, for a REAL step
lowering a measure. Round m68D proved the step for a mutable borrow of view `some a` related to the
field type only by Dead-Right after a congruent decomposition through loans
(`Env.realDeadMut_loan_m68D`). Here:

* **The generic DEAD-RIGHT-F existence** (`Env.FoldDeadRightAt.of_recheck_m69D`,
  `Env.realDeadRight_m69D`): `Env.FoldDeadRightAt` already allows any view of the rewritten borrow
  and any dead target view; what the earlier lemmas fix is the *re-check* of the field. Given the
  BC forgettability of the borrow (at any index: Forgettable-MutableBorrow does not read it), a dead
  target `&β mut (τ'_p | τ'_c)` well formed, valid and compatible with the borrow, and the BC
  re-check of the field with the borrow's image replaced by the target, the step exists.
* **Case 4 (view `∅`)**: `BC.SubtypeTF.LoanLeafDRO_m69D` (`LoanLeafDR_fnl` at an optional view)
  and `Env.realDeadMut_loanO_m69D`.
* **Case 3 (`deadRes`)**: `BC.SubtypeTF.LoanLeafRes_m69D` (a reserved-borrow target reached by
  Subtype-ReservedBorrow-Right over a Dead-Right leaf) and `Env.realDeadRes_m69D`.

Additive; nothing here is used by the build. -/

namespace BorrowCheck.BC

/-- Proof-only (round m69D): **a Dead-Right leaf below a loan path, at an optional view** (the
    `LoanLeafDR_fnl` of `Reorg/FoldPassNormLoan.lean` with `some a` generalized to `α`, so that a
    borrow of view `∅` is covered). -/
def SubtypeTF.LoanLeafDRO_m69D (D : DeclCtx) (Δ : TyVarCtx) (Θ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (Q' : PathElems) (α : Option Lifetime) (τ_p c : Ty) : Prop :=
  ∃ (Α' : LftSet) (β : Option Lifetime) (τ'_p τ'_c : Ty),
    Ty.LoanAtFP τ Q' (.mutBorrow β τ'_p τ'_c) ∧
    SubtypeTF.OnlyDeadRight D Δ Θ Α' α β τ_p c τ'_p τ'_c ∧
    SubtypeTF D Δ Θ Α' (.mutBorrow α τ_p c) (.mutBorrow β τ'_p τ'_c) ∧
    ∀ w σ', Ty.LoanReplaceFP σ Q' (.mutBorrow α τ_p c) w σ' →
      SubtypeTF D Δ Θ Α' w (.mutBorrow β τ'_p τ'_c) → SubtypeTF D Δ Θ Α σ' τ

/-- The round-m5 form is the instance `α = some a`. -/
theorem SubtypeTF.LoanLeafDR_fnl.toO_m69D {D : DeclCtx} {Δ : TyVarCtx} {Θ : LftCtx}
    {Α : LftSet} {σ τ : Ty} {Q' : PathElems} {a : Lifetime} {τ_p c : Ty}
    (h : SubtypeTF.LoanLeafDR_fnl D Δ Θ Α σ τ Q' a τ_p c) :
    SubtypeTF.LoanLeafDRO_m69D D Δ Θ Α σ τ Q' (some a) τ_p c := h

/-- Proof-only (round m69D): **a `deadRes` leaf below a loan path**. The trans-free `σ ≤ τ`
    decomposes along `Q'` to the leaf `&α mut (τ_p | c) ≤ &α' res τ'_p β τ'_f` at the index `Α'`,
    by Subtype-ReservedBorrow-Right (trans-free form: `≤ &β mut (τ'_f | τ'_p)`, then the
    premise-free retype) over a borrow leaf related only by Subtype-MutableBorrow-Dead-Right (`β`
    dead); with the rebuild of `σ ≤ τ` for any replacement of the leaf typed at the target leaf. -/
def SubtypeTF.LoanLeafRes_m69D (D : DeclCtx) (Δ : TyVarCtx) (Θ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (Q' : PathElems) (α : Option Lifetime) (τ_p c : Ty) : Prop :=
  ∃ (Α' : LftSet) (α' β : Option Lifetime) (τ'_p τ'_f : Ty),
    Ty.LoanAtFP τ Q' (.resBorrow α' τ'_p β τ'_f) ∧
    SubtypeTF.OnlyDeadRight D Δ Θ Α' α β τ_p c τ'_f τ'_p ∧
    SubtypeTF D Δ Θ Α' (.mutBorrow α τ_p c) (.mutBorrow β τ'_f τ'_p) ∧
    ∀ w σ', Ty.LoanReplaceFP σ Q' (.mutBorrow α τ_p c) w σ' →
      SubtypeTF D Δ Θ Α' w (.resBorrow α' τ'_p β τ'_f) → SubtypeTF D Δ Θ Α σ' τ

/-! ### Case 1 (RF): helpers on loan paths -/

/-- Loan paths compose. -/
theorem Ty.LoanAtFP.append_m69D {σ u m : Ty} {P R : PathElems} (h₁ : Ty.LoanAtFP σ P u)
    (h₂ : Ty.LoanAtFP u R m) : Ty.LoanAtFP σ (P ++ R) m := by
  induction h₁ with
  | nil => exact h₂
  | box _ ih => exact .box (ih h₂)
  | tuple hget _ ih => exact .tuple hget (ih h₂)
  | cons hget _ ih => exact .cons hget (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)
  | mutLoan _ ih => exact .mutLoan (ih h₂)
  | shrLoan _ ih => exact .shrLoan (ih h₂)
  | ite0 _ ih => exact .ite0 (ih h₂)
  | ite1 _ ih => exact .ite1 (ih h₂)
  | variants hl hk _ ih => exact .variants hl hk (ih h₂)

/-- A replacement along `P ++ R` splits at the node read at `P`. -/
theorem Ty.LoanReplaceFP.split_m69D {σ σ₁ : Ty} {P : PathElems} (h₁ : Ty.LoanAtFP σ P σ₁) :
    ∀ {R : PathElems} {u w σ' : Ty}, Ty.LoanReplaceFP σ (P ++ R) u w σ' →
      ∃ σ₁', Ty.LoanReplaceFP σ₁ R u w σ₁' ∧ Ty.LoanReplaceFP σ P σ₁ σ₁' σ' := by
  induction h₁ with
  | nil =>
      intro R u w σ' h
      exact ⟨σ', h, .nil⟩
  | box _ ih =>
      intro R u w σ' h
      cases h with
      | box h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .box hr'⟩
  | tuple hget _ ih =>
      intro R u w σ' h
      cases h with
      | tuple hg h' =>
          rw [hget] at hg
          cases hg
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .tuple hget hr'⟩
  | cons hget _ ih =>
      intro R u w σ' h
      cases h with
      | cons hg h' =>
          rw [hget] at hg
          cases hg
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .cons hget hr'⟩
  | mutBorrow _ ih =>
      intro R u w σ' h
      cases h with
      | mutBorrow h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .mutBorrow hr'⟩
  | mutLoan _ ih =>
      intro R u w σ' h
      cases h with
      | mutLoan h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .mutLoan hr'⟩
  | shrLoan _ ih =>
      intro R u w σ' h
      cases h with
      | shrLoan h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .shrLoan hr'⟩
  | ite0 _ ih =>
      intro R u w σ' h
      cases h with
      | ite0 h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .ite0 hr'⟩
  | ite1 _ ih =>
      intro R u w σ' h
      cases h with
      | ite1 h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .ite1 hr'⟩
  | variants hl hk _ ih =>
      intro R u w σ' h
      cases h with
      | variants hl₀ hk₀ h' =>
          rw [hl] at hl₀
          cases hl₀
          rw [hk] at hk₀
          cases hk₀
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .variants hl hk hr'⟩

/-- **Forgettability descends along a loan path** (as `Forgettable.descend`, with the two
    branches of a conditional type), for some index and some `inside` flag. -/
theorem Ty.LoanAtFP.forgettable_m69D {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ {u P m}, Ty.LoanAtFP u P m → ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool},
      u.WellFormed D Δ → Forgettable D Δ Γ Α inside u →
      ∃ (Α' : LftSet) (inside' : Bool), Forgettable D Δ Γ Α' inside' m := by
  intro u P m h
  induction h with
  | nil => exact fun _ hf => ⟨_, _, hf⟩
  | box _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.box_iff.mp hw) hh
  | tuple hget _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih (Ty.WellFormed.tuple_iff.mp hw _ hmem) (hh _ hmem)
  | cons hget _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      exact ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) (hh _ hmem)
  | mutBorrow _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hh.2
  | mutLoan _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.1
  | shrLoan _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.1
  | ite0 _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1 hh.1
  | ite1 _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2 hh.2
  | variants hl hk _ ih =>
      intro Γ Α inside hw hf
      have hh := hf.forgetHead hD hw
      simp only [ForgetHead] at hh
      have hkl := List.getElem?_eq_some_iff.mp hk
      have hwk := (Ty.WellFormed.variants_inv hw).2 _ _ hl _ hkl.1
      rw [hkl.2] at hwk
      exact ih hwk (hh _ (Variants.lookup_mem hl) _ (List.mem_of_getElem? hk))

/-- Proof-only (round m69D): **a borrow leaf below a target-only mutable loan forgotten by
    Subtype-MutableLoan-RightForget** (crate RF). The trans-free `σ ≤ τ` decomposes by congruences
    along `Q'₁` to `σ₁ ≤ mut_loan 'r τ'₁` at the index `Α₁`, related by RightForget (`σ₁ ≤ τ'₁` in
    `kill 'r`, `σ₁` forgettable inside, `hfo`); inside, the borrow leaf `&α mut (τ_p | c)` at `Q'₂`
    of `σ₁` is related in `kill 'r` to the target's borrow `&β mut (t_p | t_c)` (at `Q'₃` of `τ'₁`),
    `β` dead in `kill 'r` (`hlf`, any rule), with the rebuild of `σ₁ ≤ τ'₁` in `kill 'r` for any
    replacement of the leaf typed at the target's borrow (`hreb`). The last component (`hfn`) is
    RightForget's forgettability premise for the leaf replaced by `&∅ mut (t_p | t_c)`: the one
    obligation not read off the old derivation (TRUE-argued when `Q'₂` crosses no mutable borrow,
    `t_c ≤ t_p` in `Θ` and `t_c` forgettable inside; it holds on crate RF, `reports/bc3-wD-m69.md`). -/
def SubtypeTF.RFLeaf_m69D (D : DeclCtx) (Δ : TyVarCtx) (Θ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (Q' : PathElems) (α : Option Lifetime) (τ_p c t_p t_c : Ty) : Prop :=
  ∃ (Q'₁ Q'₂ Q'₃ : PathElems) (Α₁ Α' : LftSet) (σ₁ τ'₁ : Ty) (r : Lifetime)
    (β : Option Lifetime),
    Q' = Q'₁ ++ Q'₂ ∧ Ty.LoanAtFP σ Q'₁ σ₁ ∧ Ty.LoanAtFP σ₁ Q'₂ (.mutBorrow α τ_p c) ∧
    LoanCongrFP D Δ Θ Α σ τ Q'₁ σ₁ (.mutLoan (some r : Option Lifetime) τ'₁) Α₁ ∧
    Forgettable D Δ Θ Α₁ true σ₁ ∧
    Ty.LoanAtFP τ'₁ Q'₃ (.mutBorrow β t_p t_c) ∧ LftDead (Θ.killOpt (some r)) β ∧
    SubtypeTF D Δ (Θ.killOpt (some r)) Α' (.mutBorrow α τ_p c) (.mutBorrow β t_p t_c) ∧
    (∀ w σ₁', Ty.LoanReplaceFP σ₁ Q'₂ (.mutBorrow α τ_p c) w σ₁' →
      SubtypeTF D Δ (Θ.killOpt (some r)) Α' w (.mutBorrow β t_p t_c) →
      SubtypeTF D Δ (Θ.killOpt (some r)) Α₁ σ₁' τ'₁) ∧
    (∀ σ₁', Ty.LoanReplaceFP σ₁ Q'₂ (.mutBorrow α τ_p c) (.mutBorrow none t_p t_c) σ₁' →
      Forgettable D Δ Θ Α₁ true σ₁')

/-- **What the RF leaf gives the generic DEAD-RIGHT-F lemma** (proved): the leaf is forgettable in
    `Θ` (descent of RightForget's premise along `Q'₂`), compatible with `&∅ mut (t_p | t_c)`, the
    target `&β mut (t_p | t_c)` is a node of `τ` along `Q'₁ ++ loan :: Q'₃`, and the field
    re-checks with the leaf replaced by `&∅ mut (t_p | t_c)`: inside, by Subtype-MutableBorrow
    (`β` dead in `kill 'r`, so `∅ ≥ β`; promise and current reflexive), then RightForget, then the
    congruent prefix. -/
theorem SubtypeTF.RFLeaf_m69D.facts {D : DeclCtx} {Δ : TyVarCtx} {Θ : LftCtx} {Α : LftSet}
    {σ τ : Ty} {Q' : PathElems} {α : Option Lifetime} {τ_p c t_p t_c : Ty}
    (hD : D.WellFormed) (hwσ : σ.WellFormed D Δ) (hwτ : τ.WellFormed D Δ)
    (h : SubtypeTF.RFLeaf_m69D D Δ Θ Α σ τ Q' α τ_p c t_p t_c) :
    (∃ Α'', Forgettable D Δ Θ Α'' false (.mutBorrow α τ_p c)) ∧
      Compat D (.mutBorrow α τ_p c) (.mutBorrow (none : Option Lifetime) t_p t_c) ∧
      (∃ (Q'' : PathElems) (β : Option Lifetime), Ty.LoanAtFP τ Q'' (.mutBorrow β t_p t_c)) ∧
      ∀ σ', Ty.LoanReplaceFP σ Q' (.mutBorrow α τ_p c) (.mutBorrow none t_p t_c) σ' →
        SubtypeTF D Δ Θ Α σ' τ := by
  obtain ⟨Q'₁, Q'₂, Q'₃, Α₁, Α', σ₁, τ'₁, r, β, rfl, hσ₁, hσ₂, hcg, hfo, hτ₃, hβ, hlf, hreb,
    hfn⟩ := h
  have hwσ₁ := hσ₁.wellFormed hwσ
  have hwN := hσ₂.wellFormed hwσ₁
  obtain ⟨Α'', ins, hfN⟩ := hσ₂.forgettable_m69D hD hwσ₁ hfo
  obtain ⟨hkf, hcf⟩ := Forgettable.mutBorrow_inv hD hwN hfN
  have hτQ : Ty.LoanAtFP τ (Q'₁ ++ .loan :: Q'₃) (.mutBorrow β t_p t_c) :=
    hcg.tgt.append_m69D (.mutLoan hτ₃)
  obtain ⟨-, hwp, -, -⟩ := Ty.WellFormed.mutBorrow_iff.mp (hτQ.wellFormed hwτ)
  refine ⟨⟨Α'', .mutBorrow rfl hkf hcf⟩,
    .trans (hlf.toSubtype.toCompat hD hwN) (.mutBorrow rfl rfl .refl .refl),
    ⟨_, β, hτQ⟩, fun σ' hrep => ?_⟩
  obtain ⟨σ₁', hr₂, hr₁⟩ := Ty.LoanReplaceFP.split_m69D hσ₁ hrep
  have hleaf : SubtypeTF D Δ (Θ.killOpt (some r)) Α' (.mutBorrow (none : Option Lifetime) t_p t_c)
      (.mutBorrow β t_p t_c) :=
    .mutBorrow rfl rfl (LftLe.deadLe hβ) (.refl rfl) (.refl rfl) hwp
  exact hcg.replace hr₁ (.mutLoanRightForget rfl rfl (hreb _ _ hr₂ hleaf) (hfn _ hr₂))

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The generic DEAD-RIGHT-F existence -/

/-- **A node of a folded field's type, reached along a loan path, is well formed and valid**
    (read off the folded value's well-formedness and the binding's validity, as in
    `Env.FoldDeadRightAt.of_loanLeaf`). -/
theorem Env.fieldNode_wf_valid_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q' : BC.PathElems} {t : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτQ : BC.Ty.LoanAtFP (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' t) :
    t.WellFormed D Δ.toBC ∧ BC.Ty.ValidLifetimes (Env.hctx Γ Ω) t := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK
  cases hT.unique hT'
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt (Env.hctx Γ Ω) γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q₀⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  exact ⟨hτQ.wellFormed hτkwf, hτQ.allValid hτf⟩

/-- **The generic DEAD-RIGHT-F existence** (round m69D). The mutable borrow
    `M = MB(ℓ, α₀, α, τ_p_0, τ_p, w)` (any view `α`) at the loan path `Q` of the field `k` of a
    folded value of the current binding `i` is rewritten into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some M)`
    when: `β` is dead in `Γ^Ω`; `&β mut (τ'_p | τ'_c)` is well formed, valid and compatible with
    `M`'s image; `M`'s image is BC-forgettable at some index (Forgettable-MutableBorrow's premises do
    not read it); and the field re-checks against its declared type with `M`'s image replaced by
    `&β mut (τ'_p | τ'_c)` (`hre`). Round m493B: also the located write of the dead borrow (the
    data `Env.stepFF_of_write_m493B` reads). -/
theorem Env.FoldDeadRightAt.of_recheckW_m493B {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Α'' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' (.mutBorrow α τ_p w.toBC)
        (.mutBorrow β τ'_p τ'_c) σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) ∧ (∃ nv, Write root Q₀ nv out) ∧
      Read out (Q₀ ++ .field k :: Q)
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) ∧
      Write root (Q₀ ++ .field k :: Q)
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK₀
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hσQ := hsQ.read_toBC hrM
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  have hwN := hσQ.wellFormed hfwf
  -- the node's forgettability is index-free
  obtain ⟨hkf, hcf⟩ := BC.Forgettable.mutBorrow_inv hD hwN hfB
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrM⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q)
      false (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC := by
    rw [hCto]
    exact .mutBorrow rfl hkf hcf.change_alpha_inside
  have hrAll : Read root (Q₀ ++ .field k :: Q) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrM)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: Q⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: Q := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2,
      (Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hτw
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hτv
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q) := by
    unfold Value.WellFormed
    exact ⟨hpc, hβ, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrM (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hsQ.write_toBC hrM hwP
  rw [hCto] at hrep
  have hre' : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] :=
    hre _ (by simpa only [Value.toBC] using hrep)
  have hhard : ∀ P' S y, Q = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅ := by
    intro P' S y hPS hy
    by_cases hS : S = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrM
      rfl
    · exact hsQ.hardInit_strict P' S hPS hS hy
  exact ⟨out, ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', ℓ, α₀, α, τ_p_0,
    τ_p, w, β, τ'_p, τ'_c, hget, hQ₀, hrK, hwK, hsQ.loanSpine, hrM, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hβ (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre', rfl⟩, ⟨_, hwK⟩,
    (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK).readback,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK⟩

/-- **The generic DEAD-RIGHT-F existence** (round m69D; since round m493B the projection of
    `Env.FoldDeadRightAt.of_recheckW_m493B`, which also exposes the located write). -/
theorem Env.FoldDeadRightAt.of_recheck_m69D {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Α'' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' (.mutBorrow α τ_p w.toBC)
        (.mutBorrow β τ'_p τ'_c) σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) ∧ (∃ nv, Write root Q₀ nv out) ∧
      Read out (Q₀ ++ .field k :: Q)
        (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) := by
  obtain ⟨out, hat, hnv, hrd, -⟩ := Env.FoldDeadRightAt.of_recheckW_m493B hwf hhw hget hQ₀ hrK hk
    hsQ hrM hβ hτw hτv hfB hcomp hre
  exact ⟨out, hat, hnv, hrd⟩

/-- **The generic DEAD-RIGHT-F existence as a REAL step**: under the hypotheses of
    `Env.FoldDeadRightAt.of_recheck_m69D` in the current frame, a REAL step (`Reorg`,
    `Env.RealState_m68D`, the relation, `openMbCount` lowered) after which every path strictly below
    the written dead borrow is landed. -/
theorem Env.realDeadRight_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Α'' : BC.LftSet}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' (.mutBorrow α τ_p w.toBC)
        (.mutBorrow β τ'_p τ'_c) σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount ∧
      ∃ (x' : String) (root' : Value) (N : PathElems), Ω'.bindings[i]? = some (.named x', root') ∧
        ∀ (e : PathElem) (R : PathElems) (a : Lifetime) (E : Env),
          root'.LandedAt D E (N ++ e :: R) a := by
  obtain ⟨out, hat, -⟩ := Env.FoldDeadRightAt.of_recheck_m69D hs.1 hs.2.1 hget hQ₀ hrK hk hsQ
    hrM hβ hτw hτv hfB hcomp hre
  obtain ⟨hr, hs', hrel, hlt⟩ := (hat.toStep hcur).realStep_m68D hs
  exact ⟨_, hr, hs', hrel, hlt, hat.landed_below_m68D⟩

/-! ## Case 4: a loan-spine borrow of view `∅` (any view) -/

/-- The image of the rewritten borrow is a well-formed BC type (read off the field's
    well-formedness). -/
theorem Env.loanLeaf_wf_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d', -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hσQ := hsQ.read_toBC hrM
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  exact hσQ.wellFormed hfwf

/-- **Case 4 (round m69D): `deadMut` below loan spines at any view, `∅` included.** As
    `Env.realDeadMut_loan_m68D`, with the leaf borrow of optional view `α`
    (`BC.SubtypeTF.LoanLeafDRO_m69D`): the step rewrites it into the field type's dead borrow. -/
theorem Env.realDeadMut_loanO_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.LoanLeafDRO_m69D D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' α τ_p w.toBC) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount ∧
      ∃ (x' : String) (root' : Value) (N : PathElems), Ω'.bindings[i]? = some (.named x', root') ∧
        ∀ (e : PathElem) (R : PathElems) (a : Lifetime) (E : Env),
          root'.LandedAt D E (N ++ e :: R) a := by
  obtain ⟨Α', β, τ'_p, τ'_c, hτQ, hodr, hleaf, hreb⟩ := hdr
  have hwN := Env.loanLeaf_wf_m69D hs.1 hget hQ₀ hrK hk hsQ hrM
  obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwN hleaf hodr
  obtain ⟨hτw, hτv⟩ := Env.fieldNode_wf_valid_m69D hs.1 hget hQ₀ hrK hT hk' hτQ
  exact Env.realDeadRight_m69D hs hcur hget hQ₀ hrK hk hsQ hrM hodr.1 hτw hτv hfB hcomp
    fun σ' hrep T_d' hT' hk'' => by
      cases hT.unique hT'
      exact (hreb _ _ hrep (.refl rfl)).toSubtype

/-! ## Case 3: `deadRes` -/

/-- **Case 3 (round m69D): `deadRes`.** A mutable borrow at a loan path of a folded field, whose
    field type reaches a reserved-borrow type `&α' res τ'_p β τ'_f` at the borrow's position by
    Subtype-ReservedBorrow-Right over a Dead-Right leaf (`BC.SubtypeTF.LoanLeafRes_m69D`; `β` dead,
    shape `deadRes` of `HidAt_m61D`), is rewritten by DEAD-RIGHT-F into
    `DMB(β, τ'_f, τ'_f, τ'_p, τ'_p, some M)`, whose image `&β mut (τ'_f | τ'_p)` re-checks against
    the reserved-borrow type by Subtype-ReservedBorrow-Right (no premise). -/
theorem Env.realDeadRes_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.LoanLeafRes_m69D D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' α τ_p w.toBC) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount ∧
      ∃ (x' : String) (root' : Value) (N : PathElems), Ω'.bindings[i]? = some (.named x', root') ∧
        ∀ (e : PathElem) (R : PathElems) (a : Lifetime) (E : Env),
          root'.LandedAt D E (N ++ e :: R) a := by
  obtain ⟨Α', α', β, τ'_p, τ'_f, hτQ, hodr, hleaf, hreb⟩ := hdr
  have hwN := Env.loanLeaf_wf_m69D hs.1 hget hQ₀ hrK hk hsQ hrM
  obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwN hleaf hodr
  obtain ⟨hrw, hrv⟩ := Env.fieldNode_wf_valid_m69D hs.1 hget hQ₀ hrK hT hk' hτQ
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hrw
  obtain ⟨-, hβv, hpv, hfv⟩ := BC.Ty.ValidLifetimes_resBorrow.mp hrv
  have hτw : (BC.Ty.mutBorrow β τ'_f τ'_p).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨BC.Compat.symm hpf, hwf', hwp, hβc⟩
  have hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_f τ'_p) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hβv, hfv, hpv⟩
  exact Env.realDeadRight_m69D hs hcur hget hQ₀ hrK hk hsQ hrM hodr.1 hτw hτv hfB hcomp
    fun σ' hrep T_d' hT' hk'' => by
      cases hT.unique hT'
      exact (hreb _ _ hrep (.resBorrowRight rfl (.refl rfl) hwf')).toSubtype

/-! ## Case 1: a borrow below a target-only mutable loan forgotten by RightForget (crate RF) -/

/-- The BC view of a field of a folded value of a binding is well formed. -/
theorem Env.field_toBC_wf_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length) :
    vs[k].toBC.WellFormed D Δ.toBC := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d', -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK
  exact ((Values.WellFormed.get hvs k hk).weak hD).toBCWF

/-- **Case 1 (round m69D): RF.** A mutable borrow at a loan path of a folded field, whose field
    typing forgets a target-only mutable loan `mut_loan 'r` above it by
    Subtype-MutableLoan-RightForget and relates it, in `kill 'r`, to a borrow type
    `&β mut (t_p | t_c)` with `β` dead there (`BC.SubtypeTF.RFLeaf_m69D`; shape `deadMut` reached
    through `mutLoanL` in `HidAt_m61D`), is rewritten by DEAD-RIGHT-F into
    `DMB(∅, t_p, t_p, t_c, t_c, some M)`: the view `∅` is dead in `Γ^Ω` (the LLBCα rule is judged
    in `Γ^Ω`, not in `kill 'r`), the target's own views make the inner re-check reflexive. -/
theorem Env.realRightForget_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {t_p t_c : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.RFLeaf_m69D D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' α τ_p w.toBC t_p t_c) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      Ω'.openMbCount < Ω.openMbCount ∧
      ∃ (x' : String) (root' : Value) (N : PathElems), Ω'.bindings[i]? = some (.named x', root') ∧
        ∀ (e : PathElem) (R : PathElems) (a : Lifetime) (E : Env),
          root'.LandedAt D E (N ++ e :: R) a := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hwτ, -⟩ := Env.fieldNode_wf_valid_m69D hs.1 hget hQ₀ hrK hT hk' .nil
  have hwσ := Env.field_toBC_wf_m69D hs.1 hget hQ₀ hrK hk
  obtain ⟨⟨Α'', hfB⟩, hcomp, ⟨Q'', β, hτQ⟩, hre⟩ := hdr.facts hD hwσ hwτ
  obtain ⟨hτw, hτv⟩ := Env.fieldNode_wf_valid_m69D hs.1 hget hQ₀ hrK hT hk' hτQ
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hτw
  obtain ⟨-, hpv, hcv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hτv
  have hτw' : (BC.Ty.mutBorrow (none : Option Lifetime) t_p t_c).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp⟩
  have hτv' : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow (none : Option Lifetime) t_p t_c) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨by simp, hpv, hcv⟩
  exact Env.realDeadRight_m69D hs hcur hget hQ₀ hrK hk hsQ hrM (.emptyDead rfl) hτw' hτv' hfB
    hcomp fun σ' hrep T_d' hT' hk'' => by
      cases hT.unique hT'
      exact (hre σ' hrep).toSubtype

/-! ## Case 5: the `bot` wrap (promise half, crate PAB2) -/

/- `Value.read_botSome_m69D` moved unchanged to `Reorg/EndLifetimes/ExitWrapStep.lean` (round m348A). -/

/-- **Case 5 (round m69D): the `bot` wrap as a REAL step.** The node `N` at the loan path `Q` of
    the field `k` of a folded value of the current binding `i`, whose image the field typing relates
    to a type-level `⊥A` (Subtype-Bot: `hfB` the forgettability at `N`'s index, `hcomp` the
    compatibility), is wrapped into the value-level `⊥(some N) A` by LLBCα Subtype-Bot; the field
    re-checks with `N`'s image replaced by `⊥A` (`hre`; for a congruent decomposition, by the rebuild
    with the reflexive leaf `⊥A ≤ ⊥A`). The step is a `Env.FoldFieldRewrite`, keeps
    `Env.RealState_m68D` and the relation; it lowers `openMbCount` when `N` holds an open borrow
    (`hN`), and afterwards every path through the wrapper is off the folded spine (so no borrow below
    it is exposed: the promise half of REAL). -/
theorem Env.realBotWrap_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {N : Value} {A : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrN : Read vs[k] Q N)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q) false N.toBC)
    (hcomp : BC.Compat D N.toBC A) (hA : A.WellFormed D Δ.toBC)
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' N.toBC (.bot A) σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.FoldFieldRewrite D Δ Γ N (.bot (some N) A) Ω Ω' ∧ Reorg D Δ Γ Ω Γ Ω' ∧
      Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      (0 < N.openMbCount → Ω'.openMbCount < Ω.openMbCount) ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Read root' (Q₀ ++ .field k :: Q) (.bot (some N) A) ∧
        ∀ R, ¬ root'.FoldedSpineAlong (Q₀ ++ .field k :: Q ++ .bot :: R) := by
  have hwf := hs.1
  have hhw := hs.2.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: Q) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: Q⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hPf := Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: Q := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB hHLN hancN
  have hcompT : CompatType D N A := by
    unfold CompatType
    exact hcomp
  have hxwf : (Value.bot (some N) A).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] Q) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hA⟩
  have hxal : (Value.bot (some N) A).AllValidLifetimes Γh := by
    unfold Value.AllValidLifetimes
    exact halN
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.bot (some N) A)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hsQ.write_toBC hrN hwP
  have hFR : Env.FoldFieldRewrite D Δ Γ N (.bot (some N) A) Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', hcur, hget, hQ₀, hrK, hwK,
      hsQ.loanSpine, hrN, hwP, fun _ => .bot rfl rfl (.refl rfl) hforg hcompT, hxwf, hxal,
      hre _ (by simpa only [Value.toBC] using hrep), rfl⟩
  have hre' := hFR.reorg hwf hhw hs.2.2.1 hs.2.2.2.1 (fun hr => Value.read_botSome_m69D hr)
    fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩
  obtain ⟨hr, hs', hrel⟩ := hFR.realStep_m68D hs hre'
    fun r hr => by simpa [Value.resFalseLoans] using hr
  refine ⟨_, hFR, hr, hs', hrel, fun hN => ?_, out, ?_, ?_, fun R hsp => ?_⟩
  · have hlt : out.openMbCount < root.openMbCount := by
      have hbQ : PathElem.bot ∉ Q₀ := hQ₀.var_bot_not_mem.2
      have hbP : PathElem.bot ∉ Q := hPf.var_bot_not_mem.2
      have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ₀)
      have h2 := hwP.openMbCount_add hrN hbP (Value.FoldedSpineAlong.noVml hPf)
      have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
      simp only [Value.openMbCount] at h1 h2
      omega
    exact Env.openMbCount_update_lt hget hlt
  · rw [Env.bindings_update Ω i out hget]
    simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
  · exact (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
      hwK).readback
  · have hb := hsp.var_bot_not_mem.2
    simp at hb

/-! ## Case 2 (TA): the header retarget of a nested fold, then DEAD-RIGHT-F inside it -/

/-- The coerced lifetime arguments of an ADT type are their `ofOpt` images. -/
theorem adtCoe_m69D (T : String) (αs : List (Option Lifetime)) (τs : List BC.Ty) :
    (BC.Ty.adt T αs τs) = BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs := by
  congr 1
  induction αs with
  | nil => rfl
  | cons a αs ih =>
      simp only [List.map_cons, ← ih]
      simp

/-- **The header retarget of a folded value, fields kept** (value-level Subtype-Adt folded→folded):
    given BC Subtype-Adt between the headers (at every index), compatible well-formed new type
    arguments and the fields re-checked at the new arguments (in `Γ.kill ζ`), the retargeted value
    is well formed at the same index and is an LLBCα subtype of the old one for every loan set. -/
theorem Value.foldedRetarget_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α)
    (hlen : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlen ▸ hj)))
    (hhdr : ∀ Α', BC.Subtype D Δ.toBC Γ Α' (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs.map BC.LftVar.ofOpt) τs'))
    (hwτ : ∀ τ ∈ τs', τ.WellFormed D Δ.toBC)
    (hfld : ∀ T_d, D.HasTypeDecl T T_d → ∀ k (hk : k < vs.length)
      (hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length),
      BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α vs[k].toBC
        (T_d.fieldTypesExists n αs τs' (ηs.map some))[k]) :
    (Value.adt T n false (some (αs, θ₀)) τs' vs ηs ζ φ).WellFormed D Δ Γ Α ∧
      ∀ Λ, Subtype D Δ Γ Α Λ (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
        (Value.adt T n false (some (αs, θ₀)) τs' vs ηs ζ φ) := by
  obtain ⟨T_d, hT, hshape, hα, hτs, hnlt, hcons, hncons, hlenF, -, -, hvs, -⟩ := hwf
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlenF
  have hlenF' : vs.length = (T_d.fieldTypesExists n αs τs' (ηs.map some)).length := by
    rw [BC.TypeDecl.length_fieldTypesExists]
    rw [BC.TypeDecl.length_fieldTypesExists] at hlenF
    exact hlenF
  constructor
  · refine ⟨T_d, hT, hshape, fun as' θ' h => ?_, hlen ▸ hτs, hnlt, hcons, hncons, ?_, ?_, ?_,
      hvs, hwτ⟩
    · cases h
      obtain ⟨h1, h2, h3, h4⟩ := hα αs θ₀ rfl
      exact ⟨h1, h2, h3, BC.SharedSubtype.trans hD h3 h4 (hhdr ∅).toShared⟩
    · simpa only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] using hlenF'
    · intro k hk hk'
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hk' ⊢
      unfold CompatType
      exact (hfld T_d hT k hk hk').toCompat hD ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
    · intro _ k hk hk'
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hk' ⊢
      exact hfld T_d hT k hk hk'
  · intro Λ
    refine .adt rfl rfl hshape hshape hlen hc
      (fun as θ as' θ' h₀ h₁ => by
        cases h₀
        cases h₁
        refine ⟨rfl, ?_⟩
        rw [adtCoe_m69D, adtCoe_m69D]
        exact hhdr Α)
      (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h) rfl
      (fun k _ => .refl rfl) ?_
    intro _
    refine ⟨T_d, αs, θ₀, rfl, fun h => absurd h (by simp), hT, (hα αs θ₀ rfl).1, hnlt,
      (hncons rfl).1, ?_⟩
    intro σ he k hk hk'
    subst he
    simpa only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types, List.getElem_map] using
      hfld T_d hT k hk (by
        simpa only [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.types,
          List.length_map] using hk')

/-- What a read of a retargeted folded value finds: the value itself (no borrow) or a node of the
    old value (the fields are kept). -/
theorem Value.read_retarget_m69D {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {y : Value} {R : PathElems}
    (hr : Read (.adt T n false h τs' vs ηs ζ φ) R y) :
    ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
      (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨
      ∃ R', Read (.adt T n false h τs vs ηs ζ φ) R' y := by
  cases R with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .inl ⟨(fun _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
  | cons e R =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      cases e with
      | field f =>
          simp only [Value.childAt] at hc
          exact .inr ⟨.field f :: R, Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hrc⟩⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **Case 2 (TA), first step (round m69D): the header retarget of a nested fold as a REAL step.**
    The folded value `N = T₂⟨αs₂, τs₂⟩{ws}` (anchor-free: `ζ₂`) at the loan path `Q` of the field `k`
    of a folded value of the current binding `i` is retargeted to the type arguments `τs₂'`, its
    fields kept (value-level Subtype-Adt folded→folded, `Value.foldedRetarget_m69D`), when the BC
    headers are related (at every index), the new arguments are compatible, well formed and valid,
    `N`'s fields re-check at the new arguments (`hfld`, at `N`'s index), and the enclosing field
    re-checks with `N`'s image replaced by the new header (`hre`). The step is a
    `Env.FoldFieldRewrite` keeping `Env.RealState_m68D` and the relation; afterwards the retargeted
    fold is read at the same path. Crate TA: `N = w`, `τs₂' = [&∅ mut (B | B)]` (the argument of
    `Out`'s field type), and then DEAD-RIGHT-F inside `w` (the field `p ≤ &∅ mut (B | B)` by
    Dead-Right: `Env.realDeadMut_loanO_m69D` with `w` as the folded value) realizes the subject. -/
theorem Env.realNestedRetarget_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {ζ₂ : Option Lifetime}
    {φ₂ : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q')
    (hrN : Read vs[k] Q (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂))
    (hlen : τs₂.length = τs₂'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlen ▸ hj)))
    (hhdr : ∀ Α', BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α'
      (.adt T₂ (αs₂.map BC.LftVar.ofOpt) τs₂) (.adt T₂ (αs₂.map BC.LftVar.ofOpt) τs₂'))
    (hwτ : ∀ τ ∈ τs₂', τ.WellFormed D Δ.toBC)
    (hvτ : ∀ τ ∈ τs₂', τ.ValidLifetimes (Env.hctx Γ Ω))
    (hfld : ∀ T_d, D.HasTypeDecl T₂ T_d → ∀ j (hj : j < ws.length)
      (hj' : j < (T_d.fieldTypesExists n₂ αs₂ τs₂' (ηs₂.map some)).length),
      BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ₂)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q)
        ws[j].toBC (T_d.fieldTypesExists n₂ αs₂ τs₂' (ηs₂.map some))[j])
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q'
        (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂).toBC
        (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂' ws ηs₂ ζ₂ φ₂).toBC σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.FoldFieldRewrite D Δ Γ (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂)
        (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂' ws ηs₂ ζ₂ φ₂) Ω Ω' ∧
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Read root' (Q₀ ++ .field k :: Q) (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂' ws ηs₂ ζ₂ φ₂) := by
  have hwf := hs.1
  have hhw := hs.2.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: Q) (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have halN : (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  obtain ⟨hxwf, hleaf⟩ := Value.foldedRetarget_m69D hD hnwf hlen hc hhdr hwτ hfld
  have hxal : (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂' ws ηs₂ ζ₂ φ₂).AllValidLifetimes Γh := by
    obtain ⟨h1, -, h3, h4, h5⟩ := halN
    exact ⟨h1, hvτ, h3, h4, h5⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂' ws ηs₂ ζ₂ φ₂)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hsQ.write_toBC hrN hwP
  have hFR : Env.FoldFieldRewrite D Δ Γ (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂)
      (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂' ws ηs₂ ζ₂ φ₂) Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', hcur, hget, hQ₀, hrK, hwK,
      hsQ.loanSpine, hrN, hwP, hleaf, hxwf, hxal, hre _ hrep, rfl⟩
  have hre' := hFR.reorg hwf hhw hs.2.2.1 hs.2.2.2.1 (fun hr => Value.read_retarget_m69D hr)
    fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩
  obtain ⟨hr, hs', hrel⟩ := hFR.realStep_m68D hs hre'
    fun r hr => by simpa [Value.resFalseLoans] using hr
  refine ⟨_, hFR, hr, hs', hrel, out, ?_, ?_⟩
  · rw [Env.bindings_update Ω i out hget]
    simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
  · exact (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
      hwK).readback

/-! ## The DEAD-RIGHT-F instances, and the selection obligation -/

/-- Proof-only (round m69D): **a DEAD-RIGHT-F instance at the path `N` of the binding `i`**: the
    hypotheses of the generic `Env.FoldDeadRightAt.of_recheck_m69D`, the borrow read at
    `N = Q₀ ++ field k :: Q`. Round m493B: the field's re-check is at the CHOSEN index
    `Env.foldIdx_m490B` (`∅` under R10.3, the fold's value index otherwise), so the step carries
    its R10.3 data. Cases 1, 3 and 4 produce one (`Env.DRInstance_m69D.of_loanO`,
    `.of_res`, `.of_rf`). -/
def Env.DRInstance_m69D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (N : PathElems) : Prop :=
  ∃ (x : String) (root : Value) (Q₀ : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (Q : PathElems)
    (Q' : BC.PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Α'' : BC.LftSet),
    N = Q₀ ++ .field k :: Q ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q₀ ∧ Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    vs[k].SLPathFP Q Q' ∧ Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    BC.LftDead (Env.hctx Γ Ω) β ∧ (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC ∧
    BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c) ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false (.mutBorrow α τ_p w.toBC) ∧
    BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c) ∧
    ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' (.mutBorrow α τ_p w.toBC)
        (.mutBorrow β τ'_p τ'_c) σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Env.foldIdx_m490B D Δ Γ Ω root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **A DEAD-RIGHT-F instance gives a REAL step realizing every subject strictly below it**
    (proved): a current-frame DEAD-RIGHT-F step (`Env.FoldDeadRightStep`, so a step of the class
    `dr` of `Env.RealStepClass_m68D`), a `Reorg` keeping `Env.RealState_m68D` and the relation,
    lowering `openMbCount`, after which every path of the binding strictly below `N` is landed. -/
theorem Env.DRInstance_m69D.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {N : PathElems} (hs : Env.RealState_m68D D Δ Γ Ω) (hcur : i < Ω.curFrame.bindings.length)
    (h : Env.DRInstance_m69D D Δ Γ Ω i N) :
    ∃ Ω', Env.FoldDeadRightStep D Δ Γ Ω Ω' ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') ∧ Reorg D Δ Γ Ω Γ Ω' ∧
      Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount ∧
      ∃ (x : String) (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        ∀ (e : PathElem) (R : PathElems) (a : Lifetime) (E : Env),
          root'.LandedAt D E (N ++ e :: R) a := by
  obtain ⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, Q', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, Α'', rfl, hget, hQ₀, hrK, hsQ, hrM, hβ, hτw, hτv, hfB, hcomp, hre⟩ := h
  obtain ⟨out, hat, -, hread, hwAll⟩ := Env.FoldDeadRightAt.of_recheckW_m493B hs.1 hs.2.1 hget
    hQ₀ hrK hk hsQ hrM hβ hτw hτv hfB hcomp
    fun σ' hrep T_d hT hk' => Env.foldIdx_up_m490B (hre σ' hrep T_d hT hk')
  have hst := hat.toStep hcur
  obtain ⟨hr, hs', hrel, hlt⟩ := hst.realStep_m68D hs
  refine ⟨_, hst, fun hff => Env.stepFF_of_write_m493B hk hget hrK hsQ.loanSpine hrM hwAll rfl
    (fun hN => by simpa only [Value.FFAR] using hN) fun f' hwP T_d hT hk' => ?_, hr, hs', hrel,
    hlt, x, out, ?_, fun e R a E => Value.landedAt_below_deadMut_m68D hread⟩
  · have hrep := hsQ.write_toBC hrM hwP
    simp only [Value.toBC] at hrep
    have h0 := hre _ hrep T_d hT hk'
    rw [Env.foldIdx_ff_m490B hff] at h0
    exact h0
  rw [Env.bindings_update Ω i out hget]
  simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]

/-- Case 4 produces an instance. -/
theorem Env.DRInstance_m69D.of_loanO {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.LoanLeafDRO_m69D D Δ.toBC (Env.hctx Γ Ω)
      (Env.foldIdx_m490B D Δ Γ Ω root Q₀) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' α τ_p w.toBC) :
    Env.DRInstance_m69D D Δ Γ Ω i (Q₀ ++ .field k :: Q) := by
  obtain ⟨Α', β, τ'_p, τ'_c, hτQ, hodr, hleaf, hreb⟩ := hdr
  have hwN := Env.loanLeaf_wf_m69D hwf hget hQ₀ hrK hk hsQ hrM
  obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwN hleaf hodr
  obtain ⟨hτw, hτv⟩ := Env.fieldNode_wf_valid_m69D hwf hget hQ₀ hrK hT hk' hτQ
  exact ⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, Q', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, Α', rfl, hget, hQ₀, hrK, hsQ, hrM, hodr.1, hτw, hτv, hfB, hcomp,
    fun σ' hrep T_d' hT' hk'' => by
      cases hT.unique hT'
      exact (hreb _ _ hrep (.refl rfl)).toSubtype⟩

/-- Case 3 produces an instance. -/
theorem Env.DRInstance_m69D.of_res {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.LoanLeafRes_m69D D Δ.toBC (Env.hctx Γ Ω)
      (Env.foldIdx_m490B D Δ Γ Ω root Q₀) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' α τ_p w.toBC) :
    Env.DRInstance_m69D D Δ Γ Ω i (Q₀ ++ .field k :: Q) := by
  obtain ⟨Α', α', β, τ'_p, τ'_f, hτQ, hodr, hleaf, hreb⟩ := hdr
  have hwN := Env.loanLeaf_wf_m69D hwf hget hQ₀ hrK hk hsQ hrM
  obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwN hleaf hodr
  obtain ⟨hrw, hrv⟩ := Env.fieldNode_wf_valid_m69D hwf hget hQ₀ hrK hT hk' hτQ
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hrw
  obtain ⟨-, hβv, hpv, hfv⟩ := BC.Ty.ValidLifetimes_resBorrow.mp hrv
  exact ⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, Q', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_f, τ'_p, Α', rfl, hget, hQ₀, hrK, hsQ, hrM, hodr.1,
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨BC.Compat.symm hpf, hwf', hwp, hβc⟩,
    BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hβv, hfv, hpv⟩, hfB, hcomp,
    fun σ' hrep T_d' hT' hk'' => by
      cases hT.unique hT'
      exact (hreb _ _ hrep (.resBorrowRight rfl (.refl rfl) hwf')).toSubtype⟩

/-- Case 1 produces an instance. -/
theorem Env.DRInstance_m69D.of_rf {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {t_p t_c : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.RFLeaf_m69D D Δ.toBC (Env.hctx Γ Ω)
      (Env.foldIdx_m490B D Δ Γ Ω root Q₀) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q' α τ_p w.toBC t_p t_c) :
    Env.DRInstance_m69D D Δ Γ Ω i (Q₀ ++ .field k :: Q) := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hwτ, -⟩ := Env.fieldNode_wf_valid_m69D hwf hget hQ₀ hrK hT hk' .nil
  have hwσ := Env.field_toBC_wf_m69D hwf hget hQ₀ hrK hk
  obtain ⟨⟨Α'', hfB⟩, hcomp, ⟨Q'', β, hτQ⟩, hre⟩ := hdr.facts hD hwσ hwτ
  obtain ⟨hτw, hτv⟩ := Env.fieldNode_wf_valid_m69D hwf hget hQ₀ hrK hT hk' hτQ
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hτw
  obtain ⟨-, hpv, hcv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hτv
  exact ⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, Q', ℓ, α₀, α, τ_p_0, τ_p, w,
    (none : Option Lifetime), t_p, t_c, Α'', rfl, hget, hQ₀, hrK, hsQ, hrM, .emptyDead rfl,
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp⟩,
    BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨by simp, hpv, hcv⟩, hfB, hcomp,
    fun σ' hrep T_d' hT' hk'' => by
      cases hT.unique hT'
      exact (hre σ' hrep).toSubtype⟩

/-- **The selection obligation, DEAD-RIGHT-F part** (round m69D; the inverse of m61's closure
    `hidAt_subtype_m61D`, restricted to the shapes DEAD-RIGHT-F realizes). Every hidden landing
    subject of a named binding of the current frame that is not landed lies strictly below a
    DEAD-RIGHT-F instance of the same binding. Verdict: **FALSE as a global statement** (crate R1:
    a `resAct` subject is realized by D-RES; crate TA: the nested fold must first be retargeted,
    `Env.realNestedRetarget_m69D`); it is the slice of the full selection for states whose hiding
    shapes are all `deadMut` / `deadRes` / RF leaves (`reports/bc3-wD-m69.md` checkpoint 5 lists
    the cases of the full selection with their verdicts). -/
def Env.RealSelectDR_m69D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P a →
    i < Ω.curFrame.bindings.length → a ∈ Ω.hidden → ¬ root.LandedAt D Ω P a →
    ∃ (N : PathElems) (e : PathElem) (R : PathElems), P = N ++ e :: R ∧
      Env.DRInstance_m69D D Δ Γ Ω i N

/-- **The hidden phase of REAL from the DEAD-RIGHT-F selection** (proved): if along the run every
    unrealized state satisfies `Env.RealSelectDR_m69D`, the hidden phase reaches
    `Env.HiddenRealized_m65D` (by `Env.hiddenPhaseDR_m68D`; each instance gives a current-frame
    DEAD-RIGHT-F step). -/
theorem Env.hiddenPhase_of_selectDR_m69D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hsel : ∀ Ω, Env.RealState_m68D D Δ Γ Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.RealSelectDR_m69D D Δ Γ Ω)
    (h₀ : Env.RealState_m68D D Δ Γ Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      Env.HiddenRealized_m65D D Ω' := by
  refine Env.hiddenPhaseDR_m68D (fun Ω hs hrel hn => ?_) h₀
  have hsel' := hsel Ω hs hrel hn
  have hex : ∃ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
      Ω.bindings[i]? = some (.named x, root) ∧ root.LandSubjectAt P a ∧
      i < Ω.curFrame.bindings.length ∧ a ∈ Ω.hidden ∧ ¬ root.LandedAt D Ω P a := by
    by_contra hno
    exact hn fun i x root P a hb hl hi ha => by
      by_contra hla
      exact hno ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩
  obtain ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩ := hex
  obtain ⟨N, -, -, -, hinst⟩ := hsel' i x root P a hb hl hi ha hla
  obtain ⟨Ω', hst, -⟩ := hinst.step hs hi
  exact ⟨Ω', hst⟩

end BorrowCheck.LLBCA

end
