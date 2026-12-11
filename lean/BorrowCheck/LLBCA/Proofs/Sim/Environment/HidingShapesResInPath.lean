module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesDecomp
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRider119
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFStep490

@[expose] public section

/-! # Loan paths entering reserved content (round m82A, task 2)

`reports/bc3-wA-m82.md`. The descent of round m73D (`HidingShapesDescent.lean`) follows the
subject's path by `Value.SLPathFP` (structural heads, fake mutable loans, shared loans,
conditionals) and rebuilds the field typing by `BC.Ty.LoanReplaceFP`; neither enters the content
of a live reservation, while the steps of the realization pass (`Env.FoldFieldRewrite`,
`Env.FoldWrapVAtEC_m72D`) take `Value.LoanSpineAlong`, which does. This file adds the twins with a
**reserved-content step** — `Value.SLPathR_m82A` (a live reservation's content, BC step `.loan` into
the current component of its view `&α res(τ_p, τ_c, β) τ_f`), `BC.Ty.LoanAtR_m82A`,
`BC.Ty.LoanReplaceR_m82A` — and the Bool-indexed relations `Value.SLPathB_m82A`,
`BC.Ty.LoanAtB_m82A`, `BC.Ty.LoanReplaceB_m82A` (`false`: the relations of round m73D, by
definition; `true`: the twins), with the lemmas the descent uses (`append_m73D`, `read_toBC`,
`write_toBC`, `loanSpine`, `split_m69D`, `wellFormed`). -/

namespace BorrowCheck.BC

/-- Proof-only (round m82A): `τ` reads `u` at the path `P` through boxes, tuples, constructor
    values, mutable-borrow currents, the contents of mutable and shared loans, the branches of a
    conditional, and **the current component of a reserved-loan type**. -/
inductive Ty.LoanAtR_m82A : Ty → PathElems → Ty → Prop
  | nil {τ : Ty} : Ty.LoanAtR_m82A τ [] τ
  | box {τ u : Ty} {P : PathElems} :
      Ty.LoanAtR_m82A τ P u → Ty.LoanAtR_m82A (.box τ) (.deref :: P) u
  | tuple {τs : List Ty} {i : Nat} {τ u : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.LoanAtR_m82A τ P u → Ty.LoanAtR_m82A (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.LoanAtR_m82A υ P u →
      Ty.LoanAtR_m82A (.cons T n τs υs) (.field k :: P) u
  | mutBorrow {α : Option LftVar} {τ_p τ_c u : Ty} {P : PathElems} :
      Ty.LoanAtR_m82A τ_c P u → Ty.LoanAtR_m82A (.mutBorrow α τ_p τ_c) (.deref :: P) u
  | mutLoan {α : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.LoanAtR_m82A τ P u → Ty.LoanAtR_m82A (.mutLoan α τ) (.loan :: P) u
  | shrLoan {α : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.LoanAtR_m82A τ P u → Ty.LoanAtR_m82A (.shrLoan α τ) (.loan :: P) u
  | ite0 {s : SymbolicId} {τ₀ τ₁ u : Ty} {P : PathElems} :
      Ty.LoanAtR_m82A τ₀ P u → Ty.LoanAtR_m82A (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u
  | ite1 {s : SymbolicId} {τ₀ τ₁ u : Ty} {P : PathElems} :
      Ty.LoanAtR_m82A τ₁ P u → Ty.LoanAtR_m82A (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u
  | resCur {α β : Option LftVar} {τ_p τ_c τ_f u : Ty} {P : PathElems} :
      Ty.LoanAtR_m82A τ_c P u → Ty.LoanAtR_m82A (.resLoan α τ_p τ_c β τ_f) (.loan :: P) u
  /-- Merge m639: the field `k` of the variant `n` of a set of variants (`Ty.LoanAtFP.variants`). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
      {υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      Variants.lookup V n = some υs → υs[k]? = some υ → Ty.LoanAtR_m82A υ P u →
      Ty.LoanAtR_m82A (.variants T τs V) (.field n :: .field k :: P) u

/-- Proof-only (round m82A): `σ'` is `σ` with its node `u` at the path `P`
    (`Ty.LoanAtR_m82A`) replaced by `w`. -/
inductive Ty.LoanReplaceR_m82A : Ty → PathElems → Ty → Ty → Ty → Prop
  | nil {σ w : Ty} : Ty.LoanReplaceR_m82A σ [] σ w w
  | box {τ τ' u w : Ty} {P : PathElems} :
      Ty.LoanReplaceR_m82A τ P u w τ' →
      Ty.LoanReplaceR_m82A (.box τ) (.deref :: P) u w (.box τ')
  | tuple {τs : List Ty} {i : Nat} {τ τ' u w : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.LoanReplaceR_m82A τ P u w τ' →
      Ty.LoanReplaceR_m82A (.tuple τs) (.field i :: P) u w (.tuple (τs.set i τ'))
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ υ' u w : Ty}
      {P : PathElems} :
      υs[k]? = some υ → Ty.LoanReplaceR_m82A υ P u w υ' →
      Ty.LoanReplaceR_m82A (.cons T n τs υs) (.field k :: P) u w (.cons T n τs (υs.set k υ'))
  | mutBorrow {α : Option LftVar} {τ_p τ_c τ'_c u w : Ty} {P : PathElems} :
      Ty.LoanReplaceR_m82A τ_c P u w τ'_c →
      Ty.LoanReplaceR_m82A (.mutBorrow α τ_p τ_c) (.deref :: P) u w (.mutBorrow α τ_p τ'_c)
  | mutLoan {α : Option LftVar} {τ τ' u w : Ty} {P : PathElems} :
      Ty.LoanReplaceR_m82A τ P u w τ' →
      Ty.LoanReplaceR_m82A (.mutLoan α τ) (.loan :: P) u w (.mutLoan α τ')
  | shrLoan {α : Option LftVar} {τ τ' u w : Ty} {P : PathElems} :
      Ty.LoanReplaceR_m82A τ P u w τ' →
      Ty.LoanReplaceR_m82A (.shrLoan α τ) (.loan :: P) u w (.shrLoan α τ')
  | ite0 {s : SymbolicId} {τ₀ τ₀' τ₁ u w : Ty} {P : PathElems} :
      Ty.LoanReplaceR_m82A τ₀ P u w τ₀' →
      Ty.LoanReplaceR_m82A (.ifThenElse s τ₀ τ₁) (.field 0 :: P) u w (.ifThenElse s τ₀' τ₁)
  | ite1 {s : SymbolicId} {τ₀ τ₁ τ₁' u w : Ty} {P : PathElems} :
      Ty.LoanReplaceR_m82A τ₁ P u w τ₁' →
      Ty.LoanReplaceR_m82A (.ifThenElse s τ₀ τ₁) (.field 1 :: P) u w (.ifThenElse s τ₀ τ₁')
  | resCur {α β : Option LftVar} {τ_p τ_c τ_c' τ_f u w : Ty} {P : PathElems} :
      Ty.LoanReplaceR_m82A τ_c P u w τ_c' →
      Ty.LoanReplaceR_m82A (.resLoan α τ_p τ_c β τ_f) (.loan :: P) u w
        (.resLoan α τ_p τ_c' β τ_f)
  /-- Merge m639: the field `k` of the variant `n` of a set of variants
      (`Ty.LoanReplaceFP.variants`). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
      {υs : List Ty} {k : Nat} {υ υ' u w : Ty} {P : PathElems} :
      Variants.lookup V n = some υs → υs[k]? = some υ → Ty.LoanReplaceR_m82A υ P u w υ' →
      Ty.LoanReplaceR_m82A (.variants T τs V) (.field n :: .field k :: P) u w
        (.variants T τs (V.set n (some (υs.set k υ'))))

/-- Proof-only (round m82A): the read relation of the descent of kind `b` (`false`: round
    m73D's `Ty.LoanAtFP`; `true`: `Ty.LoanAtR_m82A`). -/
def Ty.LoanAtB_m82A : Bool → Ty → PathElems → Ty → Prop
  | false => Ty.LoanAtFP
  | true => Ty.LoanAtR_m82A

/-- Proof-only (round m82A): the replacement relation of the descent of kind `b`. -/
def Ty.LoanReplaceB_m82A : Bool → Ty → PathElems → Ty → Ty → Ty → Prop
  | false => Ty.LoanReplaceFP
  | true => Ty.LoanReplaceR_m82A

namespace Ty.LoanAtR_m82A

/-- Paths through loans are paths entering reserved content. -/
theorem ofFP {σ u : Ty} {P : PathElems} (h : Ty.LoanAtFP σ P u) : Ty.LoanAtR_m82A σ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | variants hl hk _ ih => exact .variants hl hk ih

/-- Well-formedness descends. -/
theorem wellFormed {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {u R m}, Ty.LoanAtR_m82A u R m → u.WellFormed D Δ → m.WellFormed D Δ := by
  intro u R m h
  induction h with
  | nil => exact id
  | box _ ih => exact fun hw => ih (Ty.WellFormed.box_iff.mp hw)
  | tuple hget _ ih =>
      exact fun hw => ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact fun hw => ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact fun hw => ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan _ ih => exact fun hw => ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact fun hw => ih (Ty.WellFormed.shrLoan_iff.mp hw).1
  | ite0 _ ih => exact fun hw => ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1
  | ite1 _ ih => exact fun hw => ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2
  | resCur _ ih => exact fun hw => ih (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
  | variants hl hk _ ih =>
      intro hw
      have hkl := List.getElem?_eq_some_iff.mp hk
      have hwk := (Ty.WellFormed.variants_inv hw).2 _ _ hl _ hkl.1
      rw [hkl.2] at hwk
      exact ih hwk

end Ty.LoanAtR_m82A

namespace Ty.LoanReplaceR_m82A

/-- Replacements along paths through loans are replacements entering reserved content. -/
theorem ofFP {σ u w σ' : Ty} {P : PathElems} (h : Ty.LoanReplaceFP σ P u w σ') :
    Ty.LoanReplaceR_m82A σ P u w σ' := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | variants hl hk _ ih => exact .variants hl hk ih

/-- **Along a path through loans, a replacement is one of round m73D** (the path never reaches
    a reserved-loan type). -/
theorem toFP {σ s : Ty} {P : PathElems} (hat : Ty.LoanAtFP σ P s) :
    ∀ {u w σ' : Ty}, Ty.LoanReplaceR_m82A σ P u w σ' → Ty.LoanReplaceFP σ P u w σ' := by
  induction hat with
  | nil =>
      intro u w σ' h
      cases h
      exact .nil
  | box _ ih =>
      intro u w σ' h
      cases h with
      | box h' => exact .box (ih h')
  | tuple hget _ ih =>
      intro u w σ' h
      cases h with
      | tuple hg h' =>
          rw [hget] at hg
          cases hg
          exact .tuple hget (ih h')
  | cons hget _ ih =>
      intro u w σ' h
      cases h with
      | cons hg h' =>
          rw [hget] at hg
          cases hg
          exact .cons hget (ih h')
  | mutBorrow _ ih =>
      intro u w σ' h
      cases h with
      | mutBorrow h' => exact .mutBorrow (ih h')
  | mutLoan _ ih =>
      intro u w σ' h
      cases h with
      | mutLoan h' => exact .mutLoan (ih h')
  | shrLoan _ ih =>
      intro u w σ' h
      cases h with
      | shrLoan h' => exact .shrLoan (ih h')
  | ite0 _ ih =>
      intro u w σ' h
      cases h with
      | ite0 h' => exact .ite0 (ih h')
  | ite1 _ ih =>
      intro u w σ' h
      cases h with
      | ite1 h' => exact .ite1 (ih h')
  | variants hl hk _ ih =>
      intro u w σ' h
      cases h with
      | variants hl₀ hk₀ h' =>
          rw [hl] at hl₀
          cases hl₀
          rw [hk] at hk₀
          cases hk₀
          exact .variants hl hk (ih h')

/-- A replacement at the empty path is the new value. -/
theorem nil_inv {σ u w σ' : Ty} (h : Ty.LoanReplaceR_m82A σ [] u w σ') : σ' = w := by
  cases h
  rfl

/-- A replacement along `P ++ R` splits at the node read at `P`. -/
theorem split {σ σ₁ : Ty} {P : PathElems} (h₁ : Ty.LoanAtR_m82A σ P σ₁) :
    ∀ {R : PathElems} {u w σ' : Ty}, Ty.LoanReplaceR_m82A σ (P ++ R) u w σ' →
      ∃ σ₁', Ty.LoanReplaceR_m82A σ₁ R u w σ₁' ∧ Ty.LoanReplaceR_m82A σ P σ₁ σ₁' σ' := by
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
  | resCur _ ih =>
      intro R u w σ' h
      cases h with
      | resCur h' =>
          obtain ⟨σ₁', hr, hr'⟩ := ih h'
          exact ⟨σ₁', hr, .resCur hr'⟩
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

end Ty.LoanReplaceR_m82A

/-- Well-formedness descends along a read of either kind. -/
theorem Ty.LoanAtB_m82A.wellFormed {D : DeclCtx} {Δ : TyVarCtx} {b : Bool} {u m : Ty}
    {R : PathElems} (h : Ty.LoanAtB_m82A b u R m) (hw : u.WellFormed D Δ) :
    m.WellFormed D Δ := by
  cases b with
  | false => exact Ty.LoanAtFP.wellFormed h hw
  | true => exact Ty.LoanAtR_m82A.wellFormed h hw

/-- A read of either kind is a read entering reserved content. -/
theorem Ty.LoanAtB_m82A.toR {b : Bool} {u m : Ty} {R : PathElems}
    (h : Ty.LoanAtB_m82A b u R m) : Ty.LoanAtR_m82A u R m := by
  cases b with
  | false => exact Ty.LoanAtR_m82A.ofFP h
  | true => exact h

/-- A replacement of either kind at the empty path is the new value. -/
theorem Ty.LoanReplaceB_m82A.nil_inv_m73D {b : Bool} {σ u w σ' : Ty}
    (h : Ty.LoanReplaceB_m82A b σ [] u w σ') : σ' = w := by
  cases b with
  | false =>
      cases h
      rfl
  | true => exact Ty.LoanReplaceR_m82A.nil_inv h

/-- **A replacement of either kind along `P ++ R` splits at the node read at `P`**, the tail `R`
    being a path through loans of that node (`hR`). -/
theorem Ty.LoanReplaceB_m82A.split_m69D {b : Bool} {σ σ₁ c : Ty} {P R : PathElems}
    (h₁ : Ty.LoanAtB_m82A b σ P σ₁) (hR : Ty.LoanAtFP σ₁ R c) {u w σ' : Ty}
    (h : Ty.LoanReplaceB_m82A b σ (P ++ R) u w σ') :
    ∃ σ₁', Ty.LoanReplaceFP σ₁ R u w σ₁' ∧ Ty.LoanReplaceB_m82A b σ P σ₁ σ₁' σ' := by
  cases b with
  | false => exact Ty.LoanReplaceFP.split_m69D h₁ h
  | true =>
      obtain ⟨σ₁', hr, hr'⟩ := Ty.LoanReplaceR_m82A.split h₁ h
      exact ⟨σ₁', Ty.LoanReplaceR_m82A.toFP hR hr, hr'⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The fold site (round m73D; moved here from `HidingShapesDescent.lean`) -/

/-- Proof-only (round m73D): **a fold of a current-frame binding and one of its fields**: the
    binding `i` holds `root`, whose folded spine `Q₀` reads the folded value
    `K = adt T n false (some (αs, θ₀)) τs vs ηs none φ` (no fold anchor), with the field `k` and
    its declared type `τk`. -/
structure Env.FoldSite_m73D (D : BC.DeclCtx) (Ω : Env) (i : Nat) where
  x : String
  root : Value
  Q₀ : PathElems
  T : String
  n : Nat
  αs : List (Option Lifetime)
  θ₀ : BC.Ty
  τs : List BC.Ty
  vs : List Value
  ηs : List Lifetime
  φ : Bool
  k : Nat
  T_d : BC.TypeDecl
  hcur : i < Ω.curFrame.bindings.length
  hget : Ω.bindings[i]? = some (.named x, root)
  hQ : root.FoldedSpineAlong Q₀
  hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
  hk : k < vs.length
  hT : D.HasTypeDecl T T_d
  hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length

namespace Env.FoldSite_m73D

variable {Ω : Env} {i : Nat}

/-- The field value. -/
def fld (F : Env.FoldSite_m73D D Ω i) : Value := F.vs[F.k]'F.hk

/-- The declared field type. -/
def τk (F : Env.FoldSite_m73D D Ω i) : BC.Ty :=
  (F.T_d.fieldTypesExists F.n F.αs F.τs (F.ηs.map some))[F.k]'F.hk'

/-- The index at the fold. -/
noncomputable def ΑK (Γ : BC.LftCtx) (F : Env.FoldSite_m73D D Ω i) : BC.LftSet :=
  Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀

end Env.FoldSite_m73D

/-! ## The derivation index of a fold site (round m490B, R10.3 round I)

The fold-site descents carry their rebuild at the DERIVATION index `Env.FoldSite_m73D.ΑD`: `∅` when
R10.3 holds (`Env.FoldedFieldsAtEmpty`), the value index `ΑK` otherwise (`Env.foldIdx_m490B`). The
seed is the field typing of the chosen provider (`FoldProv490.lean`); every value-index use stays
at `ΑK`. -/

/- Round m493B: `Env.foldIdx_m490B` and its three lemmas moved (same names) to `FFStep490.lean`,
   upstream of the row types that store a re-check at the chosen index. -/

/-! ## At a fold site: the derivation index -/

namespace Env.FoldSite_m73D

variable {Ω : Env} {i : Nat}

/-- Proof-only (round m490B): **the derivation index of a fold site** (the seed and the rebuild
    codomain of its descents): the chosen fold-field index of the site's fold. The value index
    stays `ΑK`. -/
noncomputable def ΑD (Δ : TyVarCtx) (Γ : BC.LftCtx) (F : Env.FoldSite_m73D D Ω i) : BC.LftSet :=
  Env.foldIdx_m490B D Δ Γ Ω F.root F.Q₀

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- The derivation index is `∅` when R10.3 holds. -/
theorem ΑD_ff_m490B (F : Env.FoldSite_m73D D Ω i)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) : F.ΑD Δ Γ = ∅ :=
  Env.foldIdx_ff_m490B hff F.root F.Q₀

/-- A re-check at the derivation index is one at the value index (trans-free). -/
theorem upTF_m490B (F : Env.FoldSite_m73D D Ω i) {Γ' : BC.LftCtx} {σ τ : BC.Ty}
    (h : BC.SubtypeTF D Δ.toBC Γ' (F.ΑD Δ Γ) σ τ) : BC.SubtypeTF D Δ.toBC Γ' (F.ΑK Γ) σ τ :=
  Env.foldIdx_upTF_m490B h

/-- A re-check at the derivation index is one at the value index. -/
theorem up_m490B (F : Env.FoldSite_m73D D Ω i) {Γ' : BC.LftCtx} {σ τ : BC.Ty}
    (h : BC.Subtype D Δ.toBC Γ' (F.ΑD Δ Γ) σ τ) : BC.Subtype D Δ.toBC Γ' (F.ΑK Γ) σ τ :=
  Env.foldIdx_up_m490B h

/-- A re-check at the derivation index is one at `∅` when R10.3 holds. -/
theorem ff0_m490B (F : Env.FoldSite_m73D D Ω i) (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    {Γ' : BC.LftCtx} {σ τ : BC.Ty} (h : BC.Subtype D Δ.toBC Γ' (F.ΑD Δ Γ) σ τ) :
    BC.Subtype D Δ.toBC Γ' ∅ σ τ := by
  rw [F.ΑD_ff_m490B hff] at h
  exact h

end Env.FoldSite_m73D

/-! ## Loan paths entering reserved content -/

/-- Proof-only (round m82A): **a loan path entering reserved content**: as `Value.SLPathFP`
    (structural heads, fake mutable loans, shared loans, the live branch of a conditional), and
    the content of a **live reservation** (`resLoan true`), whose BC view
    `&α res(τ_p, toBC v_c, β) τ_f` has the content at its current component (BC step `.loan`). -/
inductive Value.SLPathR_m82A : Value → PathElems → BC.PathElems → Prop
  | nil {v : Value} : Value.SLPathR_m82A v [] []
  | box {v : Value} {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathR_m82A v P P' → Value.SLPathR_m82A (.box v) (.deref :: P) (.deref :: P')
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {v : Value} {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathR_m82A v P P' →
      Value.SLPathR_m82A (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) (.deref :: P) (.deref :: P')
  | tuple {vs : List Value} {i : Nat} {v : Value} {P : PathElems} {P' : BC.PathElems} :
      vs[i]? = some v → Value.SLPathR_m82A v P P' →
      Value.SLPathR_m82A (.tuple vs) (.field i :: P) (.field i :: P')
  | adt {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat} {v : Value}
      {P : PathElems} {P' : BC.PathElems} :
      vs[i]? = some v → Value.SLPathR_m82A v P P' →
      Value.SLPathR_m82A (.adt T n true hdr τs vs ηs ζ φ) (.field i :: P) (.field i :: P')
  | fakeMutLoan {α : Option Lifetime} {v : Value} {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathR_m82A v P P' → Value.SLPathR_m82A (.fakeMutLoan α v) (.loan :: P) (.loan :: P')
  | shrLoanVis {ℓ : LoanId} {α : Option Lifetime} {v : Value} {P : PathElems}
      {P' : BC.PathElems} :
      Value.SLPathR_m82A v P P' →
      Value.SLPathR_m82A (.shrLoan true ℓ α v) (.loan :: P) (.loan :: P')
  | shrLoanHid {ℓ : LoanId} {α : Option Lifetime} {v : Value} {P : PathElems}
      {P' : BC.PathElems} :
      Value.SLPathR_m82A v P P' → Value.SLPathR_m82A (.shrLoan false ℓ α v) (.loan :: P) P'
  | iteT {s : SymbolicId} {v : Value} {τ_i_0 τ : BC.Ty} {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathR_m82A v P P' →
      Value.SLPathR_m82A (.ifThenElse s true v τ_i_0 τ) (.ifThenElse :: P) (.field 0 :: P')
  | iteF {s : SymbolicId} {v : Value} {τ_i_0 τ : BC.Ty} {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathR_m82A v P P' →
      Value.SLPathR_m82A (.ifThenElse s false v τ_i_0 τ) (.ifThenElse :: P) (.field 1 :: P')
  | resLoan {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {v : Value}
      {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
      {P : PathElems} {P' : BC.PathElems} :
      Value.SLPathR_m82A v P P' →
      Value.SLPathR_m82A (.resLoan true ℓ α₀ α τ_p v vis β₀ β τ_f τs) (.loan :: P) (.loan :: P')
  /-- Merge m639: a field of a set of variants whose actual constructor has an entry
      (`Value.SLPathFP.variants`). -/
  | variants {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
      {V : List (Option (List BC.Ty))} {i : Nat} {v : Value} {P : PathElems}
      {P' : BC.PathElems} :
      n < V.length → vs[i]? = some v → Value.SLPathR_m82A v P P' →
      Value.SLPathR_m82A (.variants T n τs vs V) (.field i :: P) (.field n :: .field i :: P')

/-- Proof-only (round m82A): the loan path of the descent of kind `b` (`false`: round m73D's
    `Value.SLPathFP`; `true`: `Value.SLPathR_m82A`). -/
def Value.SLPathB_m82A (v : Value) : Bool → PathElems → BC.PathElems → Prop
  | false => v.SLPathFP
  | true => v.SLPathR_m82A

namespace Value.SLPathR_m82A

/-- Loan paths are loan paths entering reserved content. -/
theorem ofFP {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathFP P P') :
    v.SLPathR_m82A P P' := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | tuple hget _ ih => exact .tuple hget ih
  | adt hget _ ih => exact .adt hget ih
  | fakeMutLoan _ ih => exact .fakeMutLoan ih
  | shrLoanVis _ ih => exact .shrLoanVis ih
  | shrLoanHid _ ih => exact .shrLoanHid ih
  | iteT _ ih => exact .iteT ih
  | iteF _ ih => exact .iteF ih
  | variants hn hget _ ih => exact .variants hn hget ih

/-- The path is a loan spine (the path of `Env.FoldFieldRewrite` / `Env.FoldWrapVAtEC_m72D`). -/
theorem loanSpine {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathR_m82A P P') :
    v.LoanSpineAlong false P := by
  induction h with
  | nil => trivial
  | box _ ih => exact ih
  | mutBorrow _ ih => exact ih
  | tuple hget _ ih => exact ⟨_, hget, ih⟩
  | adt hget _ ih => exact ⟨_, hget, ih⟩
  | fakeMutLoan _ ih => exact ih
  | shrLoanVis _ ih => exact ih
  | shrLoanHid _ ih => exact ih
  | iteT _ ih => exact ih
  | iteF _ ih => exact ih
  | resLoan _ ih => exact ih
  | variants _ hget _ ih => exact ⟨_, hget, ih⟩

/-- A read along the path is a read of the BC view along `P'`. -/
theorem read_toBC {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathR_m82A P P') :
    ∀ {r : Value}, Read v P r → BC.Ty.LoanAtR_m82A v.toBC P' r.toBC := by
  induction h with
  | nil =>
      intro r hr
      cases Read.det hr (.base rfl rfl)
      exact .nil
  | box _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .box (ih hcr)
  | mutBorrow _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .mutBorrow (ih hcr)
  | tuple hget _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .tuple (by rw [List.getElem?_map, hget]; rfl) (ih hcr)
  | adt hget _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .cons (by rw [List.getElem?_map, hget]; rfl) (ih hcr)
  | fakeMutLoan _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .mutLoan (ih hcr)
  | shrLoanVis _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .shrLoan (ih hcr)
  | shrLoanHid _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact ih hcr
  | iteT _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC, if_true]
      exact .ite0 (ih hcr)
  | iteF _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC, Bool.false_eq_true, if_false]
      exact .ite1 (ih hcr)
  | resLoan _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .resCur (ih hcr)
  | variants hn hget _ ih =>
      intro r hr
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .variants (BC.Variants.lookup_set_self hn) (by rw [List.getElem?_map, hget]; rfl)
        (ih hcr)

/-- A write along the path is a replacement of the BC view along `P'`. -/
theorem write_toBC {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathR_m82A P P') :
    ∀ {old new out : Value}, Read v P old → Write v P new out →
      BC.Ty.LoanReplaceR_m82A v.toBC P' old.toBC new.toBC out.toBC := by
  induction h with
  | nil =>
      intro old new out hr hw
      cases Read.det hr (.base rfl rfl)
      cases hw with
      | base _ ho =>
          subst ho
          exact .nil
      | _ => simp_all
  | box _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | derefBox hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .box (ih hcr hin)
      | _ => simp_all
  | mutBorrow _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | derefMutBorrow hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .mutBorrow (ih hcr hin)
      | _ => simp_all
  | tuple hget _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      cases hw with
      | fieldTuple hvs hg hp ho hin =>
          cases hvs; cases hp; subst ho
          rw [hget] at hg; cases hg
          simp only [Value.toBC, List.map_set]
          exact .tuple (by rw [List.getElem?_map, hget]; rfl) (ih hcr hin)
      | _ => simp_all
  | adt hget _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      cases hw with
      | fieldAdt hvs hg hp ho hin =>
          cases hvs; cases hp; subst ho
          rw [hget] at hg; cases hg
          simp only [Value.toBC, List.map_set]
          exact .cons (by rw [List.getElem?_map, hget]; rfl) (ih hcr hin)
      | _ => simp_all
  | fakeMutLoan _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | fakeMutLoan hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .mutLoan (ih hcr hin)
      | _ => simp_all
  | shrLoanVis _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | shrLoan hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .shrLoan (ih hcr hin)
      | _ => simp_all
  | shrLoanHid _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | shrLoan hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact ih hcr hin
      | _ => simp_all
  | iteT _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | ifThenElse hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC, if_true]
          exact .ite0 (ih hcr hin)
      | _ => simp_all
  | iteF _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | ifThenElse hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ite1 (ih hcr hin)
      | _ => simp_all
  | resLoan _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases hw with
      | resLoan hv hp ho hin =>
          cases hv; cases hp; subst ho
          simp only [Value.toBC]
          exact .resCur (ih hcr hin)
      | _ => simp_all
  | @variants T n τs vs V i v P P' hn hget _ ih =>
      intro old new out hr hw
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      cases hw with
      | fieldVariants hvs hg hp ho hin =>
          cases hvs; cases hp; subst ho
          rw [hget] at hg; cases hg
          have h' := BC.Ty.LoanReplaceR_m82A.variants (T := T) (τs := τs)
            (BC.Variants.lookup_set_self hn)
            (by rw [List.getElem?_map, hget]; rfl) (ih hcr hin)
          rw [List.set_set, ← List.map_set] at h'
          simpa only [Value.toBC] using h'
      | _ => simp_all

/-- Loan paths entering reserved content compose. -/
theorem append {v N : Value} {R S : PathElems} {R' S' : BC.PathElems}
    (h : v.SLPathR_m82A R R') (hr : Read v R N) (h₂ : N.SLPathR_m82A S S') :
    v.SLPathR_m82A (R ++ S) (R' ++ S') := by
  induction h with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact h₂
  | box _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .box (ih hcr)
  | mutBorrow _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .mutBorrow (ih hcr)
  | tuple hget _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact .tuple hget (ih hcr)
  | adt hget _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact .adt hget (ih hcr)
  | fakeMutLoan _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .fakeMutLoan (ih hcr)
  | shrLoanVis _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .shrLoanVis (ih hcr)
  | shrLoanHid _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .shrLoanHid (ih hcr)
  | iteT _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .iteT (ih hcr)
  | iteF _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .iteF (ih hcr)
  | resLoan _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .resLoan (ih hcr)
  | variants hn hget _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact .variants hn hget (ih hcr)

end Value.SLPathR_m82A

/-- Loan paths of values compose (round m73D; moved here from `HidingShapesDescent.lean`). -/
theorem Value.SLPathFP.append_m73D {v N : Value} {R S : PathElems} {R' S' : BC.PathElems}
    (h : v.SLPathFP R R') (hr : Read v R N) (h₂ : N.SLPathFP S S') :
    v.SLPathFP (R ++ S) (R' ++ S') := by
  induction h with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact h₂
  | box _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .box (ih hcr)
  | mutBorrow _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .mutBorrow (ih hcr)
  | tuple hget _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact .tuple hget (ih hcr)
  | adt hget _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact .adt hget (ih hcr)
  | fakeMutLoan _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .fakeMutLoan (ih hcr)
  | shrLoanVis _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .shrLoanVis (ih hcr)
  | shrLoanHid _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .shrLoanHid (ih hcr)
  | iteT _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .iteT (ih hcr)
  | iteF _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .iteF (ih hcr)
  | variants hn hget _ ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      exact .variants hn hget (ih hcr)

namespace Value.SLPathB_m82A

variable {b : Bool}

/-- A loan path of either kind enters reserved content. -/
theorem toR {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathB_m82A b P P') :
    v.SLPathR_m82A P P' := by
  cases b with
  | false => exact Value.SLPathR_m82A.ofFP h
  | true => exact h

/-- The path is a loan spine. -/
theorem loanSpine {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathB_m82A b P P') :
    v.LoanSpineAlong false P :=
  Value.SLPathR_m82A.loanSpine h.toR

/-- A read along the path is a read of the BC view along `P'` (same kind). -/
theorem read_toBC {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathB_m82A b P P')
    {r : Value} (hr : Read v P r) : BC.Ty.LoanAtB_m82A b v.toBC P' r.toBC := by
  cases b with
  | false => exact Value.SLPathFP.read_toBC h hr
  | true => exact Value.SLPathR_m82A.read_toBC h hr

/-- A write along the path is a replacement of the BC view along `P'` (same kind). -/
theorem write_toBC {v : Value} {P : PathElems} {P' : BC.PathElems} (h : v.SLPathB_m82A b P P')
    {old new out : Value} (hr : Read v P old) (hw : Write v P new out) :
    BC.Ty.LoanReplaceB_m82A b v.toBC P' old.toBC new.toBC out.toBC := by
  cases b with
  | false => exact Value.SLPathFP.write_toBC h hr hw
  | true => exact Value.SLPathR_m82A.write_toBC h hr hw

/-- A loan path of either kind continues by a loan path. -/
theorem append_m73D {v N : Value} {R S : PathElems} {R' S' : BC.PathElems}
    (h : v.SLPathB_m82A b R R') (hr : Read v R N) (h₂ : N.SLPathFP S S') :
    v.SLPathB_m82A b (R ++ S) (R' ++ S') := by
  cases b with
  | false => exact Value.SLPathFP.append_m73D h hr h₂
  | true => exact Value.SLPathR_m82A.append h hr (Value.SLPathR_m82A.ofFP h₂)

end Value.SLPathB_m82A

/-- **The rebuild moves to a child** (either kind; round m73D's `reb_child_m73D`): the child's
    step is a path through loans of the node. -/
theorem reb_childB_m82A {b : Bool} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx} {ΑK Αn Αc : BC.LftSet}
    {σ τk s c t tc : BC.Ty} {R' S' : BC.PathElems} (hat : BC.Ty.LoanAtB_m82A b σ R' s)
    (hS : BC.Ty.LoanAtFP s S' c)
    (hreb : ∀ w σ', BC.Ty.LoanReplaceB_m82A b σ R' s w σ' → BC.SubtypeTF D Δ Γh Αn w t →
      BC.SubtypeTF D Δ Γh ΑK σ' τk)
    (hstep : ∀ w s', BC.Ty.LoanReplaceFP s S' c w s' → BC.SubtypeTF D Δ Γh Αc w tc →
      BC.SubtypeTF D Δ Γh Αn s' t) :
    ∀ w σ', BC.Ty.LoanReplaceB_m82A b σ (R' ++ S') c w σ' → BC.SubtypeTF D Δ Γh Αc w tc →
      BC.SubtypeTF D Δ Γh ΑK σ' τk := by
  intro w σ' hr hw
  obtain ⟨s₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D hat hS hr
  exact hreb s₁ σ' hr₂ (hstep w s₁ hr₁ hw)

/-- **The R10.3 data of a located write at a fold site** (round m493B, R10.3 round I-b): the
    producer's write of `u` at the loan path `R` (either kind) of the site's field, with the
    rewritten field rebuilt at the derivation index `F.ΑD` (`∅` under R10.3) and `u` keeping
    R10.3, is a step with its R10.3 data (`Env.stepFF_of_write_m493B`). -/
theorem Env.FoldSite_m73D.stepFF_m493B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {i : Nat} (F : Env.FoldSite_m73D D Ω i) {R : PathElems} {R' : BC.PathElems}
    {N u out : Value} (hpath : F.fld.SLPathB_m82A b R R') (hrN : Read F.fld R N)
    (hw : Write F.root (F.Q₀ ++ .field F.k :: R) u out) (hΩ' : Ω' = Ω.update i out)
    (hu : N.FFAR D Δ (Env.hctx Γ Ω) → u.FFAR D Δ (Env.hctx Γ Ω))
    (hre : ∀ σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC u.toBC σ' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) : Env.StepFF_m490B D Δ Γ Ω Ω' :=
  Env.stepFF_of_write_m493B F.hk F.hget F.hrK hpath.loanSpine hrN hw hΩ' hu
    fun _ hwP T_d hT _ => by
      cases F.hT.unique hT
      exact F.ff0_m490B hff (hre _ (hpath.write_toBC hrN hwP))

/-! ## The rows inside reserved content -/

/-- Proof-only (round m82A): **a row inside reserved content** (the twin rows of round m72D's
    `Env.DropRow_m72D` at a loan path entering reserved content; each is a step of a class of
    `Env.RealStepClass_m75D` lowering `Env.realLt3_m72D`, `Env.RowAtR_m82A.step`):
    * `dr` — DEAD-RIGHT-F as a restricted rewrite (`rewriteK`): `Env.FoldDeadRightAt` itself asks
      the nodes strictly above the borrow to have no hard initial lifetime, which a live
      reservation has (`{α₀, β₀}`), so inside reserved content the same rewrite
      `MB ↦ DMB(…, some MB)` is a `Env.FoldFieldRewrite` with the side conditions of `rewriteK`,
      lowering `openMbCount`;
    * `wrap` — the EC wrap at an open site (`Env.FoldWrapVAtEC_m72D` takes a loan spine);
    * `dres` — D-RES (`Env.FoldResFlipStep` takes a loan spine).
    Round m493B: each step carries its R10.3 data under R10.3 (`Env.StepFF_m490B`). -/
def Env.RowAtR_m82A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  (∃ (Ω' : Env) (N u : Value), Env.FoldFieldRewrite D Δ Γ N u Ω Ω' ∧
    (∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y) ∧
    (∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa)) ∧
    N.ResKept u ∧ Value.MbFoldBack_m119D N u ∧ Ω'.openMbCount < Ω.openMbCount ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω')) ∨
  (∃ (Ω' : Env) (j : Nat) (π : PathElems),
    Env.FoldWrapVAtEC_m72D (fun _ => True) D Δ Γ Ω Ω' j π ∧ Env.WrapSiteOpen_m72D Ω j π ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω')) ∨
  (∃ Ω', Env.FoldResFlipStep D Δ Γ Ω Ω' ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω'))

/-- **A folded-field rewrite whose new node has fewer open mutable borrows lowers
    `openMbCount`** (as `Env.FoldFieldRewrite.openMbCount_eq_m70D`). -/
theorem Env.FoldFieldRewrite.openMbCount_lt_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hlt : u.openMbCount < N.openMbCount) : Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
  have hbP : PathElem.bot ∉ P := hPf.var_bot_not_mem.2
  have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
  have h2 := hwP.openMbCount_add hrN hbP (Value.FoldedSpineAlong.noVml hPf)
  have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.openMbCount] at h1 h2
  exact Env.openMbCount_update_lt hget (by omega)

/-- **DEAD-RIGHT-F inside reserved content** (round m82A; the twin of
    `Env.FoldDeadRightAt.of_recheck_m69D` / `Env.descRowDR_m73D`): a mutable borrow at a loan path
    entering reserved content of a fold site's field, related to a dead borrow type by
    Subtype-MutableBorrow-Dead-Right (`β` dead, its view forgettable at `false` and compatible),
    with the target well formed and valid and the field re-checked with the borrow's view replaced
    by the target, is rewritten into
    the dead borrow `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some MB)` by a restricted rewrite lowering
    `openMbCount` (row `dr` of `Env.RowAtR_m82A`). -/
theorem Env.descRowDRR_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Αn : BC.LftSet}
    (hpath : F.fld.SLPathR_m82A R R') (hread : Read F.fld R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ σ', BC.Ty.LoanReplaceR_m82A F.fld.toBC R' (.mutBorrow α τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c) σ' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) :
    Env.RowAtR_m82A D Δ Γ Ω := by
  have hFF : ∀ out, Write F.root (F.Q₀ ++ .field F.k :: R)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out →
      Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω (Ω.update i out) :=
    fun out hw hff => F.stepFF_m493B (b := true) hpath hread hw rfl
      (fun hN => by simpa only [Value.FFAR] using hN)
      (fun σ' h => by
        simp only [Value.toBC] at h
        exact (hreb σ' h).toSubtype) hff
  replace hreb := fun σ' h => F.upTF_m490B (hreb σ' h)
  have hwf := hs.1
  have hhw := hs.2.1
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, T_d, hcur, hget, hQ₀, hrK, hk, hT, hk'⟩ := F
  simp only [Env.FoldSite_m73D.fld, Env.FoldSite_m73D.τk, Env.FoldSite_m73D.ΑK] at hpath hread hreb
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK₀
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hσQ := hpath.read_toBC hread
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  have hwN := hσQ.wellFormed hfwf
  obtain ⟨hkf, hcf⟩ := BC.Forgettable.mutBorrow_inv hD hwN hfB
  have hsQ := hpath.loanSpine
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: R) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine R hsQ⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hread⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] R)
      false (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC := by
    rw [hCto]
    exact .mutBorrow rfl hkf hcf.change_alpha_inside
  have hrAll : Read root (Q₀ ++ .field k :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hread)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: R⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: R := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine R hsQ).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hτw
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hτv
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs[k] R) := by
    unfold Value.WellFormed
    exact ⟨hpc, hβ, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hread (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hpath.write_toBC hread hwP
  rw [hCto] at hrep
  have hre' : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    exact (hreb _ (by simpa only [Value.toBC] using hrep)).toSubtype
  have hFR : Env.FoldFieldRewrite D Δ Γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, f', hcur, hget, hQ₀, hrK, hwK,
      hsQ, hread, hwP, fun _ => .mutBorrowDeadRight rfl hβ (.refl rfl) hforg hpc hcompT, hxwf,
      ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
        hτ'pv, hτ'cv, hτ'cv, halN⟩, hre', rfl⟩
  refine .inl ⟨_, _, _, hFR, fun {R₁ y} hr => ?_, fun {Γa} => ⟨fun _ => trivial, fun h => h⟩,
    fun r hr => by simpa [Value.resFalseLoans] using hr,
    Value.MbFoldBack_m119D.wrap (e₀ := .bot) (fun e c => by
      cases e with
      | bot => simp [Value.childAt, eq_comm]
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt])
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he),
    hFR.openMbCount_lt_m82A (by simp [Value.openMbCount]),
    hFF out (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK)⟩
  rcases Read.head_cases_frf hr with ⟨-, rfl⟩ | ⟨e, R₂, c, rfl, hc, hcr⟩
  · exact .inl ⟨fun _ _ _ _ _ _ he => (by cases he), fun _ _ _ _ _ he => (by cases he)⟩
  · cases e with
    | bot =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact .inr ⟨R₂, hcr⟩
    | var | deref | cycle | loan | field | ifThenElse => simp [Value.childAt] at hc

/-- **The EC wrap inside reserved content** (round m82A; the twin of `Env.descRowWrap_m73D`). -/
theorem Env.descRowWrapR_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {N : Value} {ρ : Lifetime} {τ' : BC.Ty} {Αn : BC.LftSet}
    (hpath : F.fld.SLPathR_m82A R R') (hread : Read F.fld R N)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn N.toBC τ')
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceR_m82A F.fld.toBC R' N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk)
    (hop : Env.WrapSiteOpen_m72D Ω i (F.Q₀ ++ .field F.k :: R)) :
    Env.RowAtR_m82A D Δ Γ Ω := by
  have hv : (Value.virtualMutLoan ρ ρ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ)) N.toBC := by
    simp [Value.toBC, latestFuture]
  obtain ⟨out, hat, hw⟩ := Env.FoldWrapVStepEC_m72D.of_selfTypedW_m493B (Mb := fun _ => True) hs.1
    hs.2.1 F.hcur F.hget F.hQ F.hrK F.hk hpath.loanSpine hread hρ hfN
    (fun T_d' hT' hk'' f' hwP => by
      cases F.hT.unique hT'
      have hrep := hpath.write_toBC hread hwP
      rw [hv] at hrep
      exact (F.upTF_m490B (hreb _ _ hrep (BC.SubtypeTF.selfRecheck_fwv hkill hfN))).toSubtype)
    trivial
  exact .inr (.inl ⟨_, i, _, hat, hop, fun hff => F.stepFF_m493B (b := true) hpath hread hw rfl
    (fun hN => by simpa only [Value.FFAR] using hN)
    (fun σ' hrep => by
      rw [hv] at hrep
      exact (hreb _ _ hrep (BC.SubtypeTF.selfRecheck_fwv hkill hfN)).toSubtype) hff⟩)

/-- **D-RES inside reserved content** (round m82A; the twin of `Env.FoldResFlipStep.of_loanPath_m70D`):
    a live reservation at a loan path entering reserved content, with the activation guard and the
    BC re-check of the field with the deactivated view along the path. -/
theorem Env.descRowDResR_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hpath : F.fld.SLPathR_m82A R R')
    (hread : Read F.fld R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hsC : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hre : ∀ σ', BC.Ty.LoanReplaceR_m82A F.fld.toBC R'
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) :
    Env.RowAtR_m82A D Δ Γ Ω := by
  obtain ⟨out, hstep, hw⟩ := Env.FoldResFlipStep.of_activationRebuildW_m493B hs.1 hs.2.1 F.hcur
    F.hget F.hQ F.hrK F.hk hpath.loanSpine hread hsC hwm hcl hf fun T_d hT' hk' f' hwP => by
      cases F.hT.unique hT'
      exact (F.upTF_m490B (hre f'.toBC (hpath.write_toBC hread hwP))).toSubtype
  exact .inr (.inr ⟨_, hstep, fun hff => F.stepFF_m493B (b := true) hpath hread hw rfl
    (fun hN => by simpa only [Value.FFAR] using hN) (fun σ' h => (hre σ' h).toSubtype) hff⟩)

end BorrowCheck.LLBCA

end
