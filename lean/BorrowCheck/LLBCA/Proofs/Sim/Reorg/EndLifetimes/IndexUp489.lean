module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActDesc470
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSync335

/-!
# INDEX-UP: the descent's index is bounded by the LLBCα index off target shared loans (round m489A)

`reports/bc3-wA-m489.md`, round R3 of `reports/bc3-wI-m482.md` (investigator m482I: the class-A
index gap — a re-typing whose node fact comes from the tracked descent is checked by LLBCα at the
node's own index `Value.alphaAt`, while the descent supplies it at its own index).

* `BC.Ty.alphaFP_m489A` — the BC twin of `Value.alphaAt` along a `BC.Ty.LoanAtFP` path of a
  type: `filterLe` by the borrow's view at a mutable borrow, `insert` of the loan's region at a
  shared loan, unchanged elsewhere (the source side of the descent).
* `BC.Ty.TgtShrOn_m482I` — the target path passes a shared-loan TYPE node (m482I's statement).
* `BC.SubtypeTF.FieldDescUp_m489A` / **`BC.SubtypeTF.fieldDescUp_m489A`** — DESC-TRACK
  (`BC.SubtypeTF.fieldDescTr_m457I`) with a FOURTH tracked component: the reached index retargets
  to the source index `Ty.alphaFP_m489A` along the reached path, unless the target path passes a
  shared-loan type node.
* `Value.SLPathFP.alphaFP_le_m489A` — along a loan-spine path the source index of the BC view
  retargets to the LLBCα index (a mutable borrow's view is below its initial lifetime; a hidden
  shared loan has no BC counterpart).
* **`Value.indexUp_m489A : Value.IndexUpStmt_m482I`** (INDEX-UP, m482I's statement) and its
  activated twin `Value.actDescUp_m489A`.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-! ### The source index along a loan-spine path of a type -/

/-- Proof-only (m489A): **the enclosing-shared-loan index along a `Ty.LoanAtFP` path** of a BC
    type (the twin of `Value.alphaAt` on BC views): filtered by the view at a mutable borrow,
    the region inserted at a shared loan, unchanged through boxes, tuples, constructors, mutable
    loans, if-then-else branches and the fields of a present variant of a set of variants. -/
noncomputable def Ty.alphaFP_m489A (Γ : LftCtx) : LftSet → Ty → PathElems → LftSet
  | Α, _, [] => Α
  | Α, .box τ, .deref :: P => Ty.alphaFP_m489A Γ Α τ P
  | Α, .mutBorrow α _ τ_c, .deref :: P =>
      Ty.alphaFP_m489A Γ (LftSet.filterLe Γ (LftVar.toFree? α) Α) τ_c P
  | Α, .tuple τs, .field i :: P =>
      match τs[i]? with
      | some τ => Ty.alphaFP_m489A Γ Α τ P
      | none => Α
  | Α, .cons _ _ _ υs, .field k :: P =>
      match υs[k]? with
      | some υ => Ty.alphaFP_m489A Γ Α υ P
      | none => Α
  | Α, .mutLoan _ τ, .loan :: P => Ty.alphaFP_m489A Γ Α τ P
  | Α, .shrLoan α τ, .loan :: P => Ty.alphaFP_m489A Γ (insert (LftVar.toFree? α) Α) τ P
  | Α, .ifThenElse _ τ₀ τ₁, .field i :: P =>
      if i = 0 then Ty.alphaFP_m489A Γ Α τ₀ P
      else if i = 1 then Ty.alphaFP_m489A Γ Α τ₁ P else Α
  | Α, .variants _ _ V, .field n :: .field k :: P =>
      match Variants.lookup V n with
      | some υs =>
          match υs[k]? with
          | some υ => Ty.alphaFP_m489A Γ Α υ P
          | none => Α
      | none => Α
  | Α, _, _ => Α

theorem Ty.alphaFP_nil_m489A {Γ : LftCtx} {Α : LftSet} {σ : Ty} :
    Ty.alphaFP_m489A Γ Α σ [] = Α := by
  simp only [Ty.alphaFP_m489A]

/-- One step of the source index along a `Ty.LoanAtFP` derivation: the index of the child. -/
theorem Ty.LoanAtFP.alphaFP_mono_m489A {Γ : LftCtx} {σ u : Ty} {P : PathElems}
    (h : Ty.LoanAtFP σ P u) :
    ∀ {Α₁ Α₂ : LftSet}, AlphaRetarget Γ Α₁ Α₂ →
      AlphaRetarget Γ (Ty.alphaFP_m489A Γ Α₁ σ P) (Ty.alphaFP_m489A Γ Α₂ σ P) := by
  induction h with
  | nil =>
      intro Α₁ Α₂ hA
      simpa only [Ty.alphaFP_nil_m489A] using hA
  | box _ ih =>
      intro Α₁ Α₂ hA
      simpa only [Ty.alphaFP_m489A] using ih hA
  | tuple hget _ ih =>
      intro Α₁ Α₂ hA
      simpa only [Ty.alphaFP_m489A, hget] using ih hA
  | cons hget _ ih =>
      intro Α₁ Α₂ hA
      simpa only [Ty.alphaFP_m489A, hget] using ih hA
  | mutBorrow _ ih =>
      intro Α₁ Α₂ hA
      simpa only [Ty.alphaFP_m489A] using ih (hA.filterLe)
  | mutLoan _ ih =>
      intro Α₁ Α₂ hA
      simpa only [Ty.alphaFP_m489A] using ih hA
  | shrLoan _ ih =>
      intro Α₁ Α₂ hA
      simpa only [Ty.alphaFP_m489A] using ih (hA.insert_le LftLe.refl)
  | ite0 _ ih =>
      intro Α₁ Α₂ hA
      simpa only [Ty.alphaFP_m489A, if_true] using ih hA
  | ite1 _ ih =>
      intro Α₁ Α₂ hA
      simpa only [Ty.alphaFP_m489A, one_ne_zero, if_false, if_true] using ih hA
  | variants hl hk _ ih =>
      intro Α₁ Α₂ hA
      simpa only [Ty.alphaFP_m489A, hl, hk] using ih hA

/-! ### The target-side shared-loan escape -/

/-- Proof-only (m482I): the target path passes a shared-loan TYPE node (SharedLoan congruence or
    SharedLoan-Right put its region into the descent's index). -/
def Ty.TgtShrOn_m482I (D : DeclCtx) (τ : Ty) (P : PathElems) : Prop :=
  ∃ P₁ P₂ ρ τ', P = P₁ ++ P₂ ∧ Ty.TgtAlong_m457I D τ P₁ (.shrLoan ρ τ')

/-- A shared-loan target node at the head. -/
theorem Ty.TgtShrOn_m482I.head {D : DeclCtx} {ρ : Option LftVar} {τ' : Ty} {P : PathElems} :
    Ty.TgtShrOn_m482I D (.shrLoan ρ τ') P :=
  ⟨[], P, ρ, τ', rfl, .nil⟩

/-- Through a source step (`hT`: the target tracking of the step). -/
theorem Ty.TgtShrOn_m482I.lift {D : DeclCtx} {τ τ₀ : Ty} {e : PathElem} {Q : PathElems}
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t → Ty.TgtAlong_m457I D τ (e :: Q) t)
    (h : Ty.TgtShrOn_m482I D τ₀ Q) : Ty.TgtShrOn_m482I D τ (e :: Q) := by
  obtain ⟨P₁, P₂, ρ, τ', rfl, ht⟩ := h
  exact ⟨e :: P₁, P₂, ρ, τ', rfl, hT ht⟩

/-- Through a target peel (`hT`: no path element). -/
theorem Ty.TgtShrOn_m482I.peel {D : DeclCtx} {τ τ' : Ty} {Q : PathElems}
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ' Q t → Ty.TgtAlong_m457I D τ Q t)
    (h : Ty.TgtShrOn_m482I D τ' Q) : Ty.TgtShrOn_m482I D τ Q := by
  obtain ⟨P₁, P₂, ρ, τ'', rfl, ht⟩ := h
  exact ⟨P₁, P₂, ρ, τ'', rfl, hT ht⟩

/-- Proof-only (m489A): **the sharp escape** — the target path passes a shared-loan TYPE node
    `shr_loan ρ τ'` (at the source path `P₁`) whose region is LIVE and not covered by the source's
    own shared loan there: it is not the case that the source at `P₁` is a shared loan `shr_loan α σ₁`
    entered by the path (`P₂ = loan :: _`) with `ρ ≤ α`. (A covered region — in particular the
    reflexive case `α = ρ` of a congruence — keeps the retarget.) -/
def Ty.TgtShrOnU_m489A (D : DeclCtx) (Γ : LftCtx) (σ τ : Ty) (P : PathElems) : Prop :=
  ∃ P₁ P₂ ρ τ', P = P₁ ++ P₂ ∧ Ty.TgtAlong_m457I D τ P₁ (.shrLoan ρ τ') ∧
    ¬ LftDead Γ (LftVar.toFree? ρ) ∧
    ¬ ∃ (α : Option LftVar) (σ₁ : Ty) (P₂' : PathElems), P₂ = .loan :: P₂' ∧
      Ty.LoanAtFP σ P₁ (.shrLoan α σ₁) ∧ LftLe Γ (LftVar.toFree? ρ) (LftVar.toFree? α)

/-- The sharp escape is an escape. -/
theorem Ty.TgtShrOnU_m489A.toTgtShrOn {D : DeclCtx} {Γ : LftCtx} {σ τ : Ty} {P : PathElems}
    (h : Ty.TgtShrOnU_m489A D Γ σ τ P) : Ty.TgtShrOn_m482I D τ P := by
  obtain ⟨P₁, P₂, ρ, τ', hP, ht, -, -⟩ := h
  exact ⟨P₁, P₂, ρ, τ', hP, ht⟩

/-- Through a source step (`hT`: its target tracking; `hinv`: its source inversion). -/
theorem Ty.TgtShrOnU_m489A.lift {D : DeclCtx} {Γ : LftCtx} {σ σ₀ τ τ₀ : Ty} {e : PathElem}
    {Q : PathElems}
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t → Ty.TgtAlong_m457I D τ (e :: Q) t)
    (hinv : ∀ {Q n}, Ty.LoanAtFP σ (e :: Q) n → Ty.LoanAtFP σ₀ Q n)
    (h : Ty.TgtShrOnU_m489A D Γ σ₀ τ₀ Q) : Ty.TgtShrOnU_m489A D Γ σ τ (e :: Q) := by
  obtain ⟨P₁, P₂, ρ, τ', rfl, ht, hd, hn⟩ := h
  exact ⟨e :: P₁, P₂, ρ, τ', rfl, hT ht, hd,
    fun ⟨α, σ₁, P₂', hP, hl, hle⟩ => hn ⟨α, σ₁, P₂', hP, hinv hl, hle⟩⟩

/-- Through the two source steps into a field of a present variant of a set of variants
    (round m639A; `hT`: their target tracking; `hinv`: their source inversion). -/
theorem Ty.TgtShrOnU_m489A.liftV {D : DeclCtx} {Γ : LftCtx} {σ σ₀ τ τ₀ : Ty} {n k : Nat}
    {Q : PathElems}
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t →
      Ty.TgtAlong_m457I D τ (.field n :: .field k :: Q) t)
    (hinv : ∀ {Q x}, Ty.LoanAtFP σ (.field n :: .field k :: Q) x → Ty.LoanAtFP σ₀ Q x)
    (h : Ty.TgtShrOnU_m489A D Γ σ₀ τ₀ Q) :
    Ty.TgtShrOnU_m489A D Γ σ τ (.field n :: .field k :: Q) := by
  obtain ⟨P₁, P₂, ρ, τ', rfl, ht, hd, hn⟩ := h
  exact ⟨.field n :: .field k :: P₁, P₂, ρ, τ', rfl, hT ht, hd,
    fun ⟨α, σ₁, P₂', hP, hl, hle⟩ => hn ⟨α, σ₁, P₂', hP, hinv hl, hle⟩⟩

/-- Through a target peel (the source unchanged). -/
theorem Ty.TgtShrOnU_m489A.peel {D : DeclCtx} {Γ : LftCtx} {σ τ τ' : Ty} {Q : PathElems}
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ' Q t → Ty.TgtAlong_m457I D τ Q t)
    (h : Ty.TgtShrOnU_m489A D Γ σ τ' Q) : Ty.TgtShrOnU_m489A D Γ σ τ Q := by
  obtain ⟨P₁, P₂, ρ, τ'', rfl, ht, hd, hn⟩ := h
  exact ⟨P₁, P₂, ρ, τ'', rfl, hT ht, hd, hn⟩

/-! ### DESC-TRACK with the index bounded: INDEX-UP on BC views -/

/-- Proof-only (m489A): the fourth tracked component — the reached index retargets to the source
    index along the reached path, or the target path passes a shared-loan type node with a live
    region not covered by the source's own shared loan there (`Ty.TgtShrOnU_m489A`). -/
def Ty.IdxUp_m489A (D : DeclCtx) (Γ : LftCtx) (Α Α' : LftSet) (σ τ : Ty) (P : PathElems) :
    Prop :=
  AlphaRetarget Γ Α' (Ty.alphaFP_m489A Γ Α σ P) ∨ Ty.TgtShrOnU_m489A D Γ σ τ P

/-- Proof-only (m489A): **DESC-TRACK with INDEX-UP** — `SubtypeTF.FieldDescTr_m457I` with, in both
    outcomes, the reached index bounded by the source index along the reached path
    (`Ty.IdxUp_m489A`). -/
def SubtypeTF.FieldDescUp_m489A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (P : PathElems) (u : Ty) : Prop :=
  (∃ t Α', SubtypeTF D Δ Γ Α' u t ∧ SubtypeTF.DescTgt_m186B D Δ τ t ∧
    Ty.TgtAlong_m457I D τ P t ∧ LftSet.ArlBound Γ Α τ Α' ∧ Ty.SrcSLB_m457I Γ Α τ σ P ∧
    Ty.IdxUp_m489A D Γ Α Α' σ τ P ∧
    ∀ w σ', Ty.LoanReplaceFP σ P u w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ P₁ P₂ u₁ t Α', P = P₁ ++ P₂ ∧ Ty.LoanAtFP σ P₁ u₁ ∧ SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧
    SubtypeTF.DescTgt_m186B D Δ τ t ∧ Ty.TgtAlong_m457I D τ P₁ t ∧
    LftSet.ArlBound Γ Α τ Α' ∧ Ty.SrcSLB_m457I Γ Α τ σ P₁ ∧ Ty.IdxUp_m489A D Γ Α Α' σ τ P₁ ∧
    ∀ w σ', Ty.LoanReplaceFP σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α σ' τ)

namespace SubtypeTF.FieldDescUp_m489A

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- Forget the index component. -/
theorem toTr {Α : LftSet} {σ τ u : Ty} {P : PathElems}
    (h : SubtypeTF.FieldDescUp_m489A D Δ Γ Α σ τ P u) :
    SubtypeTF.FieldDescTr_m457I D Δ Γ Α σ τ P u := by
  rcases h with ⟨t, Β, hs, ht, hT, hB, hS, -, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT, hB, hS, -, hr⟩
  · exact .inl ⟨t, Β, hs, ht, hT, hB, hS, hr⟩
  · exact .inr ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT, hB, hS, hr⟩

/-- Through a target peel (no path element): the source unchanged, the rebuild composed. -/
theorem peel {Α Α' : LftSet} {σ τ τ' u : Ty} {P : PathElems}
    (h : SubtypeTF.FieldDescUp_m489A D Δ Γ Α' σ τ' P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ')
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ' Q t → Ty.TgtAlong_m457I D τ Q t)
    (hs : τ'.lifetimes ⊆ τ.lifetimes) (hB : LftSet.ArlBound Γ Α τ Α')
    (hidx : ∀ {Q x Α''}, Ty.LoanAtFP σ Q x → Ty.IdxUp_m489A D Γ Α' Α'' σ τ' Q →
      Ty.IdxUp_m489A D Γ Α Α'' σ τ Q)
    (hσ : Ty.LoanAtFP σ P u)
    (hreb : ∀ {s}, SubtypeTF D Δ Γ Α' s τ' → SubtypeTF D Δ Γ Α s τ) :
    SubtypeTF.FieldDescUp_m489A D Δ Γ Α σ τ P u := by
  rcases h with ⟨t, Β, hs', ht, hT', hB', hS, hI, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT', hB', hS, hI, hr⟩
  · exact .inl ⟨t, Β, hs', hτ.trans ht, hT hT', hB'.lift_m457I hB hs, hS.lift hB hs,
      hidx hσ hI, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩
  · exact .inr ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, hτ.trans ht, hT hT', hB'.lift_m457I hB hs,
      hS.lift hB hs, hidx hst hI, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩

/-- Through a source step `e` into the child `σ₀` (a congruence or a source peel). -/
theorem down {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {e : PathElem} {P : PathElems}
    (h : SubtypeTF.FieldDescUp_m489A D Δ Γ Α₀ σ₀ τ₀ P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t → Ty.TgtAlong_m457I D τ (e :: Q) t)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) (hB : LftSet.ArlBound Γ Α τ Α₀)
    (hhead : ∀ x σ₁, e = .loan → σ = .shrLoan (LftVar.ofOpt x) σ₁ → LftSet.SLB_m457I Γ Α τ x)
    (hinv : ∀ {Q n}, Ty.LoanAtFP σ (e :: Q) n → Ty.LoanAtFP σ₀ Q n)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (e :: Q) x)
    (hidx : ∀ {Q x Α''}, (∀ {Q n}, Ty.LoanAtFP σ (e :: Q) n → Ty.LoanAtFP σ₀ Q n) →
      Ty.LoanAtFP σ₀ Q x → Ty.IdxUp_m489A D Γ Α₀ Α'' σ₀ τ₀ Q →
      Ty.IdxUp_m489A D Γ Α Α'' σ τ (e :: Q))
    (hσ₀ : Ty.LoanAtFP σ₀ P u)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (e :: Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ)) :
    SubtypeTF.FieldDescUp_m489A D Δ Γ Α σ τ (e :: P) u := by
  rcases h with ⟨t, Β, hs', ht, hT', hB', hS, hI, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT', hB', hS, hI, hr⟩
  · refine .inl ⟨t, Β, hs', hτ.trans ht, hT hT', hB'.lift_m457I hB hs,
      Ty.SrcSLB_m457I.cons hhead hinv hS hB hs, hidx hinv hσ₀ hI, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨e :: P₁, P₂, u₁, t, Β, by rw [hP]; rfl, hstep hst, hj, hτ.trans ht, hT hT',
      hB'.lift_m457I hB hs, Ty.SrcSLB_m457I.cons hhead hinv hS hB hs, hidx hinv hst hI,
      fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

/-- Through the two source steps into a field of a present variant of a set of variants (round
    m639A; `SubtypeTF.FieldDescTr_m457I.downV_m639` with the index component). -/
theorem downV {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {n k : Nat} {P : PathElems}
    (h : SubtypeTF.FieldDescUp_m489A D Δ Γ Α₀ σ₀ τ₀ P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t →
      Ty.TgtAlong_m457I D τ (.field n :: .field k :: Q) t)
    (hs : τ₀.lifetimes ⊆ τ.lifetimes) (hB : LftSet.ArlBound Γ Α τ Α₀)
    (hinv : ∀ {Q x}, Ty.LoanAtFP σ (.field n :: .field k :: Q) x → Ty.LoanAtFP σ₀ Q x)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (.field n :: .field k :: Q) x)
    (hidx : ∀ {Q x Α''}, Ty.LoanAtFP σ₀ Q x → Ty.IdxUp_m489A D Γ Α₀ Α'' σ₀ τ₀ Q →
      Ty.IdxUp_m489A D Γ Α Α'' σ τ (.field n :: .field k :: Q))
    (hσ₀ : Ty.LoanAtFP σ₀ P u)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (.field n :: .field k :: Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ)) :
    SubtypeTF.FieldDescUp_m489A D Δ Γ Α σ τ (.field n :: .field k :: P) u := by
  rcases h with ⟨t, Β, hs', ht, hT', hB', hS, hI, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hT', hB', hS, hI, hr⟩
  · refine .inl ⟨t, Β, hs', hτ.trans ht, hT hT', hB'.lift_m457I hB hs,
      Ty.SrcSLB_m457I.consV hinv hS hB hs, hidx hσ₀ hI, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨.field n :: .field k :: P₁, P₂, u₁, t, Β, by rw [hP]; rfl, hstep hst, hj,
      hτ.trans ht, hT hT', hB'.lift_m457I hB hs, Ty.SrcSLB_m457I.consV hinv hS hB hs,
      hidx hst hI, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

end SubtypeTF.FieldDescUp_m489A

/-- The index component through a step whose source index is the child's (`heq`). -/
theorem Ty.IdxUp_m489A.of_eq {D : DeclCtx} {Γ : LftCtx} {Α Α₀ Α'' : LftSet} {σ σ₀ τ τ₀ : Ty}
    {e : PathElem} {Q : PathElems}
    (heq : Ty.alphaFP_m489A Γ Α σ (e :: Q) = Ty.alphaFP_m489A Γ Α₀ σ₀ Q)
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t → Ty.TgtAlong_m457I D τ (e :: Q) t)
    (hinv : ∀ {Q n}, Ty.LoanAtFP σ (e :: Q) n → Ty.LoanAtFP σ₀ Q n)
    (h : Ty.IdxUp_m489A D Γ Α₀ Α'' σ₀ τ₀ Q) : Ty.IdxUp_m489A D Γ Α Α'' σ τ (e :: Q) := by
  rcases h with h | h
  · exact .inl (by rw [heq]; exact h)
  · exact .inr (h.lift hT hinv)

/-- The index component through the two source steps into a field of a present variant of a set
    of variants whose source index is the child's (`heq`; round m639A). -/
theorem Ty.IdxUp_m489A.of_eqV {D : DeclCtx} {Γ : LftCtx} {Α Α₀ Α'' : LftSet} {σ σ₀ τ τ₀ : Ty}
    {n k : Nat} {Q : PathElems}
    (heq : Ty.alphaFP_m489A Γ Α σ (.field n :: .field k :: Q) = Ty.alphaFP_m489A Γ Α₀ σ₀ Q)
    (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ₀ Q t →
      Ty.TgtAlong_m457I D τ (.field n :: .field k :: Q) t)
    (hinv : ∀ {Q x}, Ty.LoanAtFP σ (.field n :: .field k :: Q) x → Ty.LoanAtFP σ₀ Q x)
    (h : Ty.IdxUp_m489A D Γ Α₀ Α'' σ₀ τ₀ Q) :
    Ty.IdxUp_m489A D Γ Α Α'' σ τ (.field n :: .field k :: Q) := by
  rcases h with h | h
  · exact .inl (by rw [heq]; exact h)
  · exact .inr (h.liftV hT hinv)

/-- The index component through a source shared-loan peel (Subsumed / Dead-Left): the source
    index gains the loan's region, the descent's does not. -/
theorem Ty.IdxUp_m489A.of_shrPeel {D : DeclCtx} {Γ : LftCtx} {Α Α'' : LftSet} {α : Option LftVar}
    {σ₀ τ x : Ty} {Q : PathElems} (hσ₀ : Ty.LoanAtFP σ₀ Q x)
    (h : Ty.IdxUp_m489A D Γ Α Α'' σ₀ τ Q) :
    Ty.IdxUp_m489A D Γ Α Α'' (.shrLoan α σ₀) τ (.loan :: Q) := by
  rcases h with h | h
  · refine .inl ?_
    simp only [Ty.alphaFP_m489A]
    exact h.trans (hσ₀.alphaFP_mono_m489A (AlphaRetarget.of_subset (Finset.subset_insert _ _)))
  · exact .inr (h.lift .srcLoan fun h => by cases h with | shrLoan h => exact h)

/-- A target shared-loan region covered by the source's own shared-loan region (or dead) keeps the
    retarget across the two insertions. -/
theorem AlphaRetarget.cover_shr_m489A {Γ : LftCtx} {Α : LftSet} {a ρ : Option Lifetime}
    (h : LftDead Γ ρ ∨ LftLe Γ ρ a) : AlphaRetarget Γ (insert ρ Α) (insert a Α) :=
  (AlphaRetarget.of_subset (Finset.subset_insert a Α)).insert_head
    (h.imp id fun hle => ⟨a, Finset.mem_insert_self a Α, hle⟩)

/-- The index component of a congruent decomposition (`LoanCongrFP`): its index is the source
    index, unless it crosses a shared-loan congruence at a live target region not covered by the
    source's region. -/
theorem LoanCongrFP.idxUp_m489A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {σ τ u t : Ty} {P : PathElems} (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') :
    ∀ {x}, Ty.LoanAtFP σ P x → Ty.IdxUp_m489A D Γ Α Α' σ τ P := by
  induction h with
  | nil _ => exact fun _ => .inl (by simpa only [Ty.alphaFP_nil_m489A] using AlphaRetarget.same)
  | box _ ih =>
      intro x hx
      cases hx with
      | box hx' =>
          exact (ih hx').of_eq (by simp only [Ty.alphaFP_m489A]) .box
            fun h => by cases h with | box h => exact h
  | mutBorrow _ _ _ _ ih =>
      intro x hx
      cases hx with
      | mutBorrow hx' =>
          exact (ih hx').of_eq (by simp only [Ty.alphaFP_m489A, LftVar.monadLift_eq_ofOpt,
            LftVar.toFree?_ofOpt]) .mutBorrow fun h => by cases h with | mutBorrow h => exact h
  | tuple hget hget' _ _ _ ih =>
      intro x hx
      cases hx with
      | tuple hg hx' =>
          rw [hget] at hg
          cases hg
          exact (ih hx').of_eq (by simp only [Ty.alphaFP_m489A, hget]) (.tuple hget') fun h => by
            cases h with
            | tuple hg' h' =>
                rw [hget] at hg'
                cases hg'
                exact h'
  | cons hget hget' _ _ _ _ _ _ ih =>
      intro x hx
      cases hx with
      | cons hg hx' =>
          rw [hget] at hg
          cases hg
          exact (ih hx').of_eq (by simp only [Ty.alphaFP_m489A, hget]) (.cons hget') fun h => by
            cases h with
            | cons hg' h' =>
                rw [hget] at hg'
                cases hg'
                exact h'
  | mutLoan _ _ ih =>
      intro x hx
      cases hx with
      | mutLoan hx' =>
          exact (ih hx').of_eq (by simp only [Ty.alphaFP_m489A]) .mutLoan
            fun h => by cases h with | mutLoan h => exact h
  | @shrLoan _ _ α β _ _ _ _ _ hle _ ih =>
      intro x hx
      cases hx with
      | shrLoan hx' =>
          by_cases hcov : LftDead Γ β ∨ LftLe Γ β α
          · rcases ih hx' with h | h
            · refine .inl ?_
              simp only [Ty.alphaFP_m489A, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
              exact h.trans (hx'.alphaFP_mono_m489A (AlphaRetarget.cover_shr_m489A hcov))
            · exact .inr (h.lift .shrLoan fun h => by cases h with | shrLoan h => exact h)
          · refine .inr ⟨[], _, _, _, rfl, .nil, ?_, ?_⟩
            · simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
              exact fun hd => hcov (.inl hd)
            · rintro ⟨α', σ₁, P₂', -, hl, hle'⟩
              obtain ⟨rfl, -⟩ := Ty.shrLoan.inj hl.nil_inv
              simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hle'
              exact hcov (.inr hle')
  | ite0 _ _ ih =>
      intro x hx
      cases hx with
      | ite0 hx' =>
          exact (ih hx').of_eq (by simp only [Ty.alphaFP_m489A, if_true]) .ite0
            fun h => by cases h with | ite0 h => exact h
  | ite1 _ _ ih =>
      intro x hx
      cases hx with
      | ite1 hx' =>
          exact (ih hx').of_eq (by simp only [Ty.alphaFP_m489A, one_ne_zero, if_false, if_true]) .ite1
            fun h => by cases h with | ite1 h => exact h
  | variants _ _ hl hl' hσ hτ _ _ ih =>
      intro x hx
      cases hx with
      | variants hl₀ hk₀ hx' =>
          rw [hl] at hl₀
          cases hl₀
          rw [hσ] at hk₀
          cases hk₀
          exact (ih hx').of_eqV (by simp only [Ty.alphaFP_m489A, hl, hσ])
            (fun h => .srcVariants (.inl ⟨_, _, _, rfl, hl', hτ⟩) h) fun h => by
              cases h with
              | variants hl₁ hk₁ h' =>
                  rw [hl] at hl₁
                  cases hl₁
                  rw [hσ] at hk₁
                  cases hk₁
                  exact h'

/-- The index component through a target peel keeping the descent's index. -/
theorem Ty.IdxUp_m489A.peelT {D : DeclCtx} {Γ : LftCtx} {Α Α'' : LftSet} {σ τ τ' : Ty}
    {Q : PathElems} (hT : ∀ {Q t}, Ty.TgtAlong_m457I D τ' Q t → Ty.TgtAlong_m457I D τ Q t)
    (h : Ty.IdxUp_m489A D Γ Α Α'' σ τ' Q) : Ty.IdxUp_m489A D Γ Α Α'' σ τ Q := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (h.peel hT)

/-- The index component at the start of the path (an outcome at `[]` at the start index). -/
theorem Ty.IdxUp_m489A.nil {D : DeclCtx} {Γ : LftCtx} {Α : LftSet} {σ τ : Ty} :
    Ty.IdxUp_m489A D Γ Α Α σ τ [] :=
  .inl (by simpa only [Ty.alphaFP_nil_m489A] using AlphaRetarget.same)

/-- **DESC-TRACK with INDEX-UP** (m489A): `BC.SubtypeTF.fieldDescTr_m457I` with the fourth
    component (`Ty.IdxUp_m489A`). Same induction (the source's size, then the target's); per step
    the reached index stays below the source index — a mutable borrow filters both by the same
    view, a source shared-loan peel (Subsumed / Dead-Left) only enlarges the source side — except
    at a TARGET shared loan (a shared-loan congruence or Subtype-SharedLoan-Right, which insert the
    target's region), where the escape `Ty.TgtShrOn_m482I` holds. -/
theorem SubtypeTF.fieldDescUp_m489A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) : ∀ (n m : Nat) {Α : LftSet} {σ τ : Ty} {P : PathElems} {u : Ty},
      σ.size < n → τ.size < m → Ty.LoanAtFP σ P u → σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ τ → SubtypeTF.FieldDescUp_m489A D Δ Γ Α σ τ P u := by
  intro n
  induction n with
  | zero =>
      intro m Α σ τ P u hn
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ihn =>
  intro m
  induction m with
  | zero =>
      intro Α σ τ P u hn hm
      exact absurd hm (Nat.not_lt_zero _)
  | succ m ihm =>
  intro Α σ τ P u hn hm hσ hwf h
  have child : ∀ {Α₀ : LftSet} {σ₀ τ₀ : Ty} {P₀ : PathElems}, σ₀.size < σ.size →
      Ty.LoanAtFP σ₀ P₀ u → σ₀.WellFormed D Δ → SubtypeTF D Δ Γ Α₀ σ₀ τ₀ →
      SubtypeTF.FieldDescUp_m489A D Δ Γ Α₀ σ₀ τ₀ P₀ u := fun {_ _ τ₀ _} hlt hσ₀ hw₀ h₀ =>
    ihn (τ₀.size + 1) (by omega) (Nat.lt_succ_self _) hσ₀ hw₀ h₀
  cases P with
  | nil =>
      cases hσ.nil_inv
      refine .inl ⟨τ, Α, h, .refl, .nil, .refl, .nil, .nil, fun w σ' hr hw => ?_⟩
      cases hr
      exact hw
  | cons e P =>
  /- round m639A: a set of variants of the source, entered at a field of a present variant (as
     `SubtypeTF.fieldDescTr_m457I`) -/
  have vcase : ∀ {T τs V}, σ = .variants T τs V →
      ((∃ T' τs' V', τ = .variants T' τs' V') ∨ (∃ T' αs' τs', τ = .adt T' αs' τs') ∨
        ∃ T' n' τs' υs', τ = .cons T' n' τs' υs') →
      SubtypeTF.FieldDescUp_m489A D Δ Γ Α σ τ (e :: P) u := by
    intro T τs V hσv hstr
    subst hσv
    cases hσ with
    | @variants _ _ _ nv υs k σ₀ _ P' hl hk hσ' =>
        obtain ⟨τ₀, hc, hτ, hvs, hreb⟩ := SubtypeTF.variants_fieldStep_m638 hD hwf h hstr hl hk
        obtain ⟨hkl, e₀⟩ := List.getElem?_eq_some_iff.mp hk
        have hlt : σ₀.size < (Ty.variants T τs V).size := by
          have h₁ := Tys.size_lt_of_mem (List.mem_of_getElem? hk)
          have h₂ := Variants.size_lt_of_mem (Variants.lookup_mem hl)
          simp only [Ty.size]
          omega
        have hw₀ : σ₀.WellFormed D Δ := by
          rw [← e₀]
          exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hkl
        have hinv : ∀ {Q x}, Ty.LoanAtFP (.variants T τs V) (.field nv :: .field k :: Q) x →
            Ty.LoanAtFP σ₀ Q x := fun h' => by
          cases h' with
          | variants hl₀ hk₀ h'' =>
              rw [hl] at hl₀
              cases hl₀
              rw [hk] at hk₀
              cases hk₀
              exact h''
        exact (child hlt hσ' hw₀ hc).downV hτ (fun h' => .srcVariants hvs h')
          (Ty.VariantsFieldStep_m638.lifetimes_subset hvs) .refl hinv
          (fun h' => .variants hl hk h')
          (fun _ hI => hI.of_eqV (by simp only [Ty.alphaFP_m489A, hl, hk])
            (fun h' => .srcVariants hvs h') hinv) hσ'
          (fun hr => by
            cases hr with
            | variants hl₀ hk₀ hr' =>
                rw [hl] at hl₀
                cases hl₀
                rw [hk] at hk₀
                cases hk₀
                exact ⟨_, hr', hreb _⟩)
  cases h with
  | variants h0 h1 => exact vcase h0 (.inl ⟨_, _, _, h1⟩)
  | variantsAdt h0 h1 => exact vcase h0 (.inr (.inl ⟨_, _, _, h1⟩))
  | variantsCons h0 h1 => exact vcase h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | variantsStruct h0 h1 => exact vcase h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | refl he =>
      subst he
      obtain ⟨Α', hcg⟩ := LoanCongrFP.refl_fwv hD (Γ := Γ) (Α := Α) hσ hwf
      obtain ⟨hT, hB⟩ := hcg.track_m457I
      exact .inl ⟨u, Α', hcg.leaf,
        ⟨fun _ hw' => hσ.wellFormed hw', fun _ hv => hσ.allValid hv⟩, hT, hB, hcg.srcSL_m457I,
        hcg.idxUp_m489A hσ, fun w σ' hr hw => hcg.replace hr hw⟩
  | ifThenElse h0 h1 hc₀ hc₁ =>
      subst h0 h1
      have hw := Ty.WellFormed.ifThenElse_iff.mp hwf
      cases hσ with
      | ite0 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.1 hc₀).down .ite0 .ite0
            (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union]; exact .inl hx) .refl
            (fun _ _ he _ => by cases he) (fun h => by cases h with | ite0 h => exact h)
            .ite0 (fun hi _ hI => hI.of_eq (by simp only [Ty.alphaFP_m489A, if_true]) .ite0 hi) hσ'
            fun hr => ?_
          cases hr with
          | ite0 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc hc₁⟩
      | ite1 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.2 hc₁).down .ite1 .ite1
            (fun x hx => by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx) .refl
            (fun _ _ he _ => by cases he) (fun h => by cases h with | ite1 h => exact h)
            .ite1 (fun hi _ hI => hI.of_eq
              (by simp only [Ty.alphaFP_m489A, one_ne_zero, if_false, if_true]) .ite1 hi) hσ'
            fun hr => ?_
          cases hr with
          | ite1 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc₀ hc⟩
  | mutBorrow h0 h1 hge hp hc hwfp =>
      subst h0 h1
      cases hσ with
      | mutBorrow hσ' =>
          have hwc := (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutBorrow .mutBorrow
            Ty.lifetimes_child_m457I.2.1 .filterLe_m457I (fun _ _ he _ => by cases he)
            (fun h => by cases h with | mutBorrow h => exact h) .mutBorrow
            (fun hi _ hI => hI.of_eq (by simp only [Ty.alphaFP_m489A, LftVar.monadLift_eq_ofOpt,
              LftVar.toFree?_ofOpt]) .mutBorrow hi) hσ' fun hr => ?_
          cases hr with
          | mutBorrow hr' => exact ⟨_, hr', fun hc' => .mutBorrow rfl rfl hge hp hc' hwfp⟩
  | mutLoan h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutLoan .mutLoan
            Ty.lifetimes_child_m457I.2.2.1 .refl (fun _ _ _ h => by cases h)
            (fun h => by cases h with | mutLoan h => exact h) .mutLoan
            (fun hi _ hI => hI.of_eq (by simp only [Ty.alphaFP_m489A]) .mutLoan hi) hσ' fun hr => ?_
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoan rfl rfl hle hc'⟩
  | @shrLoan _ _ _ _ α β τ₂ τ₂' h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .shrLoan .shrLoan
            Ty.lifetimes_child_m457I.2.2.2
            (by simpa only [LftVar.monadLift_eq_ofOpt] using LftSet.ArlBound.insert_shrLoan)
            (fun x σ₁ _ h => by
              simp only [Ty.shrLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inr ⟨β, hle, .inr fun z hz => by subst hz; simp [Ty.lifetimes]⟩)
            (fun h => by cases h with | shrLoan h => exact h)
            .shrLoan (fun {Q x Α''} hi hx hI => by
              by_cases hcov : LftDead Γ β ∨ LftLe Γ β α
              · rcases hI with h | h
                · refine .inl ?_
                  simp only [Ty.alphaFP_m489A, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
                  exact h.trans (hx.alphaFP_mono_m489A (AlphaRetarget.cover_shr_m489A hcov))
                · exact .inr (h.lift .shrLoan hi)
              · refine .inr ⟨[], _, _, _, rfl, .nil, ?_, ?_⟩
                · simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
                  exact fun hd => hcov (.inl hd)
                · rintro ⟨α', σ₁, P₂', -, hl, hle'⟩
                  obtain ⟨rfl, -⟩ := Ty.shrLoan.inj hl.nil_inv
                  simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hle'
                  exact hcov (.inr hle')) hσ' fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoan rfl rfl hle hc'⟩
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      simp only [LftVar.monadLift_eq_ofOpt] at hsub hm ⊢
      have hlt : Ty.size (.mutLoan (LftVar.ofOpt β) τ_f) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      refine (ihm hn hlt hσ hwf hsub).peel .resLoan .peelRes (fun x hx => ?_) .refl
        (fun _ hI => hI.peelT .peelRes) hσ
        fun h' => .resLoanRight (α := α) (β := β)
          (by simp only [LftVar.monadLift_eq_ofOpt]) hd hc₁ hc₂
          (by simpa only [LftVar.monadLift_eq_ofOpt] using h') hw₁ hw₂
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inr hx)
      · exact .inr hx
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      refine (ihm hn hlt hσ hwf hsub).peel .resBorrow .peelRB (fun x hx => ?_) .refl
        (fun _ hI => hI.peelT .peelRB) hσ fun h' => .resBorrowRight rfl h' hwτ
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | @shrLoanSubsumed _ _ _ _ α β τ₂ τ₂' h0 h1 hβ hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .srcLoan
            (Finset.Subset.refl _) .refl
            (fun x σ₁ _ h => by
              simp only [Ty.shrLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inr ⟨β, hle, .inl hβ⟩)
            (fun h => by cases h with | shrLoan h => exact h) .shrLoan
            (fun _ hx hI => hI.of_shrPeel hx) hσ' fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanSubsumed rfl rfl hβ hle hc'⟩
  | box h0 h1 hc =>
      subst h0 h1
      cases hσ with
      | box hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ'
            (Ty.WellFormed.box_iff.mp hwf) hc).down .box .box
            (by simp only [Ty.lifetimes]; exact Finset.Subset.refl _) .refl
            (fun _ _ _ h => by cases h) (fun h => by cases h with | box h => exact h)
            .box (fun hi _ hI => hI.of_eq (by simp only [Ty.alphaFP_m489A]) .box hi) hσ' fun hr => ?_
          cases hr with
          | box hr' => exact ⟨_, hr', fun hc' => .box rfl rfl hc'⟩
  | @tuple _ _ _ _ τs τs' h0 h1 hlen hall =>
      subst h0 h1
      cases hσ with
      | @tuple _ i σ₀ _ _ hget hσ' =>
          obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hc := hall i hi
          rw [e₀] at hc
          have hlt : σ₀.size < (Ty.tuple τs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          refine (child hlt hσ' (Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_of_getElem? hget))
            hc).down (.tuple (List.getElem_mem _)) (.tuple (List.getElem?_eq_getElem _))
            (Ty.lifetimes_tuple_m457I (List.getElem_mem _)) .refl (fun _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | tuple hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .tuple hget h)
            (fun hi _ hI => hI.of_eq (by simp only [Ty.alphaFP_m489A, hget])
              (.tuple (List.getElem?_eq_getElem _)) hi) hσ' fun hr => ?_
          cases hr with
          | tuple hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .tuple rfl rfl (by simpa using hlen) fun j hj => ?_⟩
              have hj' : j < τs.length := by simpa using hj
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hji)]
                exact hall j hj'
  | @bot _ _ _ _ _ A h0 h1 hf hc hwA =>
      subst h0 h1
      exact .inr ⟨[], e :: P, σ, _, Α, rfl, .nil, .inl ⟨A, rfl, .bot rfl rfl hf hc hwA⟩, .refl,
        .nil, .refl, .nil, .nil, fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | mutLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .srcLoan
            (Finset.Subset.refl _) .refl (fun _ _ _ h => by cases h)
            (fun h => by cases h with | mutLoan h => exact h) .mutLoan
            (fun hi _ hI => hI.of_eq (by simp only [Ty.alphaFP_m489A]) .srcLoan hi) hσ' fun hr => ?_
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoanDeadLeft rfl rfl hd hc'⟩
  | @shrLoanDeadLeft _ _ _ _ α τ₂ τ₂' h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl .srcLoan
            (Finset.Subset.refl _) .refl
            (fun x σ₁ _ h => by
              simp only [Ty.shrLoan.injEq, LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at h
              obtain ⟨rfl, rfl⟩ := h
              exact .inl hd)
            (fun h => by cases h with | shrLoan h => exact h) .shrLoan
            (fun _ hx hI => hI.of_shrPeel hx) hσ' fun hr => ?_
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanDeadLeft rfl rfl hd hc'⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : LftDead Γ ρ
      · rw [LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [Ty.size] at hm
          omega
        exact (ihm hn hlt hσ hwf hsub).peel .mutLoan .peelMut Ty.lifetimes_child_m457I.2.2.1 .refl
          (fun _ hI => hI.peelT .peelMut) hσ (.mutLoanRight rfl rfl)
      · exact .inr ⟨[], e :: P, σ, _, Α, rfl, .nil,
          .inr (.inl ⟨ρ, τ', rfl, hρ, hsub, hf⟩),
          by simpa only [LftVar.monadLift_eq_ofOpt] using SubtypeTF.DescTgt_m186B.refl,
          by simpa only [LftVar.monadLift_eq_ofOpt] using Ty.TgtAlong_m457I.nil, .refl, .nil,
          .nil, fun w σ' hr hw => by
            cases hr
            simpa only [LftVar.monadLift_eq_ofOpt] using hw⟩
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .mutLoan .peelMut Ty.lifetimes_child_m457I.2.2.1 .refl
        (fun _ hI => hI.peelT .peelMut) hσ (.mutLoanRight rfl rfl)
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .shrLoan .peelShr Ty.lifetimes_child_m457I.2.2.2
        (by simpa only [LftVar.monadLift_eq_ofOpt] using LftSet.ArlBound.insert_shrLoan)
        (fun {Q x Α''} hx hI => by
          by_cases hcov : LftDead Γ ρ ∨ ∃ (α : Option LftVar) (σ₁ : Ty) (Q' : PathElems),
              Q = .loan :: Q' ∧ σ = .shrLoan α σ₁ ∧ LftLe Γ ρ (LftVar.toFree? α)
          · rcases hI with h | h
            · refine .inl ?_
              rcases hcov with hd | ⟨α, σ₁, Q', rfl, rfl, hle'⟩
              · exact h.trans (hx.alphaFP_mono_m489A (AlphaRetarget.same.insert_head (.inl hd)))
              · simp only [Ty.alphaFP_m489A] at h ⊢
                cases hx with
                | shrLoan hx' =>
                    refine h.trans (hx'.alphaFP_mono_m489A ?_)
                    rw [Finset.insert_comm]
                    exact AlphaRetarget.same.insert_head
                      (.inr ⟨_, Finset.mem_insert_self _ _, hle'⟩)
            · exact .inr (h.peel .peelShr)
          · refine .inr ⟨[], Q, _, _, rfl, .nil, ?_, ?_⟩
            · simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
              exact fun hd => hcov (.inl hd)
            · rintro ⟨α', σ₁, P₂', hQ, hl, hle'⟩
              simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at hle'
              exact hcov (.inr ⟨α', σ₁, P₂', hQ, hl.nil_inv.symm, hle'⟩)) hσ (.shrLoanRight rfl rfl)
  | @cons _ _ _ _ T n τs τs' υs υs' h0 h1 hlenτ hcomp hlenυ hall hwf' =>
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hc := hall k hk
          rw [e₀] at hc
          have hlt : σ₀.size < (Ty.cons T n τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hc).down (.cons (List.getElem_mem _))
            (.cons (List.getElem?_eq_getElem _)) (Ty.lifetimes_cons_m457I (List.getElem_mem _))
            .refl (fun _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | cons hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .cons hget h)
            (fun hi _ hI => hI.of_eq (by simp only [Ty.alphaFP_m489A, hget])
              (.cons (List.getElem?_eq_getElem _)) hi) hσ' fun hr => ?_
          cases hr with
          | cons hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .cons rfl rfl hlenτ hcomp (by simpa using hlenυ)
                (fun j hj => ?_) hwf'⟩
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @consAdt _ _ _ _ T T_d n' αs' τs τs' υs τf hlenTV h0 h1 hd hl hlenτ hc hw hnc hex hf hlenυ hall =>
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hck := hall k hk
          rw [e₀] at hck
          have hlt : σ₀.size < (Ty.cons T n' τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          have hkf : k < τf.length := hlenυ ▸ hk
          have hF : (T_d.fieldTypes n' αs' τs')[k]? = some τf[k] := by
            subst hf
            exact List.getElem?_eq_getElem _
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down (by subst hf; exact .consAdt hd hlenTV _)
            (.consAdt hd hex hF) (Ty.ArlPathAt.fieldType_lifetimes_subset hF) .refl
            (fun _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | cons hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .cons hget h)
            (fun hi _ hI => hI.of_eq (by simp only [Ty.alphaFP_m489A, hget]) (.consAdt hd hex hF) hi)
            hσ' fun hr => ?_
          cases hr with
          | cons hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => .consAdt hlenTV rfl rfl hd hl hlenτ hc hw hnc hex hf
                (by simpa using hlenυ) fun j hj => ?_⟩
              have hj' : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                exact hc'
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj'
  | @consVariants _ _ _ _ T n' τs τs' υs υs' V' h0 h1 hcore hlk hlenυ hall =>
      /- merge m638: a constructor below a set of variants (Subtype-Cons-Variants), as
         `SubtypeTF.fieldDescTr_m457I` -/
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hk' : k < υs'.length := hlenυ ▸ hk
          have hck := hall k hk
          rw [e₀] at hck
          have hlt : σ₀.size < (Ty.cons T n' τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          have hτ : SubtypeTF.DescTgt_m186B D Δ (.variants T τs' V') υs'[k] :=
            ⟨fun _ hw => (Ty.WellFormed.variants_inv hw).2 n' υs' hlk k hk',
              fun _ hv => Ty.ValidLifetimes_variants.mp hv υs' (Variants.lookup_mem hlk) _
                (List.getElem_mem hk')⟩
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down hτ
            (fun h => .variants hlk (List.getElem?_eq_getElem _) h)
            (fun x hx => Ty.mem_lifetimes_variants.mpr
              ⟨_, Variants.lookup_mem hlk, _, List.getElem_mem hk', hx⟩) .refl
            (fun _ _ he _ => by cases he)
            (fun h => by
              cases h with
              | cons hg h' =>
                  rw [hget] at hg
                  cases hg
                  exact h')
            (fun h => .cons hget h)
            (fun hi _ hI => hI.of_eq (by simp only [Ty.alphaFP_m489A, hget])
              (fun h => .variants hlk (List.getElem?_eq_getElem _) h) hi) hσ' fun hr => ?_
          cases hr with
          | @cons _ _ _ _ _ _ σ₀' _ _ _ hg hr' =>
              rw [hget] at hg
              cases hg
              refine ⟨_, hr', fun hc' => ?_⟩
              have hfld : ∀ j (hj : j < (υs.set k σ₀').length) (hj' : j < υs'.length),
                  SubtypeTF D Δ Γ Α (υs.set k σ₀')[j] υs'[j] := by
                intro j hj hj'
                have hj₀ : j < υs.length := by simpa using hj
                by_cases hjk : j = k
                · subst hjk
                  simp only [List.getElem_set_self]
                  exact hc'
                · simp only [List.getElem_set_ne (Ne.symm hjk)]
                  exact hall j hj₀
              have hlen' : (υs.set k σ₀').length = υs'.length := by simpa using hlenυ
              exact .consVariants rfl rfl
                (Subtype.cons_variants_fields hD hcore hwf hlk hlen'
                  fun j hj hj' => (hfld j hj hj').toSubtype)
                hlk hlen' fun j hj => hfld j hj (hlen' ▸ hj)
  | mutBorrowDeadRight h1 hd hf _ hc =>
      exact .inr ⟨[], e :: P, σ, τ, Α, rfl, .nil, .inr (.inr ⟨.inl ⟨_, _, _, h1, hd⟩, hf, h1 ▸ hc⟩),
        .refl, .nil, .refl, .nil, .nil, fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | shrBorrowDeadRight h1 hd hf hc =>
      exact .inr ⟨[], e :: P, σ, τ, Α, rfl, .nil, .inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩),
        .refl, .nil, .refl, .nil, .nil, fun w σ' hr hw => by
          cases hr
          exact hw⟩
  | _ =>
      subst_vars
      cases hσ

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck

/-- **A mutable borrow keeps the retarget** (m482I's `filterLe_mono_m482I`, local copy): the BC side
    filters by the view `α`, the LLBCα side by the initial lifetime `α₀ ≥ α`. -/
theorem BC.AlphaRetarget.filterLe_mono_m489A {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    {α : Option Lifetime} {α₀ : Lifetime} (h : BC.AlphaRetarget Γ Α Α')
    (hα : BC.LftLe Γ α (some α₀)) :
    BC.AlphaRetarget Γ (BC.LftSet.filterLe Γ α Α) (BC.LftSet.filterLe Γ (some α₀) Α') := by
  intro β hβ
  obtain ⟨hl, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hd | ⟨γ', hγ', hγγ'⟩
  · exact ((hl.of_le hβγ).not_dead hd).elim
  · exact .inr ⟨β, BC.LftSet.mem_filterLe.mpr ⟨hl, .trans hle hα, γ', hγ', .trans hβγ hγγ'⟩,
      .reflOld rfl⟩

/-- **The source index of the BC view retargets to the LLBCα index** along a loan-spine path
    (m489A): every crossed view below its initial lifetime, the start indices so related. A
    visible shared loan inserts its region on both sides, a hidden one on neither (it has no BC
    counterpart and `Value.alphaAt` skips it). -/
theorem Value.SLPathFP.alphaFP_le_m489A {Γ : BC.LftCtx} {c : Value} {R : PathElems}
    {R' : BC.PathElems} (h : c.SLPathFP R R') :
    ∀ {Α Α' : BC.LftSet},
      (∀ R₁ R₂ ℓ α₀ α τ_p_0 τ_p w, R = R₁ ++ .deref :: R₂ →
        Read c R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftLe Γ α (some α₀)) →
      BC.AlphaRetarget Γ Α Α' →
      BC.AlphaRetarget Γ (BC.Ty.alphaFP_m489A Γ Α c.toBC R') (Value.alphaAt Γ Α' c R) := by
  induction h with
  | nil =>
      intro Α Α' _ hA
      simpa only [BC.Ty.alphaFP_nil_m489A, Value.alphaAt] using hA
  | @box v P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.toBC, BC.Ty.alphaFP_m489A, Value.alphaAt]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.deref :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) hA
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p v P P' _ ih =>
      intro Α Α' hv hA
      have hα := hv [] P ℓ α₀ α τ_p_0 τ_p v rfl (.base rfl rfl)
      simp only [Value.toBC, BC.Ty.alphaFP_m489A, Value.alphaAt, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.toFree?_ofOpt]
      exact ih (fun R₁ R₂ ℓ' α₀' α' τ_p_0' τ_p' w hR hr =>
        hv (.deref :: R₁) R₂ ℓ' α₀' α' τ_p_0' τ_p' w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) (BC.AlphaRetarget.filterLe_mono_m489A hA hα)
  | @tuple vs i v P P' hget _ ih =>
      intro Α Α' hv hA
      simp only [Value.toBC, BC.Ty.alphaFP_m489A, Value.alphaAt, List.getElem?_map, hget,
        Option.map_some]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.field i :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hr⟩)) hA
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget _ ih =>
      intro Α Α' hv hA
      simp only [Value.toBC, BC.Ty.alphaFP_m489A, Value.alphaAt, List.getElem?_map, hget,
        Option.map_some]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.field i :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hr⟩)) hA
  | @variants T n τs vs V i v P P' hn hget _ ih =>
      intro Α Α' hv hA
      simp only [Value.toBC, BC.Ty.alphaFP_m489A, Value.alphaAt, BC.Variants.lookup_set_self hn,
        List.getElem?_map, hget, Option.map_some]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.field i :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], hr⟩)) hA
  | @fakeMutLoan α v P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.toBC, BC.Ty.alphaFP_m489A, Value.alphaAt]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.loan :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) hA
  | @shrLoanVis ℓ α v P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.toBC, BC.Ty.alphaFP_m489A, Value.alphaAt, if_true,
        BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt]
      exact ih (fun R₁ R₂ ℓ' α₀ α' τ_p_0 τ_p w hR hr =>
        hv (.loan :: R₁) R₂ ℓ' α₀ α' τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) (hA.insert_le BC.LftLe.refl)
  | @shrLoanHid ℓ α v P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.toBC, Value.alphaAt, Bool.false_eq_true, if_false]
      exact ih (fun R₁ R₂ ℓ' α₀ α' τ_p_0 τ_p w hR hr =>
        hv (.loan :: R₁) R₂ ℓ' α₀ α' τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) hA
  | @iteT s v τ_i_0 τ P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.toBC, if_true, BC.Ty.alphaFP_m489A, Value.alphaAt]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.ifThenElse :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) hA
  | @iteF s v τ_i_0 τ P P' _ ih =>
      intro Α Α' hv hA
      simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Ty.alphaFP_m489A, Value.alphaAt,
        one_ne_zero, if_true]
      exact ih (fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
        hv (.ifThenElse :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)) hA

/-- The crossed views of a well-formed value are below their initial lifetimes. -/
theorem Value.WellFormed.views_le_m489A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {c : Value} (hD : D.WellFormed) (hwf : c.WellFormed D Δ Γ Α ad)
    (R : PathElems) :
    ∀ R₁ R₂ ℓ α₀ α τ_p_0 τ_p w, R = R₁ ++ .deref :: R₂ →
      Read c R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftLe Γ α (some α₀) :=
  fun _ _ _ _ _ _ _ _ _ hr => (hwf.read_at hr hD).1

/-- `Ty.IdxUp_m489A` at the BC view of a loan-spine path gives INDEX-UP's component at the LLBCα
    index. -/
theorem Value.SLPathFP.idxUp_m489A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α' : BC.LftSet} {ad : Bool} {c : Value} {τ : BC.Ty} {R : PathElems} {R' : BC.PathElems}
    (hD : D.WellFormed) (hwf : c.WellFormed D Δ Γ Α ad) (hsR : c.SLPathFP R R')
    (hI : BC.Ty.IdxUp_m489A D Γ Α Α' c.toBC τ R') :
    BC.AlphaRetarget Γ Α' (Value.alphaAt Γ Α c R) ∨ BC.Ty.TgtShrOnU_m489A D Γ c.toBC τ R' := by
  rcases hI with hI | hI
  · exact .inl (hI.trans (hsR.alphaFP_le_m489A (hwf.views_le_m489A hD R) BC.AlphaRetarget.same))
  · exact .inr hI

/-- Proof-only (m482I): **INDEX-UP** — DESC-TRACK of a container's content `c` (typed `τ` at `Α`)
    along a loan-spine path, with a FOURTH tracked component: the reached index retargets to the
    LLBCα index of the reached node (`Value.alphaAt Α c R`, resp. at the prefix) unless the target
    path passes a shared-loan type node. The SLPathFP twin of `SubtypeTF.ArlPre`'s
    `AlphaRetarget Α' (alphaS Α σ P₁) ∨ Ty.ArlHasShr τ P₁` (structural sources). -/
def Value.IndexUpStmt_m482I : Prop :=
  ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {c u : Value}
    {τ : BC.Ty} {R : PathElems} {R' : BC.PathElems},
    D.WellFormed → c.WellFormed D Δ Γh Α ad → HasType D Δ Γh Α c τ → c.SLPathFP R R' →
    Read c R u →
    (∃ t Α', BC.SubtypeTF D Δ.toBC Γh Α' u.toBC t ∧ BC.Ty.TgtAlong_m457I D τ R' t ∧
      (BC.AlphaRetarget Γh Α' (Value.alphaAt Γh Α c R) ∨ BC.Ty.TgtShrOn_m482I D τ R') ∧
      ∀ w σ', BC.Ty.LoanReplaceFP c.toBC R' u.toBC w σ' → BC.SubtypeTF D Δ.toBC Γh Α' w t →
        BC.SubtypeTF D Δ.toBC Γh Α σ' τ) ∨
    (∃ (R₁ R₂ : PathElems) (P₁ : BC.PathElems) (u₁ : Value) (t : BC.Ty) (Α' : BC.LftSet),
      R = R₁ ++ R₂ ∧ c.SLPathFP R₁ P₁ ∧ Read c R₁ u₁ ∧
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' u₁.toBC t ∧ BC.Ty.TgtAlong_m457I D τ P₁ t ∧
      (BC.AlphaRetarget Γh Α' (Value.alphaAt Γh Α c R₁) ∨ BC.Ty.TgtShrOn_m482I D τ P₁) ∧
      ∀ w σ', BC.Ty.LoanReplaceFP c.toBC P₁ u₁.toBC w σ' → BC.SubtypeTF D Δ.toBC Γh Α' w t →
        BC.SubtypeTF D Δ.toBC Γh Α σ' τ)

/-- **DESC-TRACK with INDEX-UP on a value** (m489A): `BC.SubtypeTF.fieldDescUp_m489A` on the BC
    view of a well-formed content along a loan-spine path. -/
theorem Value.descUp_m489A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet}
    {ad : Bool} {c u : Value} {τ : BC.Ty} {R : PathElems} {R' : BC.PathElems}
    (hD : D.WellFormed) (hwf : c.WellFormed D Δ Γh Α ad) (hty : HasType D Δ Γh Α c τ)
    (hsR : c.SLPathFP R R') (hru : Read c R u) :
    BC.SubtypeTF.FieldDescUp_m489A D Δ.toBC Γh Α c.toBC τ R' u.toBC := by
  have hfwf : c.toBC.WellFormed D Δ.toBC := (hwf.weak hD).toBCWF
  exact BC.SubtypeTF.fieldDescUp_m489A hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    (hsR.read_toBC hru) hfwf (BC.Subtype.toTransFree hD hfwf hty)

/-- **INDEX-UP** (m482I's `Value.IndexUpStmt_m482I`, proved in round m489A). -/
theorem Value.indexUp_m489A : Value.IndexUpStmt_m482I := by
  intro D Δ Γh Α ad c u τ R R' hD hwf hty hsR hru
  rcases Value.descUp_m489A hD hwf hty hsR hru with
    ⟨t, Α', hs, -, hT, -, -, hI, hr⟩ | ⟨P₁, P₂, u₁, t, Α', hP, hst, hj, -, hT, -, -, hI, hr⟩
  · exact .inl ⟨t, Α', hs, hT, (hsR.idxUp_m489A hD hwf hI).imp_right (·.toTgtShrOn), hr⟩
  · obtain ⟨R₁, R₂, rfl, hs₁, -⟩ := hsR.split_fwv hP hst
    obtain ⟨N, hN, -⟩ := Read.split hru
    have hst' := hs₁.read_toBC hN
    cases BC.Ty.LoanAtFP.det_fwv hst hst'
    exact .inr ⟨R₁, R₂, P₁, N, t, Α', rfl, hs₁, hN, hj, hT,
      (hs₁.idxUp_m489A hD hwf hI).imp_right (·.toTgtShrOn), hr⟩

/-- **DESC-TRACK with INDEX-UP at an activated node** (m489A; `Value.actDescTr_of_wf_m470I` with the
    fourth component): the descent of the content's stored typing along a loan-spine path. -/
theorem Value.actDescUp_m489A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u c n : Value} {τ_s : BC.Ty} {R : PathElems} {R' : BC.PathElems}
    (hD : D.WellFormed) (hwfu : u.WellFormed D Δ Γh Α ad) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hsR : c.SLPathFP R R') (hrn : Read c R n) :
    BC.SubtypeTF.FieldDescUp_m489A D Δ.toBC Γh Α c.toBC τ_s R' n.toBC := by
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hty : HasType D Δ Γh Α c τ_s := by
    cases u with
    | activatedResBorrow =>
        simp only [Value.actStored, Value.childAt, Option.some.injEq] at hs hc
        subst hs hc
        exact hwfu.2.2
    | activatedResLoan =>
        simp only [Value.actStored, Value.childAt, Option.some.injEq] at hs hc
        subst hs hc
        exact hwfu.2.2.2
    | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | tuple | variants | box | adt | bot | fnPtr
      | ifThenElse => simp [Value.actStored] at hs
  exact Value.descUp_m489A hD hwfc hty hsR hrn

/-- **SYNC-A's two index-reading premises from INDEX-UP's first disjunct** (m482I's composition,
    moved from scratch): the descent's Subtype-ReservedLoan premise `τ_f ≤ F` at `Α'` and
    `Α' ⊑ Ιv` give the header raise and, with the node's own content typing at `Ιv`, the content's
    re-check of `Env.ActLowerAStep_m424A`. -/
theorem Env.syncA_premises_of_up_m482I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Α' Ιv : BC.LftSet} {a β : Option Lifetime} {τ_p τ_c τ_f F : BC.Ty} {c : Value}
    (hf : BC.SubtypeTF D Δ.toBC Γh Α' τ_f F) (hup : BC.AlphaRetarget Γh Α' Ιv)
    (hcty : BC.Subtype D Δ.toBC Γh Ιv c.toBC (.mutLoan β τ_f)) :
    BC.Subtype D Δ.toBC Γh Ιv (.resLoan a τ_p τ_c β τ_f) (.resLoan a τ_p τ_c β F) ∧
      BC.Subtype D Δ.toBC Γh Ιv c.toBC (.mutLoan β F) := by
  have hfI : BC.Subtype D Δ.toBC Γh Ιv τ_f F := BC.Subtype.retarget_alpha hf.toSubtype hup
  exact ⟨.resLoan rfl rfl .refl .refl .refl .refl hfI, .trans hcty (.mutLoan rfl rfl .refl hfI)⟩

/-! ### SYNC (exit cascade kind 4) on a loan spine of a fold field -/

/-- Proof-only (round m489A): **the SYNC data on a LOAN SPINE** — `Env.ActSyncData_m335A` with the
    structural path `P` of the fold field replaced by an `SLPathFP` path (BC image `P'`) and the
    descent's index `Α'` (the field typing reaches `u` by the Subtype-ReservedLoan congruence at the
    image `⌊α' res (Pp|C') β' F⌋` at `Α'`, with the rebuild of the field typing through
    `BC.Ty.LoanReplaceFP`), bounded by the node's LLBCα index (`hup`: INDEX-UP's first disjunct,
    `Value.indexUp_m489A`; off a target-side shared-loan type node). Round m556A (R-ANC-D): the
    container's anchor `ζ` is any DEAD anchor (`none` included). -/
def Env.ActSyncDataLS_m489A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (u : Value) (F : BC.Ty) : Prop :=
  ∃ (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (hk : k < vs.length) (P : PathElems) (P' : BC.PathElems) (a : Option Lifetime)
    (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value) (T_d : BC.TypeDecl)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (α' : Option Lifetime) (Pp C' : BC.Ty) (β' : Option Lifetime) (Α' : BC.LftSet),
    Q = Q₀ ++ .field k :: P ∧ root.FoldedSpineAlong Q₀ ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ BC.LftDead (Env.hctx Γ Ω) ζ ∧
    vs[k].SLPathFP P P' ∧ Read vs[k] P u ∧ u = .activatedResLoan a τ_p τ_c β τ_f c ∧
    D.HasTypeDecl T T_d ∧
    (∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC P' (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC
        w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.resLoan α' Pp C' β' F) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    BC.AlphaRetarget (Env.hctx Γ Ω) Α'
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) ∧
    (BC.Ty.resLoan α' Pp C' β' F).WellFormed D Δ.toBC ∧
    BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.resLoan α' Pp C' β' F) ∧
    BC.LftGe (Env.hctx Γ Ω) a α' ∧ BC.LftLe (Env.hctx Γ Ω) β β' ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ Pp τ_p ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) a Α') τ_c C' ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' τ_f F ∧
    F.eraseLifetimes = τ_f.eraseLifetimes

/-- **SYNC on a loan spine is an ActLOWER** (round m489A; `Env.actLower_sync_m335A` with the
    structural path generalized to an `SLPathFP` path): the header raise and the content's
    re-check are the descent's future premise `τ_f ≤ F` at `Α'`, moved to the node's LLBCα index
    by INDEX-UP (`Env.syncA_premises_of_up_m482I`); the field re-check is the descent's rebuild with
    the Subtype-ReservedLoan congruence at `Α'`. -/
theorem Env.actLower_syncLS_m489A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {u : Value} {F : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q⟩) (hsd : Env.ActSyncDataLS_m489A D Δ Γ Ω root Q u F) :
    ∃ out, Write root Q (u.arlSetFuture_m335A F) out ∧
      Env.ActLowerStep D Δ Γ i Ω (Ω.update i out) := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, P', a, τ_p, τ_c, β, τ_f, c, T_d, hk', α',
    Pp, C', β', Α', rfl, hQ₀, hrK, hζ, hP, hrN, rfl, hT, hreb, hup, hwfQ, hvQ, hge, hle, hp, hc,
    hf, herase⟩ := hsd
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hnwf := Value.WellFormed.read_at_spine hrN (hwfK.foldedField hk).1
    (Value.LoanSpineAlong.foldedSpine P hP.loanSpine)
  have hnwf₀ := hnwf
  obtain ⟨-, hNty, -, hcty⟩ := hnwf₀
  obtain ⟨hpc, -, hwp, hwc, -, hcla, hclb⟩ := BC.Ty.WellFormed.resLoan_iff.mp hNty
  obtain ⟨-, hcPF, hwP', -, hwF, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwfQ
  obtain ⟨-, -, -, -, hvF⟩ := BC.Ty.ValidLifetimes_resLoan.mp hvQ
  have hpF : BC.Compat D τ_p F := (hp.toSubtype.wf_compat hD hwP').symm.trans hcPF
  obtain ⟨hhdr, hre⟩ := Env.syncA_premises_of_up_m482I (τ_p := τ_p) (τ_c := τ_c) (a := a) hf hup hcty
  obtain ⟨f', hwP⟩ := read_write_exists hrN (Value.activatedResLoan a τ_p τ_c β F c)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  refine ⟨out, Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK,
    x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, F, c, f',
    hget, hQ₀, hrK, hwK, hwfK, hP.loanSpine, hrN, hwP, hhdr,
    BC.Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpF, hwp, hwc, hwF, hcla, hclb⟩, hvF, hre, ?_, hnwf, ?_,
    ⟨herase, fun h => absurd hcur (Nat.not_lt.mpr h), fun _ => hcf⟩, rfl⟩
  · exact fun h => absurd hcur (Nat.not_lt.mpr h)
  · intro T_d' hT' _
    cases hT.unique hT'
    rw [BC.LftCtx.killOpt_of_dead_m556A hζ]
    exact (hreb _ _ (hP.write_toBC hrN hwP)
      (.resLoan (by simp [Value.toBC]) rfl hge hle hp hc (.refl rfl) hwP')).toSubtype

end BorrowCheck.LLBCA
