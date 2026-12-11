module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF521a

/-! # The loan-aware field descent with its target core (round m509B)

Proof-only (`reports/bc3-wB-m509.md`). `BC.SubtypeTF.fieldDesc_fwv` descends a trans-free
subtyping `σ ≤ τ` along a path `P` of the source through structural heads, mutable / shared loans
and if-then-else branches (`BC.Ty.LoanAtFP`), with an existential target node and index. Two
descents of sources that agree above `P` (e.g. a fold field before and after a fold-pass move, at
`∅` and at the fold's value index) may choose different rules at the loans (a source peel, a target
peel, a congruence), so their target nodes are not literally equal; they are equal **up to the
loan layers of the target**:

* `BC.Ty.Strip_m509B t c`: `t` with its leading mutable / shared loan types removed, a reserved
  loan type read as (the mutable loan of) its future type, a reserved borrow type as the mutable
  borrow type it reverses (the -Right peels Subtype-MutableLoan-Right, -SharedLoan-Right,
  -ReservedLoan-Right, -ReservedBorrow-Right, and RightForget at a dead region); a function;
* `BC.Ty.CoreAlong_m509B D σ τ P c`: the core `c` of the target node reached along `P`: at every
  structural element the stripped target's head matches (box, mutable borrow, tuple, constructor,
  if-then-else, or an ADT type unfolded into the constructor's field types, Subtype-Cons-Adt); a
  loan element of the source leaves the target's core unchanged. It reads only the source's heads
  along `P`, so it is the same for two sources that agree above `P` (`BC.Ty.CoreAlong_m509B.det`).

`BC.SubtypeTF.coreDesc_m509B` is `fieldDesc_fwv` with the core recorded in both outcomes.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m509B): a type that is not a loan layer of the target (mutable / shared /
    reserved loan type, reserved borrow type). -/
def Ty.NotLayer_m509B : Ty → Prop
  | .mutLoan .. | .shrLoan .. | .resLoan .. | .resBorrow .. => False
  | _ => True

/-- Proof-only (round m509B): **`t` strips to `c`** — its leading loan layers peeled as the -Right
    rules peel them. -/
inductive Ty.Strip_m509B : Ty → Ty → Prop
  | mutLoan {α : Option LftVar} {τ c : Ty} : Ty.Strip_m509B τ c → Ty.Strip_m509B (.mutLoan α τ) c
  | shrLoan {α : Option LftVar} {τ c : Ty} : Ty.Strip_m509B τ c → Ty.Strip_m509B (.shrLoan α τ) c
  | resLoan {α β : Option LftVar} {τ_p τ_c τ_f c : Ty} :
      Ty.Strip_m509B τ_f c → Ty.Strip_m509B (.resLoan α τ_p τ_c β τ_f) c
  | resBorrow {α β : Option LftVar} {τ_p τ_f : Ty} :
      Ty.Strip_m509B (.resBorrow α τ_p β τ_f) (.mutBorrow β τ_f τ_p)
  | base {t : Ty} : t.NotLayer_m509B → Ty.Strip_m509B t t

namespace Ty.Strip_m509B

theorem det {t c c' : Ty} (h : Ty.Strip_m509B t c) (h' : Ty.Strip_m509B t c') : c = c' := by
  induction h with
  | mutLoan _ ih =>
      cases h' with
      | mutLoan h' => exact ih h'
      | base hn => exact hn.elim
  | shrLoan _ ih =>
      cases h' with
      | shrLoan h' => exact ih h'
      | base hn => exact hn.elim
  | resLoan _ ih =>
      cases h' with
      | resLoan h' => exact ih h'
      | base hn => exact hn.elim
  | resBorrow =>
      cases h' with
      | resBorrow => rfl
      | base hn => exact hn.elim
  | base hn =>
      cases h' with
      | base => rfl
      | mutLoan => exact hn.elim
      | shrLoan => exact hn.elim
      | resLoan => exact hn.elim
      | resBorrow => exact hn.elim

/-- Every type strips. -/
theorem exists_ : ∀ t : Ty, ∃ c, Ty.Strip_m509B t c
  | .mutLoan _ τ => (exists_ τ).imp fun _ h => .mutLoan h
  | .shrLoan _ τ => (exists_ τ).imp fun _ h => .shrLoan h
  | .resLoan _ _ _ _ τ_f => (exists_ τ_f).imp fun _ h => .resLoan h
  | .resBorrow .. => ⟨_, .resBorrow⟩
  | .lit .. | .symbolic .. | .var .. | .box .. | .tuple .. | .adt .. | .cons .. | .mutBorrow ..
  | .shrBorrow .. | .bot .. | .ifThenElse .. | .fnPtr .. | .variants .. => ⟨_, .base trivial⟩

/-- A mutable loan layer of the reservation's future. -/
theorem of_resLoanFut {α β : Option LftVar} {τ_p τ_c τ_f c : Ty}
    (h : Ty.Strip_m509B (.mutLoan β τ_f) c) : Ty.Strip_m509B (.resLoan α τ_p τ_c β τ_f) c := by
  cases h with
  | mutLoan h => exact .resLoan h
  | base hn => exact hn.elim

/-- The reversed borrow of a reserved borrow type. -/
theorem of_resBorrowRev {α β : Option LftVar} {τ_p τ_f c : Ty}
    (h : Ty.Strip_m509B (.mutBorrow β τ_f τ_p) c) : Ty.Strip_m509B (.resBorrow α τ_p β τ_f) c := by
  cases h with
  | base => exact .resBorrow

end Ty.Strip_m509B

/-- Proof-only (round m509B): **the core of the target node reached along a loan path of the
    source** (see the module docstring). -/
inductive Ty.CoreAlong_m509B (D : DeclCtx) : Ty → Ty → PathElems → Ty → Prop
  | nil {σ τ c : Ty} : Ty.Strip_m509B τ c → Ty.CoreAlong_m509B D σ τ [] c
  | box {σ τ τ₀ c : Ty} {P : PathElems} :
      Ty.Strip_m509B τ (.box τ₀) → Ty.CoreAlong_m509B D σ τ₀ P c →
      Ty.CoreAlong_m509B D (.box σ) τ (.deref :: P) c
  | mutBorrow {α β : Option LftVar} {p q σ τ τ₀ c : Ty} {P : PathElems} :
      Ty.Strip_m509B τ (.mutBorrow β q τ₀) → Ty.CoreAlong_m509B D σ τ₀ P c →
      Ty.CoreAlong_m509B D (.mutBorrow α p σ) τ (.deref :: P) c
  | tuple {σs τs : List Ty} {i : Nat} {σ τ τ₀ c : Ty} {P : PathElems} :
      Ty.Strip_m509B τ (.tuple τs) → σs[i]? = some σ → τs[i]? = some τ₀ →
      Ty.CoreAlong_m509B D σ τ₀ P c → Ty.CoreAlong_m509B D (.tuple σs) τ (.field i :: P) c
  | cons {T : String} {n : Nat} {τs υs τs' υs' : List Ty} {k : Nat} {υ τ τ₀ c : Ty}
      {P : PathElems} :
      Ty.Strip_m509B τ (.cons T n τs' υs') → υs[k]? = some υ → υs'[k]? = some τ₀ →
      Ty.CoreAlong_m509B D υ τ₀ P c → Ty.CoreAlong_m509B D (.cons T n τs υs) τ (.field k :: P) c
  | consAdt {T : String} {T_d : TypeDecl} {n : Nat} {τs υs : List Ty}
      {αs' : List (Option Lifetime)} {τs' : List Ty} {k : Nat} {υ τ τ₀ c : Ty} {P : PathElems} :
      Ty.Strip_m509B τ (.adt T (αs'.map LftVar.ofOpt) τs') → D.HasTypeDecl T T_d →
      υs[k]? = some υ → (T_d.fieldTypes n αs' τs')[k]? = some τ₀ →
      Ty.CoreAlong_m509B D υ τ₀ P c → Ty.CoreAlong_m509B D (.cons T n τs υs) τ (.field k :: P) c
  /-- Round m638B: a constructor application against a set of variants (Subtype-Cons-Variants):
      the target node is the field of the constructor's variant. -/
  | consVariants {T : String} {n : Nat} {τs υs τs' υs' : List Ty} {V' : List (Option (List Ty))}
      {k : Nat} {υ τ τ₀ c : Ty} {P : PathElems} :
      Ty.Strip_m509B τ (.variants T τs' V') → υs[k]? = some υ → Variants.lookup V' n = some υs' →
      υs'[k]? = some τ₀ → Ty.CoreAlong_m509B D υ τ₀ P c →
      Ty.CoreAlong_m509B D (.cons T n τs υs) τ (.field k :: P) c
  /-- Round m638A: a field of a present variant of a source set of variants, against the target
      node of that field in a structural target (`Ty.VariantsFieldStep_m638`). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat} {υs : List Ty}
      {k : Nat} {υ τ X τ₀ c : Ty} {P : PathElems} :
      Ty.Strip_m509B τ X → Variants.lookup V n = some υs → υs[k]? = some υ →
      Ty.VariantsFieldStep_m638 D T n k X τ₀ → Ty.CoreAlong_m509B D υ τ₀ P c →
      Ty.CoreAlong_m509B D (.variants T τs V) τ (.field n :: .field k :: P) c
  | mutLoan {α : Option LftVar} {σ τ c : Ty} {P : PathElems} :
      Ty.CoreAlong_m509B D σ τ P c → Ty.CoreAlong_m509B D (.mutLoan α σ) τ (.loan :: P) c
  | shrLoan {α : Option LftVar} {σ τ c : Ty} {P : PathElems} :
      Ty.CoreAlong_m509B D σ τ P c → Ty.CoreAlong_m509B D (.shrLoan α σ) τ (.loan :: P) c
  | ite0 {s : SymbolicId} {σ₀ σ₁ τ τ₀ τ₁ c : Ty} {P : PathElems} :
      Ty.Strip_m509B τ (.ifThenElse s τ₀ τ₁) → Ty.CoreAlong_m509B D σ₀ τ₀ P c →
      Ty.CoreAlong_m509B D (.ifThenElse s σ₀ σ₁) τ (.field 0 :: P) c
  | ite1 {s : SymbolicId} {σ₀ σ₁ τ τ₀ τ₁ c : Ty} {P : PathElems} :
      Ty.Strip_m509B τ (.ifThenElse s τ₀ τ₁) → Ty.CoreAlong_m509B D σ₁ τ₁ P c →
      Ty.CoreAlong_m509B D (.ifThenElse s σ₀ σ₁) τ (.field 1 :: P) c

namespace Ty.CoreAlong_m509B

variable {D : DeclCtx}

/-- **The core reads the target only through its strip**: a target with the same strips (e.g. a
    loan layer over it) has the same core. -/
theorem transfer {σ τ τ' : Ty} {P : PathElems} {c : Ty}
    (hS : ∀ X, Ty.Strip_m509B τ X → Ty.Strip_m509B τ' X) (h : Ty.CoreAlong_m509B D σ τ P c) :
    Ty.CoreAlong_m509B D σ τ' P c := by
  induction h with
  | nil hs => exact .nil (hS _ hs)
  | box hs h₀ => exact .box (hS _ hs) h₀
  | mutBorrow hs h₀ => exact .mutBorrow (hS _ hs) h₀
  | tuple hs hσ hτ h₀ => exact .tuple (hS _ hs) hσ hτ h₀
  | cons hs hσ hτ h₀ => exact .cons (hS _ hs) hσ hτ h₀
  | consAdt hs hT hσ hτ h₀ => exact .consAdt (hS _ hs) hT hσ hτ h₀
  | consVariants hs hσ hlk hτ h₀ => exact .consVariants (hS _ hs) hσ hlk hτ h₀
  | variants hs hl hk hst h₀ => exact .variants (hS _ hs) hl hk hst h₀
  | mutLoan _ ih => exact .mutLoan (ih hS)
  | shrLoan _ ih => exact .shrLoan (ih hS)
  | ite0 hs h₀ => exact .ite0 (hS _ hs) h₀
  | ite1 hs h₀ => exact .ite1 (hS _ hs) h₀

theorem mutLoanT {σ τ : Ty} {α : Option LftVar} {P : PathElems} {c : Ty}
    (h : Ty.CoreAlong_m509B D σ τ P c) : Ty.CoreAlong_m509B D σ (.mutLoan α τ) P c :=
  h.transfer fun _ hs => .mutLoan hs

theorem shrLoanT {σ τ : Ty} {α : Option LftVar} {P : PathElems} {c : Ty}
    (h : Ty.CoreAlong_m509B D σ τ P c) : Ty.CoreAlong_m509B D σ (.shrLoan α τ) P c :=
  h.transfer fun _ hs => .shrLoan hs

theorem resLoanT {σ : Ty} {α β : Option LftVar} {τ_p τ_c τ_f : Ty} {P : PathElems} {c : Ty}
    (h : Ty.CoreAlong_m509B D σ (.mutLoan β τ_f) P c) :
    Ty.CoreAlong_m509B D σ (.resLoan α τ_p τ_c β τ_f) P c :=
  h.transfer fun _ hs => Ty.Strip_m509B.of_resLoanFut hs

theorem resBorrowT {σ : Ty} {α β : Option LftVar} {τ_p τ_f : Ty} {P : PathElems} {c : Ty}
    (h : Ty.CoreAlong_m509B D σ (.mutBorrow β τ_f τ_p) P c) :
    Ty.CoreAlong_m509B D σ (.resBorrow α τ_p β τ_f) P c :=
  h.transfer fun _ hs => Ty.Strip_m509B.of_resBorrowRev hs

/-- **The core of Subtype-Refl**: the target follows the source. -/
theorem refl {σ u : Ty} {P : PathElems} (h : Ty.LoanAtFP σ P u) {c : Ty}
    (hc : Ty.Strip_m509B u c) : Ty.CoreAlong_m509B D σ σ P c := by
  induction h with
  | nil => exact .nil hc
  | box _ ih => exact .box (.base trivial) (ih hc)
  | tuple hget _ ih => exact .tuple (.base trivial) hget hget (ih hc)
  | cons hget _ ih => exact .cons (.base trivial) hget hget (ih hc)
  | mutBorrow _ ih => exact .mutBorrow (.base trivial) (ih hc)
  | mutLoan _ ih => exact .mutLoan (ih hc).mutLoanT
  | shrLoan _ ih => exact .shrLoan (ih hc).shrLoanT
  | ite0 _ ih => exact .ite0 (.base trivial) (ih hc)
  | ite1 _ ih => exact .ite1 (.base trivial) (ih hc)
  | variants hl hk _ ih =>
      exact .variants (.base trivial) hl hk (.inl ⟨_, _, _, rfl, hl, hk⟩) (ih hc)

/-- **The core is determined by the source's heads along the path**: two sources that agree above
    the path (one is the other with its node at the path replaced) have the same core. -/
theorem det {σ τ : Ty} {P : PathElems} {c : Ty} (h : Ty.CoreAlong_m509B D σ τ P c) :
    ∀ {u w σ' c'}, Ty.LoanReplaceFP σ P u w σ' → Ty.CoreAlong_m509B D σ' τ P c' → c = c' := by
  induction h with
  | nil hs =>
      intro _ _ _ _ _ h'
      cases h' with
      | nil hs' => exact hs.det hs'
  | box hs _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | box hr =>
          cases h' with
          | box hs' h' =>
              cases hs.det hs'
              exact ih hr h'
  | mutBorrow hs _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | mutBorrow hr =>
          cases h' with
          | mutBorrow hs' h' =>
              cases hs.det hs'
              exact ih hr h'
  | tuple hs hσ hτ _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | tuple hg hr =>
          rw [hσ] at hg
          cases hg
          cases h' with
          | tuple hs' hσ' hτ' h' =>
              cases hs.det hs'
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hσ).1] at hσ'
              cases hσ'
              rw [hτ] at hτ'
              cases hτ'
              exact ih hr h'
  | cons hs hσ hτ _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | cons hg hr =>
          rw [hσ] at hg
          cases hg
          cases h' with
          | cons hs' hσ' hτ' h' =>
              cases hs.det hs'
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hσ).1] at hσ'
              cases hσ'
              rw [hτ] at hτ'
              cases hτ'
              exact ih hr h'
          | consAdt hs' => cases hs.det hs'
          | consVariants hs' => cases hs.det hs'
  | consAdt hs hT hσ hτ _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | cons hg hr =>
          rw [hσ] at hg
          cases hg
          cases h' with
          | cons hs' => cases hs.det hs'
          | consVariants hs' => cases hs.det hs'
          | consAdt hs' hT' hσ' hτ' h' =>
              have he := hs.det hs'
              simp only [Ty.adt.injEq, LftVar.map_ofOpt_inj] at he
              obtain ⟨-, rfl, rfl⟩ := he
              cases hT.unique hT'
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hσ).1] at hσ'
              cases hσ'
              rw [hτ] at hτ'
              cases hτ'
              exact ih hr h'
  | consVariants hs hσ hlk hτ _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | cons hg hr =>
          rw [hσ] at hg
          cases hg
          cases h' with
          | cons hs' => cases hs.det hs'
          | consAdt hs' => cases hs.det hs'
          | consVariants hs' hσ' hlk' hτ' h' =>
              have he := hs.det hs'
              simp only [Ty.variants.injEq] at he
              obtain ⟨-, -, rfl⟩ := he
              rw [hlk] at hlk'
              cases hlk'
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hσ).1] at hσ'
              cases hσ'
              rw [hτ] at hτ'
              cases hτ'
              exact ih hr h'
  | mutLoan _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | mutLoan hr =>
          cases h' with
          | mutLoan h' => exact ih hr h'
  | shrLoan _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | shrLoan hr =>
          cases h' with
          | shrLoan h' => exact ih hr h'
  | ite0 hs _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | ite0 hr =>
          cases h' with
          | ite0 hs' h' =>
              cases hs.det hs'
              exact ih hr h'
  | ite1 hs _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | ite1 hr =>
          cases h' with
          | ite1 hs' h' =>
              cases hs.det hs'
              exact ih hr h'
  | variants hs hl hk hst _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | variants hl₀ hk₀ hr =>
          rw [hl] at hl₀
          cases hl₀
          rw [hk] at hk₀
          cases hk₀
          cases h' with
          | variants hs' hl' hk' hst' h' =>
              cases hs.det hs'
              rw [Variants.lookup_set_self (Variants.lt_length_of_lookup hl)] at hl'
              cases hl'
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hk).1] at hk'
              cases hk'
              obtain rfl := Ty.VariantsFieldStep_m638.det hst hst'
              exact ih hr h'

end Ty.CoreAlong_m509B

/-- Proof-only (round m509B): a mutable or shared loan type (a source peel's head). -/
def Ty.LoanHead_m509B : Ty → Prop
  | .mutLoan .. | .shrLoan .. => True
  | _ => False

/-- Proof-only (round m509B): a mutable or shared borrow type (a Dead-Right target). -/
def Ty.BorrowTy_m509B : Ty → Prop
  | .mutBorrow .. | .shrBorrow .. => True
  | _ => False

/-- Proof-only (round m509B): the outcomes of `BC.SubtypeTF.coreDesc_m509B` — those of
    `BC.SubtypeTF.FieldDescRes_fwv`, each with the core `c` of its target node (`t` strips to `c`,
    the core along the path reached), and the judgement's prefix strict. Round m521B: each outcome
    also carries the congruent descent down to its node as a certificate (`BC.CDC_m521B`, m517I's
    `coreDescC`), read by the carry `BC.CDC_m521B.carry`. -/
def SubtypeTF.CoreDescRes_m509B (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (P : PathElems) (u : Ty) : Prop :=
  (∃ t Α' c, SubtypeTF D Δ Γ Α' u t ∧ Ty.Strip_m509B t c ∧ Ty.CoreAlong_m509B D σ τ P c ∧
    SubtypeTF.DescTgt_m186B D Δ τ t ∧ CDC_m521B D Δ Γ Α σ τ P u t Α' ∧
    ∀ w σ', Ty.LoanReplaceFP σ P u w σ' → SubtypeTF D Δ Γ Α' w t → SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ P₁ P₂ u₁ t Α' c, P = P₁ ++ P₂ ∧ P₂ ≠ [] ∧ Ty.LoanAtFP σ P₁ u₁ ∧
    SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧ ¬ (u₁.LoanHead_m509B ∧ t.BorrowTy_m509B) ∧
    Ty.Strip_m509B t c ∧ Ty.CoreAlong_m509B D σ τ P₁ c ∧
    SubtypeTF.DescTgt_m186B D Δ τ t ∧ CDC_m521B D Δ Γ Α σ τ P₁ u₁ t Α' ∧
    ∀ w σ', Ty.LoanReplaceFP σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t → SubtypeTF D Δ Γ Α σ' τ)

namespace SubtypeTF.CoreDescRes_m509B

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- A node judgement at the source's own node, the path continuing. -/
theorem here {Α : LftSet} {σ τ u : Ty} {e : PathElem} {P : PathElems}
    (hj : SubtypeTF.ArlPreJ D Δ Γ Α σ τ) (hnl : ¬ (σ.LoanHead_m509B ∧ τ.BorrowTy_m509B)) :
    SubtypeTF.CoreDescRes_m509B D Δ Γ Α σ τ (e :: P) u := by
  obtain ⟨c, hc⟩ := Ty.Strip_m509B.exists_ τ
  exact .inr ⟨[], e :: P, σ, τ, Α, c, rfl, List.cons_ne_nil _ _, .nil, hj, hnl, hc, .nil hc, .refl,
    .nil, fun w σ' hr hw => by
      cases hr
      exact hw⟩

/-- Through a target peel: the source unchanged, the rebuild composed, the core kept. -/
theorem peel {Α Α' : LftSet} {σ τ τ' u : Ty} {P : PathElems}
    (h : SubtypeTF.CoreDescRes_m509B D Δ Γ Α' σ τ' P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ')
    (hS : ∀ X, Ty.Strip_m509B τ' X → Ty.Strip_m509B τ X)
    (hreb : ∀ {s}, SubtypeTF D Δ Γ Α' s τ' → SubtypeTF D Δ Γ Α s τ)
    (hcd : ∀ {Q N t Β}, CDC_m521B D Δ Γ Α' σ τ' Q N t Β → CDC_m521B D Δ Γ Α σ τ Q N t Β) :
    SubtypeTF.CoreDescRes_m509B D Δ Γ Α σ τ P u := by
  rcases h with ⟨t, Β, c, hs, hst, hc, ht, hcd₀, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, c, hP, hP₂, hlt, hj, hnl, hst, hc, ht, hcd₀, hr⟩
  · exact .inl ⟨t, Β, c, hs, hst, hc.transfer hS, hτ.trans ht, hcd hcd₀,
      fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩
  · exact .inr ⟨P₁, P₂, u₁, t, Β, c, hP, hP₂, hlt, hj, hnl, hst, hc.transfer hS, hτ.trans ht,
      hcd hcd₀, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩

/-- Through a source step `e` into the child `σ₀` (a congruence or a source peel). -/
theorem down {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {e : PathElem} {P : PathElems}
    (h : SubtypeTF.CoreDescRes_m509B D Δ Γ Α₀ σ₀ τ₀ P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hcore : ∀ {Q c}, Ty.CoreAlong_m509B D σ₀ τ₀ Q c → Ty.CoreAlong_m509B D σ τ (e :: Q) c)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (e :: Q) x)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (e :: Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ))
    (hcd : ∀ {Q N t Β}, CDC_m521B D Δ Γ Α₀ σ₀ τ₀ Q N t Β → CDC_m521B D Δ Γ Α σ τ (e :: Q) N t Β) :
    SubtypeTF.CoreDescRes_m509B D Δ Γ Α σ τ (e :: P) u := by
  rcases h with ⟨t, Β, c, hs, hst, hc, ht, hcd₀, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, c, hP, hP₂, hlt, hj, hnl, hst, hc, ht, hcd₀, hr⟩
  · refine .inl ⟨t, Β, c, hs, hst, hcore hc, hτ.trans ht, hcd hcd₀, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨e :: P₁, P₂, u₁, t, Β, c, by rw [hP]; rfl, hP₂, hstep hlt, hj, hnl, hst, hcore hc,
      hτ.trans ht, hcd hcd₀, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

/-- Through a source step of several path elements (the variant and field of a set of
    variants, merge m638A). -/
theorem downs {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {E P : PathElems}
    (h : SubtypeTF.CoreDescRes_m509B D Δ Γ Α₀ σ₀ τ₀ P u) (hτ : SubtypeTF.DescTgt_m186B D Δ τ τ₀)
    (hcore : ∀ {Q c}, Ty.CoreAlong_m509B D σ₀ τ₀ Q c → Ty.CoreAlong_m509B D σ τ (E ++ Q) c)
    (hstep : ∀ {Q x}, Ty.LoanAtFP σ₀ Q x → Ty.LoanAtFP σ (E ++ Q) x)
    (hrep : ∀ {Q x w σ'}, Ty.LoanReplaceFP σ (E ++ Q) x w σ' →
      ∃ σ₀', Ty.LoanReplaceFP σ₀ Q x w σ₀' ∧
        (SubtypeTF D Δ Γ Α₀ σ₀' τ₀ → SubtypeTF D Δ Γ Α σ' τ))
    (hcd : ∀ {Q N t Β}, CDC_m521B D Δ Γ Α₀ σ₀ τ₀ Q N t Β → CDC_m521B D Δ Γ Α σ τ (E ++ Q) N t Β) :
    SubtypeTF.CoreDescRes_m509B D Δ Γ Α σ τ (E ++ P) u := by
  rcases h with ⟨t, Β, c, hs, hst, hc, ht, hcd₀, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, c, hP, hP₂, hlt, hj, hnl, hst, hc, ht, hcd₀, hr⟩
  · refine .inl ⟨t, Β, c, hs, hst, hcore hc, hτ.trans ht, hcd hcd₀, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)
  · refine .inr ⟨E ++ P₁, P₂, u₁, t, Β, c, by rw [hP, List.append_assoc], hP₂, hstep hlt, hj, hnl,
      hst, hcore hc, hτ.trans ht, hcd hcd₀, fun w σ' hrep' hw => ?_⟩
    obtain ⟨σ₀', hr₀, hb⟩ := hrep hrep'
    exact hb (hr w σ₀' hr₀ hw)

end SubtypeTF.CoreDescRes_m509B

/-- **The loan-aware field descent with its target core** (round m509B): `BC.SubtypeTF.fieldDesc_fwv`
    with the core of the target node recorded (`BC.Ty.CoreAlong_m509B`), so two descents of sources
    agreeing above the path reach target nodes with the same strip (`BC.Ty.CoreAlong_m509B.det`).
    Same proof, by induction on the source's size, then the target's. -/
theorem SubtypeTF.coreDesc_m509B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) :
    ∀ (n m : Nat) {Α : LftSet} {σ τ : Ty} {P : PathElems} {u : Ty},
      σ.size < n → τ.size < m → Ty.LoanAtFP σ P u → σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ τ → SubtypeTF.CoreDescRes_m509B D Δ Γ Α σ τ P u := by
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
  -- a source child: any target
  have child : ∀ {Α₀ : LftSet} {σ₀ τ₀ : Ty} {P₀ : PathElems}, σ₀.size < σ.size →
      Ty.LoanAtFP σ₀ P₀ u → σ₀.WellFormed D Δ → SubtypeTF D Δ Γ Α₀ σ₀ τ₀ →
      SubtypeTF.CoreDescRes_m509B D Δ Γ Α₀ σ₀ τ₀ P₀ u := fun {_ _ τ₀ _} hlt hσ₀ hw₀ h₀ =>
    ihn (τ₀.size + 1) (by omega) (Nat.lt_succ_self _) hσ₀ hw₀ h₀
  cases P with
  | nil =>
      cases hσ.nil_inv
      obtain ⟨c, hc⟩ := Ty.Strip_m509B.exists_ τ
      refine .inl ⟨τ, Α, c, h, hc, .nil hc, .refl, .nil, fun w σ' hr hw => ?_⟩
      cases hr
      exact hw
  | cons e P =>
  /- merge m638A: a set of variants of the source, entered at a field of a present variant -/
  have vcase : ∀ {T τs V}, σ = .variants T τs V →
      ((∃ T' τs' V', τ = .variants T' τs' V') ∨ (∃ T' αs' τs', τ = .adt T' αs' τs') ∨
        ∃ T' n' τs' υs', τ = .cons T' n' τs' υs') →
      SubtypeTF.CoreDescRes_m509B D Δ Γ Α σ τ (e :: P) u := by
    intro T τs V hσv hstr
    subst hσv
    cases hσ with
    | @variants _ _ _ nv υs k σ₀ _ P' hl hk hσ' =>
        obtain ⟨τ₀, hc, hτ, hstep, hreb⟩ := SubtypeTF.variants_fieldStep_m638 hD hwf h hstr hl hk
        obtain ⟨hkl, e₀⟩ := List.getElem?_eq_some_iff.mp hk
        have hlt : σ₀.size < (Ty.variants T τs V).size := by
          have h₁ := Tys.size_lt_of_mem (List.mem_of_getElem? hk)
          have h₂ := Variants.size_lt_of_mem (Variants.lookup_mem hl)
          simp only [Ty.size]
          omega
        have hw₀ : σ₀.WellFormed D Δ := by
          rw [← e₀]
          exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hkl
        have hnl : τ.NotLayer_m509B := by
          rcases hstr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
          · trivial
          · trivial
          · trivial
        exact (child hlt hσ' hw₀ hc).downs (E := [.field nv, .field k]) hτ
          (fun hc' => .variants (.base hnl) hl hk hstep hc') (fun h' => .variants hl hk h')
          (fun hr => by
            cases hr with
            | variants hl₀ hk₀ hr' =>
                rw [hl] at hl₀
                cases hl₀
                rw [hk] at hk₀
                cases hk₀
                exact ⟨_, hr', hreb _⟩)
          (fun hcd => .variants hwf h hl hk hstep hreb hcd)
  cases h with
  | variants h0 h1 => exact vcase h0 (.inl ⟨_, _, _, h1⟩)
  | variantsAdt h0 h1 => exact vcase h0 (.inr (.inl ⟨_, _, _, h1⟩))
  | variantsCons h0 h1 => exact vcase h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | variantsStruct h0 h1 => exact vcase h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | refl he =>
      subst he
      obtain ⟨Α', hcg⟩ := LoanCongrFP.refl_fwv hD (Γ := Γ) (Α := Α) hσ hwf
      obtain ⟨c, hc⟩ := Ty.Strip_m509B.exists_ u
      exact .inl ⟨u, Α', c, hcg.leaf, hc, Ty.CoreAlong_m509B.refl hσ hc,
        ⟨fun _ hw' => hσ.wellFormed hw', fun _ hv => hσ.allValid hv⟩, CDC_m521B.ofLoanCongr hcg,
        fun w σ' hr hw => hcg.replace hr hw⟩
  | ifThenElse h0 h1 hc₀ hc₁ =>
      subst h0 h1
      have hw := Ty.WellFormed.ifThenElse_iff.mp hwf
      cases hσ with
      | ite0 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.1 hc₀).down .ite0 (fun hc => .ite0 (.base trivial) hc) .ite0
            (fun hr => ?_) (fun hcd => .ite0 hc₁ hcd)
          cases hr with
          | ite0 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc hc₁⟩
      | ite1 hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ' hw.2.2 hc₁).down .ite1 (fun hc => .ite1 (.base trivial) hc) .ite1
            (fun hr => ?_) (fun hcd => .ite1 hc₀ hcd)
          cases hr with
          | ite1 hr' => exact ⟨_, hr', fun hc => .ifThenElse rfl rfl hc₀ hc⟩
  | mutBorrow h0 h1 hge hp hc hwfp =>
      subst h0 h1
      cases hσ with
      | mutBorrow hσ' =>
          have hwc := (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutBorrow (fun hc => .mutBorrow (.base trivial) hc) .mutBorrow
            (fun hr => ?_) (fun hcd => .mutBorrow hge hp hwfp hcd)
          cases hr with
          | mutBorrow hr' => exact ⟨_, hr', fun hc' => .mutBorrow rfl rfl hge hp hc' hwfp⟩
  | mutLoan h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .mutLoan (fun hc => .mutLoan hc.mutLoanT) .mutLoan
            (fun hr => ?_) (fun hcd => .mutLoan hle hcd)
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoan rfl rfl hle hc'⟩
  | shrLoan h0 h1 hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .shrLoan (fun hc => .shrLoan hc.shrLoanT) .shrLoan
            (fun hr => ?_) (fun hcd => .shrLoan hle hcd)
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoan rfl rfl hle hc'⟩
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      simp only [LftVar.monadLift_eq_ofOpt] at hsub hm
      have hlt : Ty.size (.mutLoan (LftVar.ofOpt β) τ_f) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      have hτ : SubtypeTF.DescTgt_m186B D Δ
          (.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c
            (β >>= fun a => pure (LftVar.free a)) τ_f) (.mutLoan (LftVar.ofOpt β) τ_f) := by
        rw [LftVar.monadLift_eq_ofOpt, LftVar.monadLift_eq_ofOpt]
        exact .resLoan
      exact (ihm hn hlt hσ hwf hsub).peel hτ (by
          simp only [LftVar.monadLift_eq_ofOpt]
          exact fun _ hs => Ty.Strip_m509B.of_resLoanFut hs) (fun h' => .resLoanRight (α := α) (β := β)
        (by simp only [LftVar.monadLift_eq_ofOpt]) hd hc₁ hc₂
        (by simpa only [LftVar.monadLift_eq_ofOpt] using h') hw₁ hw₂) fun hcd => by
          have h2 := CDC_m521B.resLoanR (α := α) (β := β) hd hc₁ hc₂ hw₁ hw₂
            (by simpa only [LftVar.monadLift_eq_ofOpt] using hcd)
          simpa only [LftVar.monadLift_eq_ofOpt] using h2
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      have hlt : Ty.size (.mutBorrow β τ_f τ_p) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .resBorrow (fun _ hs => Ty.Strip_m509B.of_resBorrowRev hs)
        (fun h' => .resBorrowRight rfl h' hwτ) fun hcd => .resBorrowR hcd hwτ
  | shrLoanSubsumed h0 h1 hβ hle hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl (fun hc => .shrLoan hc) .shrLoan
            (fun hr => ?_) (fun hcd => .subsumed hβ hle hcd)
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanSubsumed rfl rfl hβ hle hc'⟩
  | box h0 h1 hc =>
      subst h0 h1
      cases hσ with
      | box hσ' =>
          refine (child (by simp only [Ty.size]; omega) hσ'
            (Ty.WellFormed.box_iff.mp hwf) hc).down .box (fun hc => .box (.base trivial) hc) .box
            (fun hr => ?_) (fun hcd => .box hcd)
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
            hc).down (.tuple (List.getElem_mem _))
            (fun hc => .tuple (.base trivial) hget (List.getElem?_eq_getElem _) hc) (fun h => .tuple hget h)
            (fun hr => ?_) (fun hcd => .tuple hget (List.getElem?_eq_getElem _) hlen hall hcd)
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
      exact .here (.inl ⟨A, rfl, .bot rfl rfl hf hc hwA⟩) fun h => h.2
  | mutLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl (fun hc => .mutLoan hc) .mutLoan
            (fun hr => ?_) (fun hcd => .mutDeadLeft hd hcd)
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoanDeadLeft rfl rfl hd hc'⟩
  | shrLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          refine (child (by simp only [Ty.size]; omega) hσ' hwc hc).down .refl (fun hc => .shrLoan hc) .shrLoan
            (fun hr => ?_) (fun hcd => .shrDeadLeft hd hcd)
          cases hr with
          | shrLoan hr' => exact ⟨_, hr', fun hc' => .shrLoanDeadLeft rfl rfl hd hc'⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : LftDead Γ ρ
      · rw [LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [Ty.size] at hm
          omega
        exact (ihm hn hlt hσ hwf hsub).peel .mutLoan (fun _ hs => .mutLoan hs) (.mutLoanRight rfl rfl)
          fun hcd => .mlr hcd
      · obtain ⟨c, hc⟩ := Ty.Strip_m509B.exists_ τ'
        exact .inr ⟨[], e :: P, σ, _, Α, c, rfl, List.cons_ne_nil _ _, .nil,
          .inr (.inl ⟨ρ, τ', rfl, hρ, hsub, hf⟩), fun h => h.2, .mutLoan hc, .nil (.mutLoan hc),
          by simpa only [LftVar.monadLift_eq_ofOpt] using SubtypeTF.DescTgt_m186B.refl,
          by simpa only [LftVar.monadLift_eq_ofOpt] using CDC_m521B.nil,
          fun w σ' hr hw => by
            cases hr
            simpa only [LftVar.monadLift_eq_ofOpt] using hw⟩
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .mutLoan (fun _ hs => .mutLoan hs) (.mutLoanRight rfl rfl)
          fun hcd => .mlr hcd
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      exact (ihm hn hlt hσ hwf hsub).peel .shrLoan (fun _ hs => .shrLoan hs) (.shrLoanRight rfl rfl)
        fun hcd => .slr hcd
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
            (fun hc => .cons (.base trivial) hget (List.getElem?_eq_getElem _) hc) (fun h => .cons hget h)
            (fun hr => ?_) (fun hcd => .cons hget (List.getElem?_eq_getElem _) hlenτ hcomp hlenυ hall hwf' hcd)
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
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down (by subst hf; exact .consAdt hd hlenTV _)
            (fun hc => .consAdt (.base trivial) hd hget (by subst hf; exact List.getElem?_eq_getElem _) hc)
            (fun h => .cons hget h)
            (fun hr => ?_) (fun hcd => .consAdt hlenTV hd hl hlenτ hc hw hnc hex hf hlenυ hall hget
              (List.getElem?_eq_getElem _) hcd)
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
  | mutBorrowDeadRight h1 hd hf hpc hc =>
      /- a Dead-Right judgement at a source loan is pushed below it: the loan is forgettable
         outside an indirection only when dead (or, shared, subsumed), i.e. it peels -/
      cases hσ with
      | mutLoan hσ' =>
          obtain ⟨hwc, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hwf
          obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
          have hfh := hf.forgetHead hD hwf
          simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hfh
          obtain ⟨hda, hf₀, -⟩ := hfh
          have h₀ : SubtypeTF D Δ Γ Α _ τ := .mutBorrowDeadRight h1 hd hf₀ hpc
            (Compat.trans (Compat.symm (Compat.mutLoan (α := a) rfl Compat.refl)) hc)
          refine (child (by simp only [Ty.size]; omega) hσ' hwc h₀).down .refl
            (fun hc => .mutLoan hc) .mutLoan (fun hr => ?_) (fun hcd => .mutDeadLeft hda hcd)
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoanDeadLeft rfl rfl hda hc'⟩
      | shrLoan hσ' =>
          obtain ⟨hwc, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hwf
          obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
          have hfh := hf.forgetHead hD hwf
          simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hfh
          obtain ⟨hside, hf₀, -⟩ := hfh
          have h₀ : SubtypeTF D Δ Γ Α _ τ := .mutBorrowDeadRight h1 hd
            (hf₀.change_alpha (AlphaRetarget.same.insert_head hside)) hpc
            (Compat.trans (Compat.symm (Compat.shrLoan (α := a) rfl Compat.refl)) hc)
          refine (child (by simp only [Ty.size]; omega) hσ' hwc h₀).down .refl
            (fun hc => .shrLoan hc) .shrLoan (fun hr => ?_)
            (fun hcd => hside.elim (fun hda => .shrDeadLeft hda hcd)
              fun ⟨_, hγ, hle⟩ => .subsumed hγ hle hcd)
          cases hr with
          | shrLoan hr' =>
              refine ⟨_, hr', fun hc' => ?_⟩
              rcases hside with hda | ⟨γ, hγ, hle⟩
              · exact .shrLoanDeadLeft rfl rfl hda hc'
              · exact .shrLoanSubsumed rfl rfl hγ hle hc'
      | box | tuple | cons | mutBorrow | ite0 | ite1 | variants =>
          exact .here (.inr (.inr ⟨.inl ⟨_, _, _, h1, hd⟩, hf, h1 ▸ hc⟩)) fun h => h.1
  | shrBorrowDeadRight h1 hd hf hc =>
      cases hσ with
      | mutLoan hσ' =>
          obtain ⟨hwc, hcl⟩ := Ty.WellFormed.mutLoan_iff.mp hwf
          obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
          have hfh := hf.forgetHead hD hwf
          simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hfh
          obtain ⟨hda, hf₀, -⟩ := hfh
          have h₀ : SubtypeTF D Δ Γ Α _ τ := .shrBorrowDeadRight h1 hd hf₀
            (Compat.trans (Compat.symm (Compat.mutLoan (α := a) rfl Compat.refl)) hc)
          refine (child (by simp only [Ty.size]; omega) hσ' hwc h₀).down .refl
            (fun hc => .mutLoan hc) .mutLoan (fun hr => ?_) (fun hcd => .mutDeadLeft hda hcd)
          cases hr with
          | mutLoan hr' => exact ⟨_, hr', fun hc' => .mutLoanDeadLeft rfl rfl hda hc'⟩
      | shrLoan hσ' =>
          obtain ⟨hwc, hcl⟩ := Ty.WellFormed.shrLoan_iff.mp hwf
          obtain ⟨a, rfl⟩ := LftVar.closed_lift_fwv hcl
          have hfh := hf.forgetHead hD hwf
          simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hfh
          obtain ⟨hside, hf₀, -⟩ := hfh
          have h₀ : SubtypeTF D Δ Γ Α _ τ := .shrBorrowDeadRight h1 hd
            (hf₀.change_alpha (AlphaRetarget.same.insert_head hside))
            (Compat.trans (Compat.symm (Compat.shrLoan (α := a) rfl Compat.refl)) hc)
          refine (child (by simp only [Ty.size]; omega) hσ' hwc h₀).down .refl
            (fun hc => .shrLoan hc) .shrLoan (fun hr => ?_)
            (fun hcd => hside.elim (fun hda => .shrDeadLeft hda hcd)
              fun ⟨_, hγ, hle⟩ => .subsumed hγ hle hcd)
          cases hr with
          | shrLoan hr' =>
              refine ⟨_, hr', fun hc' => ?_⟩
              rcases hside with hda | ⟨γ, hγ, hle⟩
              · exact .shrLoanDeadLeft rfl rfl hda hc'
              · exact .shrLoanSubsumed rfl rfl hγ hle hc'
      | box | tuple | cons | mutBorrow | ite0 | ite1 | variants =>
          exact .here (.inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩)) fun h => h.1
  | @consVariants _ _ _ _ T n' τs τs' υs υs' V' h0 h1 hcore hlk hlenυ hall =>
      /- a constructor below a set of variants (Subtype-Cons-Variants): the target node is the
         field of the constructor's variant (round m638B) -/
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
          obtain ⟨hwv, hlenτ, hcomp⟩ := Subtype.cons_variants_shape_m638B hD hcore hwf
          refine (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hck).down hτ
            (fun hc => .consVariants (.base trivial) hget hlk (List.getElem?_eq_getElem _) hc)
            (fun h => .cons hget h) (fun hr => ?_)
            (fun hcd => .consVariants hwv hlenτ hcomp hlk hlenυ hall hget
              (List.getElem?_eq_getElem _) hcd)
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
  | _ =>
      subst_vars
      cases hσ

namespace Ty.Strip_m509B

theorem mutLoan_inv {α : Option LftVar} {τ X : Ty} (h : Ty.Strip_m509B (.mutLoan α τ) X) :
    Ty.Strip_m509B τ X := by
  cases h with
  | mutLoan h => exact h
  | base hn => exact hn.elim

theorem shrLoan_inv {α : Option LftVar} {τ X : Ty} (h : Ty.Strip_m509B (.shrLoan α τ) X) :
    Ty.Strip_m509B τ X := by
  cases h with
  | shrLoan h => exact h
  | base hn => exact hn.elim

/-- A loan path from a type stripping to `⊥` ends at `⊥` (or at a loan layer). -/
theorem loanAt_bot {y x A : Ty} {P : PathElems} (hP : Ty.LoanAtFP y P x) (hx : x.NotLayer_m509B)
    (h : Ty.Strip_m509B y (.bot A)) : x = .bot A := by
  induction hP with
  | nil => exact (h.det (.base hx)).symm
  | box => cases h.det (.base trivial)
  | tuple => cases h.det (.base trivial)
  | cons => cases h.det (.base trivial)
  | mutBorrow => cases h.det (.base trivial)
  | ite0 => cases h.det (.base trivial)
  | ite1 => cases h.det (.base trivial)
  | variants => cases h.det (.base trivial)
  | mutLoan _ ih => exact ih hx h.mutLoan_inv
  | shrLoan _ ih => exact ih hx h.shrLoan_inv

end Ty.Strip_m509B

/-- A path through loans extends by a path read from its node. -/
theorem Ty.LoanAtFP.append_m639 {σ u m : Ty} {P R : PathElems} (h₁ : Ty.LoanAtFP σ P u)
    (h₂ : Ty.LoanAtFP u R m) : Ty.LoanAtFP σ (P ++ R) m := by
  induction h₁ with
  | nil => exact h₂
  | box _ ih => exact .box (ih h₂)
  | tuple hg _ ih => exact .tuple hg (ih h₂)
  | cons hg _ ih => exact .cons hg (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)
  | mutLoan _ ih => exact .mutLoan (ih h₂)
  | shrLoan _ ih => exact .shrLoan (ih h₂)
  | ite0 _ ih => exact .ite0 (ih h₂)
  | ite1 _ ih => exact .ite1 (ih h₂)
  | variants hl hk _ ih => exact .variants hl hk (ih h₂)

/-- **A loan path splits at a prefix it reads** (merge m638, round m639A: the prefix is given by a
    read `h₁`, since with `Ty.LoanAtFP.variants` a prefix ending between the variant and the field
    of a set of variants reads nothing). -/
theorem Ty.LoanAtFP.split_m509B {τ : Ty} {P₁ : PathElems} {y : Ty} (h₁ : Ty.LoanAtFP τ P₁ y) :
    ∀ {P₂ : PathElems} {x : Ty}, Ty.LoanAtFP τ (P₁ ++ P₂) x → Ty.LoanAtFP y P₂ x := by
  induction h₁ with
  | nil => exact fun h => h
  | box _ ih =>
      intro P₂ x h
      simp only [List.cons_append] at h
      cases h with
      | box h => exact ih h
  | tuple hg _ ih =>
      intro P₂ x h
      simp only [List.cons_append] at h
      cases h with
      | tuple hg' h =>
          rw [hg] at hg'
          cases hg'
          exact ih h
  | cons hg _ ih =>
      intro P₂ x h
      simp only [List.cons_append] at h
      cases h with
      | cons hg' h =>
          rw [hg] at hg'
          cases hg'
          exact ih h
  | mutBorrow _ ih =>
      intro P₂ x h
      simp only [List.cons_append] at h
      cases h with
      | mutBorrow h => exact ih h
  | mutLoan _ ih =>
      intro P₂ x h
      simp only [List.cons_append] at h
      cases h with
      | mutLoan h => exact ih h
  | shrLoan _ ih =>
      intro P₂ x h
      simp only [List.cons_append] at h
      cases h with
      | shrLoan h => exact ih h
  | ite0 _ ih =>
      intro P₂ x h
      simp only [List.cons_append] at h
      cases h with
      | ite0 h => exact ih h
  | ite1 _ ih =>
      intro P₂ x h
      simp only [List.cons_append] at h
      cases h with
      | ite1 h => exact ih h
  | variants hl hk _ ih =>
      intro P₂ x h
      simp only [List.cons_append] at h
      cases h with
      | variants hl' hk' h =>
          rw [hl] at hl'
          cases hl'
          rw [hk] at hk'
          cases hk'
          exact ih h

/-- Proof-only (round m639A): **the source `σ` and the target `τ` are aligned along `P`** — at
    every strict prefix of `P` that both read (`Ty.LoanAtFP`), the source node is a set of
    variants iff the target node is. With `Ty.LoanAtFP.variants` a set of variants is read with
    two path elements (the variant, then the field) and a tuple, a constructor or an if-then-else
    with one, so a target may read the source's path with another grouping (at a
    Subtype-Cons-Variants / -Variants-Cons / -Variants-Struct boundary); a congruent
    decomposition (`BC.LoanCongrFP`) is aligned (`BC.LoanCongrFP.aligned_m639`). -/
def Ty.AlignedFP_m639 (σ τ : Ty) (P : PathElems) : Prop :=
  ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (σ₁ τ₁ : Ty), P = P₁ ++ e :: P₂ →
    Ty.LoanAtFP σ P₁ σ₁ → Ty.LoanAtFP τ P₁ τ₁ →
    ((∃ T τs V, σ₁ = .variants T τs V) ↔ (∃ T τs V, τ₁ = .variants T τs V))

namespace Ty.AlignedFP_m639

/-- At the head of a non-empty path. -/
theorem head {σ τ : Ty} {e : PathElem} {P : PathElems} (h : Ty.AlignedFP_m639 σ τ (e :: P)) :
    (∃ T τs V, σ = .variants T τs V) ↔ (∃ T τs V, τ = .variants T τs V) :=
  h [] e P σ τ rfl .nil .nil

/-- Alignment along a path gives alignment along its prefixes. -/
theorem prefix_ {σ τ : Ty} {P₁ P₂ : PathElems} (h : Ty.AlignedFP_m639 σ τ (P₁ ++ P₂)) :
    Ty.AlignedFP_m639 σ τ P₁ := fun A e B σ₁ τ₁ hP h₁ h₂ =>
  h A e (B ++ P₂) σ₁ τ₁ (by rw [hP]; simp) h₁ h₂

/-- Alignment passes to the two nodes read at a common prefix. -/
theorem tail {σ τ σ' τ' : Ty} {P₀ P : PathElems} (h : Ty.AlignedFP_m639 σ τ (P₀ ++ P))
    (h₁ : Ty.LoanAtFP σ P₀ σ') (h₂ : Ty.LoanAtFP τ P₀ τ') : Ty.AlignedFP_m639 σ' τ' P :=
  fun A e B σ₁ τ₁ hP k₁ k₂ =>
    h (P₀ ++ A) e B σ₁ τ₁ (by rw [hP]; simp) (h₁.append_m639 k₁) (h₂.append_m639 k₂)

end Ty.AlignedFP_m639

/-- **A congruent decomposition is aligned**: at every node strictly above the leaf the two sides
    have the same head. -/
theorem LoanCongrFP.aligned_m639 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {σ τ u t : Ty} {P : PathElems} (h : LoanCongrFP D Δ Γ Α σ τ P u t Α') :
    Ty.AlignedFP_m639 σ τ P := by
  induction h with
  | nil _ =>
      intro P₁ e P₂ σ₁ τ₁ hP
      simp at hP
  | box _ ih =>
      intro P₁ e P₂ σ₁ τ₁ hP h₁ h₂
      cases P₁ with
      | nil =>
          cases h₁
          cases h₂
          refine ⟨fun ⟨_, _, _, he⟩ => ?_, fun ⟨_, _, _, he⟩ => ?_⟩
          · cases he
          · cases he
      | cons e' P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases h₁ with
          | box h₁ =>
              cases h₂ with
              | box h₂ => exact ih P₁ e P₂ σ₁ τ₁ hP h₁ h₂
  | mutBorrow _ _ _ _ ih =>
      intro P₁ e P₂ σ₁ τ₁ hP h₁ h₂
      cases P₁ with
      | nil =>
          cases h₁
          cases h₂
          refine ⟨fun ⟨_, _, _, he⟩ => ?_, fun ⟨_, _, _, he⟩ => ?_⟩
          · cases he
          · cases he
      | cons e' P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases h₁ with
          | mutBorrow h₁ =>
              cases h₂ with
              | mutBorrow h₂ => exact ih P₁ e P₂ σ₁ τ₁ hP h₁ h₂
  | tuple hσ hτ _ _ _ ih =>
      intro P₁ e P₂ σ₁ τ₁ hP h₁ h₂
      cases P₁ with
      | nil =>
          cases h₁
          cases h₂
          refine ⟨fun ⟨_, _, _, he⟩ => ?_, fun ⟨_, _, _, he⟩ => ?_⟩
          · cases he
          · cases he
      | cons e' P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases h₁ with
          | tuple hg₁ h₁ =>
              cases h₂ with
              | tuple hg₂ h₂ =>
                  rw [hσ] at hg₁
                  cases hg₁
                  rw [hτ] at hg₂
                  cases hg₂
                  exact ih P₁ e P₂ σ₁ τ₁ hP h₁ h₂
  | cons hσ hτ _ _ _ _ _ _ ih =>
      intro P₁ e P₂ σ₁ τ₁ hP h₁ h₂
      cases P₁ with
      | nil =>
          cases h₁
          cases h₂
          refine ⟨fun ⟨_, _, _, he⟩ => ?_, fun ⟨_, _, _, he⟩ => ?_⟩
          · cases he
          · cases he
      | cons e' P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases h₁ with
          | cons hg₁ h₁ =>
              cases h₂ with
              | cons hg₂ h₂ =>
                  rw [hσ] at hg₁
                  cases hg₁
                  rw [hτ] at hg₂
                  cases hg₂
                  exact ih P₁ e P₂ σ₁ τ₁ hP h₁ h₂
  | mutLoan _ _ ih =>
      intro P₁ e P₂ σ₁ τ₁ hP h₁ h₂
      cases P₁ with
      | nil =>
          cases h₁
          cases h₂
          refine ⟨fun ⟨_, _, _, he⟩ => ?_, fun ⟨_, _, _, he⟩ => ?_⟩
          · cases he
          · cases he
      | cons e' P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases h₁ with
          | mutLoan h₁ =>
              cases h₂ with
              | mutLoan h₂ => exact ih P₁ e P₂ σ₁ τ₁ hP h₁ h₂
  | shrLoan _ _ ih =>
      intro P₁ e P₂ σ₁ τ₁ hP h₁ h₂
      cases P₁ with
      | nil =>
          cases h₁
          cases h₂
          refine ⟨fun ⟨_, _, _, he⟩ => ?_, fun ⟨_, _, _, he⟩ => ?_⟩
          · cases he
          · cases he
      | cons e' P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases h₁ with
          | shrLoan h₁ =>
              cases h₂ with
              | shrLoan h₂ => exact ih P₁ e P₂ σ₁ τ₁ hP h₁ h₂
  | ite0 _ _ ih =>
      intro P₁ e P₂ σ₁ τ₁ hP h₁ h₂
      cases P₁ with
      | nil =>
          cases h₁
          cases h₂
          refine ⟨fun ⟨_, _, _, he⟩ => ?_, fun ⟨_, _, _, he⟩ => ?_⟩
          · cases he
          · cases he
      | cons e' P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases h₁ with
          | ite0 h₁ =>
              cases h₂ with
              | ite0 h₂ => exact ih P₁ e P₂ σ₁ τ₁ hP h₁ h₂
  | ite1 _ _ ih =>
      intro P₁ e P₂ σ₁ τ₁ hP h₁ h₂
      cases P₁ with
      | nil =>
          cases h₁
          cases h₂
          refine ⟨fun ⟨_, _, _, he⟩ => ?_, fun ⟨_, _, _, he⟩ => ?_⟩
          · cases he
          · cases he
      | cons e' P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases h₁ with
          | ite1 h₁ =>
              cases h₂ with
              | ite1 h₂ => exact ih P₁ e P₂ σ₁ τ₁ hP h₁ h₂
  | variants _ _ hl hl' hσ hτ _ _ ih =>
      intro P₁ e P₂ σ₁ τ₁ hP h₁ h₂
      cases P₁ with
      | nil =>
          cases h₁
          cases h₂
          exact ⟨fun _ => ⟨_, _, _, rfl⟩, fun _ => ⟨_, _, _, rfl⟩⟩
      | cons e' P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases h₁ with
          | variants hl₁ hk₁ h₁ =>
              cases h₂ with
              | variants hl₂ hk₂ h₂ =>
                  simp only [List.cons_append, List.cons.injEq, PathElem.field.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  rw [hl] at hl₁
                  cases hl₁
                  rw [hσ] at hk₁
                  cases hk₁
                  rw [hl'] at hl₂
                  cases hl₂
                  rw [hτ] at hk₂
                  cases hk₂
                  exact ih _ e P₂ σ₁ τ₁ hP h₁ h₂

/-- **A trans-free subtyping with no one-sided residue along a path both sides read is aligned
    there** (`BC.SubtypeTF.loanPath_inv_FP`: the congruent outcome is aligned,
    `BC.LoanCongrFP.aligned_m639`). -/
theorem SubtypeTF.aligned_m639 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {Α : LftSet} {σ τ u t : Ty} {P : PathElems} (hσ : Ty.LoanAtFP σ P u)
    (hwf : σ.WellFormed D Δ) (h : SubtypeTF D Δ Γ Α σ τ) (hτ : Ty.LoanAtFP τ P t)
    (hn : ¬ LoanOneSidedFP D Δ Γ Α σ τ P) : Ty.AlignedFP_m639 σ τ P := by
  rcases SubtypeTF.loanPath_inv_FP hD hσ hwf h hτ with ⟨Α', hc⟩ | h1
  · exact hc.aligned_m639
  · exact absurd h1 hn

/-- **An aligned target reads the prefixes the source reads** (round m639A). -/
theorem Ty.LoanAtFP.alignedPrefix_m639 {σ : Ty} {P₁ : PathElems} {u : Ty}
    (hσ : Ty.LoanAtFP σ P₁ u) :
    ∀ {τ : Ty} {P₂ : PathElems} {t : Ty}, Ty.AlignedFP_m639 σ τ (P₁ ++ P₂) →
      Ty.LoanAtFP τ (P₁ ++ P₂) t → ∃ t₁, Ty.LoanAtFP τ P₁ t₁ := by
  induction hσ with
  | nil => exact fun _ _ => ⟨_, .nil⟩
  | box _ ih =>
      intro τ P₂ t hal ht
      simp only [List.cons_append] at hal ht
      cases ht with
      | box ht =>
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.deref]) (.box .nil) (.box .nil)) ht
          exact ⟨t₁, .box h⟩
      | mutBorrow ht =>
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.deref]) (.box .nil) (.mutBorrow .nil)) ht
          exact ⟨t₁, .mutBorrow h⟩
  | mutBorrow _ ih =>
      intro τ P₂ t hal ht
      simp only [List.cons_append] at hal ht
      cases ht with
      | box ht =>
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.deref]) (.mutBorrow .nil) (.box .nil)) ht
          exact ⟨t₁, .box h⟩
      | mutBorrow ht =>
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.deref]) (.mutBorrow .nil) (.mutBorrow .nil)) ht
          exact ⟨t₁, .mutBorrow h⟩
  | mutLoan _ ih =>
      intro τ P₂ t hal ht
      simp only [List.cons_append] at hal ht
      cases ht with
      | mutLoan ht =>
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.loan]) (.mutLoan .nil) (.mutLoan .nil)) ht
          exact ⟨t₁, .mutLoan h⟩
      | shrLoan ht =>
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.loan]) (.mutLoan .nil) (.shrLoan .nil)) ht
          exact ⟨t₁, .shrLoan h⟩
  | shrLoan _ ih =>
      intro τ P₂ t hal ht
      simp only [List.cons_append] at hal ht
      cases ht with
      | mutLoan ht =>
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.loan]) (.shrLoan .nil) (.mutLoan .nil)) ht
          exact ⟨t₁, .mutLoan h⟩
      | shrLoan ht =>
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.loan]) (.shrLoan .nil) (.shrLoan .nil)) ht
          exact ⟨t₁, .shrLoan h⟩
  | @tuple _ _ _ _ P hg _ ih =>
      intro τ P₂ t hal ht
      simp only [List.cons_append] at hal ht
      generalize hR : P ++ P₂ = R at ht
      cases ht with
      | tuple hg' ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.tuple hg .nil) (.tuple hg' .nil)) ht
          exact ⟨t₁, .tuple hg' h⟩
      | cons hg' ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.tuple hg .nil) (.cons hg' .nil)) ht
          exact ⟨t₁, .cons hg' h⟩
      | ite0 ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.tuple hg .nil) (.ite0 .nil)) ht
          exact ⟨t₁, .ite0 h⟩
      | ite1 ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.tuple hg .nil) (.ite1 .nil)) ht
          exact ⟨t₁, .ite1 h⟩
      | variants =>
          obtain ⟨_, _, _, he⟩ := hal.head.mpr ⟨_, _, _, rfl⟩
          cases he
  | @cons _ _ _ _ _ _ _ P hg _ ih =>
      intro τ P₂ t hal ht
      simp only [List.cons_append] at hal ht
      generalize hR : P ++ P₂ = R at ht
      cases ht with
      | tuple hg' ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.cons hg .nil) (.tuple hg' .nil)) ht
          exact ⟨t₁, .tuple hg' h⟩
      | cons hg' ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.cons hg .nil) (.cons hg' .nil)) ht
          exact ⟨t₁, .cons hg' h⟩
      | ite0 ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.cons hg .nil) (.ite0 .nil)) ht
          exact ⟨t₁, .ite0 h⟩
      | ite1 ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.cons hg .nil) (.ite1 .nil)) ht
          exact ⟨t₁, .ite1 h⟩
      | variants =>
          obtain ⟨_, _, _, he⟩ := hal.head.mpr ⟨_, _, _, rfl⟩
          cases he
  | @ite0 _ _ _ _ P _ ih =>
      intro τ P₂ t hal ht
      simp only [List.cons_append] at hal ht
      generalize hR : P ++ P₂ = R at ht
      cases ht with
      | tuple hg' ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.ite0 .nil) (.tuple hg' .nil)) ht
          exact ⟨t₁, .tuple hg' h⟩
      | cons hg' ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.ite0 .nil) (.cons hg' .nil)) ht
          exact ⟨t₁, .cons hg' h⟩
      | ite0 ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.ite0 .nil) (.ite0 .nil)) ht
          exact ⟨t₁, .ite0 h⟩
      | variants =>
          obtain ⟨_, _, _, he⟩ := hal.head.mpr ⟨_, _, _, rfl⟩
          cases he
  | @ite1 _ _ _ _ P _ ih =>
      intro τ P₂ t hal ht
      simp only [List.cons_append] at hal ht
      generalize hR : P ++ P₂ = R at ht
      cases ht with
      | tuple hg' ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.ite1 .nil) (.tuple hg' .nil)) ht
          exact ⟨t₁, .tuple hg' h⟩
      | cons hg' ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.ite1 .nil) (.cons hg' .nil)) ht
          exact ⟨t₁, .cons hg' h⟩
      | ite1 ht =>
          subst hR
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _]) (.ite1 .nil) (.ite1 .nil)) ht
          exact ⟨t₁, .ite1 h⟩
      | variants =>
          obtain ⟨_, _, _, he⟩ := hal.head.mpr ⟨_, _, _, rfl⟩
          cases he
  | variants hl hk _ ih =>
      intro τ P₂ t hal ht
      simp only [List.cons_append] at hal ht
      cases ht with
      | variants hl' hk' ht =>
          obtain ⟨t₁, h⟩ := ih (hal.tail (P₀ := [.field _, .field _]) (.variants hl hk .nil)
            (.variants hl' hk' .nil)) ht
          exact ⟨t₁, .variants hl' hk' h⟩
      | tuple =>
          obtain ⟨_, _, _, he⟩ := hal.head.mp ⟨_, _, _, rfl⟩
          cases he
      | cons =>
          obtain ⟨_, _, _, he⟩ := hal.head.mp ⟨_, _, _, rfl⟩
          cases he
      | ite0 =>
          obtain ⟨_, _, _, he⟩ := hal.head.mp ⟨_, _, _, rfl⟩
          cases he
      | ite1 =>
          obtain ⟨_, _, _, he⟩ := hal.head.mp ⟨_, _, _, rfl⟩
          cases he

/-- **The core of a target that follows the source's loan path** (both `Ty.LoanAtFP` along `P`,
    aligned: merge m638, round m639A) is the strip of the target's node. -/
theorem Ty.CoreAlong_m509B.loanAt {D : DeclCtx} {σ τ : Ty} {P : PathElems} {c : Ty}
    (h : Ty.CoreAlong_m509B D σ τ P c) :
    ∀ {τ' y : Ty}, (∀ X, Ty.Strip_m509B τ X → Ty.Strip_m509B τ' X) → Ty.AlignedFP_m639 σ τ' P →
      Ty.LoanAtFP τ' P y → Ty.Strip_m509B y c := by
  induction h with
  | nil hs =>
      intro τ' y hS _ hy
      cases hy.nil_inv
      exact hS _ hs
  | box hs _ ih =>
      intro τ' y hS hal hy
      cases hy with
      | box hy =>
          have hal' := hal.tail (P₀ := [.deref]) (.box .nil) (.box .nil)
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.box.injEq] at he
          subst he
          exact ih (fun _ h => h) hal' hy
      | mutBorrow => cases (hS _ hs).det (.base trivial)
  | mutBorrow hs _ ih =>
      intro τ' y hS hal hy
      cases hy with
      | box => cases (hS _ hs).det (.base trivial)
      | mutBorrow hy =>
          have hal' := hal.tail (P₀ := [.deref]) (.mutBorrow .nil) (.mutBorrow .nil)
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.mutBorrow.injEq] at he
          obtain ⟨-, -, rfl⟩ := he
          exact ih (fun _ h => h) hal' hy
  | tuple hs hσ hτ _ ih =>
      intro τ' y hS hal hy
      cases hy with
      | tuple hg hy =>
          have hal' := hal.tail (P₀ := [.field _]) (.tuple hσ .nil) (.tuple hg .nil)
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.tuple.injEq] at he
          subst he
          rw [hτ] at hg
          cases hg
          exact ih (fun _ h => h) hal' hy
      | cons => cases (hS _ hs).det (.base trivial)
      | ite0 => cases (hS _ hs).det (.base trivial)
      | ite1 => cases (hS _ hs).det (.base trivial)
      | variants => cases (hS _ hs).det (.base trivial)
  | cons hs hσ hτ _ ih =>
      intro τ' y hS hal hy
      cases hy with
      | cons hg hy =>
          have hal' := hal.tail (P₀ := [.field _]) (.cons hσ .nil) (.cons hg .nil)
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.cons.injEq] at he
          obtain ⟨-, -, -, rfl⟩ := he
          rw [hτ] at hg
          cases hg
          exact ih (fun _ h => h) hal' hy
      | tuple => cases (hS _ hs).det (.base trivial)
      | ite0 => cases (hS _ hs).det (.base trivial)
      | ite1 => cases (hS _ hs).det (.base trivial)
      | variants => cases (hS _ hs).det (.base trivial)
  | consAdt hs =>
      intro τ' y hS _ hy
      cases hy with
      | tuple => cases (hS _ hs).det (.base trivial)
      | cons => cases (hS _ hs).det (.base trivial)
      | ite0 => cases (hS _ hs).det (.base trivial)
      | ite1 => cases (hS _ hs).det (.base trivial)
      | variants => cases (hS _ hs).det (.base trivial)
  | consVariants hs =>
      intro τ' y hS hal hy
      cases hy with
      | tuple => cases (hS _ hs).det (.base trivial)
      | cons => cases (hS _ hs).det (.base trivial)
      | ite0 => cases (hS _ hs).det (.base trivial)
      | ite1 => cases (hS _ hs).det (.base trivial)
      | variants =>
          /- a constructor against a set of variants is not aligned -/
          obtain ⟨_, _, _, he⟩ := hal.head.mpr ⟨_, _, _, rfl⟩
          cases he
  | variants hs hl hk hst _ ih =>
      intro τ' y hS hal hy
      cases hy with
      | variants hl' hk' hy =>
          have hal' := hal.tail (P₀ := [.field _, .field _]) (.variants hl hk .nil)
            (.variants hl' hk' .nil)
          have he := (hS _ hs).det (.base trivial)
          subst he
          rcases hst with ⟨τs', V', υs', he, hl₀, hk₀⟩ | ⟨_, _, _, he, -⟩ | ⟨_, _, he, -⟩
          · simp only [Ty.variants.injEq] at he
            obtain ⟨rfl, rfl, rfl⟩ := he
            rw [hl₀] at hl'
            cases hl'
            rw [hk₀] at hk'
            cases hk'
            exact ih (fun _ h => h) hal' hy
          · cases he
          · cases he
      | tuple =>
          /- a set of variants against a tuple, a constructor or an if-then-else is not aligned -/
          obtain ⟨_, _, _, he⟩ := hal.head.mp ⟨_, _, _, rfl⟩
          cases he
      | cons =>
          obtain ⟨_, _, _, he⟩ := hal.head.mp ⟨_, _, _, rfl⟩
          cases he
      | ite0 =>
          obtain ⟨_, _, _, he⟩ := hal.head.mp ⟨_, _, _, rfl⟩
          cases he
      | ite1 =>
          obtain ⟨_, _, _, he⟩ := hal.head.mp ⟨_, _, _, rfl⟩
          cases he
  | mutLoan _ ih =>
      intro τ' y hS hal hy
      cases hy with
      | mutLoan hy =>
          exact ih (fun X h => (hS X h).mutLoan_inv)
            (hal.tail (P₀ := [.loan]) (.mutLoan .nil) (.mutLoan .nil)) hy
      | shrLoan hy =>
          exact ih (fun X h => (hS X h).shrLoan_inv)
            (hal.tail (P₀ := [.loan]) (.mutLoan .nil) (.shrLoan .nil)) hy
  | shrLoan _ ih =>
      intro τ' y hS hal hy
      cases hy with
      | mutLoan hy =>
          exact ih (fun X h => (hS X h).mutLoan_inv)
            (hal.tail (P₀ := [.loan]) (.shrLoan .nil) (.mutLoan .nil)) hy
      | shrLoan hy =>
          exact ih (fun X h => (hS X h).shrLoan_inv)
            (hal.tail (P₀ := [.loan]) (.shrLoan .nil) (.shrLoan .nil)) hy
  | ite0 hs _ ih =>
      intro τ' y hS hal hy
      cases hy with
      | ite0 hy =>
          have hal' := hal.tail (P₀ := [.field 0]) (.ite0 .nil) (.ite0 .nil)
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.ifThenElse.injEq] at he
          obtain ⟨-, rfl, -⟩ := he
          exact ih (fun _ h => h) hal' hy
      | tuple => cases (hS _ hs).det (.base trivial)
      | cons => cases (hS _ hs).det (.base trivial)
      | variants => cases (hS _ hs).det (.base trivial)
  | ite1 hs _ ih =>
      intro τ' y hS hal hy
      cases hy with
      | ite1 hy =>
          have hal' := hal.tail (P₀ := [.field 1]) (.ite1 .nil) (.ite1 .nil)
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.ifThenElse.injEq] at he
          obtain ⟨-, -, rfl⟩ := he
          exact ih (fun _ h => h) hal' hy
      | tuple => cases (hS _ hs).det (.base trivial)
      | cons => cases (hS _ hs).det (.base trivial)
      | variants => cases (hS _ hs).det (.base trivial)

/-- Proof-only (round m639A): the declaration facts of a well-formed set of variants (a copy of
    `BC.Ty.WellFormed.variants_decl_m638`, ResLeaf458, for the modules below it). -/
theorem Ty.WellFormed.variantsDecl_m639 {D : DeclCtx} {Δ : TyVarCtx} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} (h : (Ty.variants T τs V).WellFormed D Δ) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.typeVars.length = τs.length ∧
      T_d.constructors.length = V.length ∧
      ∀ n υs, Variants.lookup V n = some υs → (T_d.ctor n).fields.length = υs.length := by
  cases h with
  | variants hv _ hT hlenτ hlenV _ hlenυ _ _ =>
      injection hv with hT' hτ' hV'
      subst hT' hτ' hV'
      exact ⟨_, hT, hlenτ, hlenV, hlenυ⟩
  | lit hv => cases hv
  | var hv => cases hv
  | tuple hv => cases hv
  | adt hv => cases hv
  | cons hv => cases hv
  | box hv => cases hv
  | mutBorrow hv => cases hv
  | shrBorrow hv => cases hv
  | resBorrow hv => cases hv
  | mutLoan hv => cases hv
  | shrLoan hv => cases hv
  | resLoan hv => cases hv
  | bot hv => cases hv
  | symbolic hv => cases hv
  | ifThenElse hv => cases hv
  | fnPtr hv => cases hv

/-- Proof-only (round m639A): **a forgettable set of variants stays forgettable when a field of a
    present variant is replaced by a forgettable type** (Forgettable-Variants). -/
theorem Forgettable.variants_setField_m639 {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {Α : LftSet} {b : Bool} {T : String} {τs : List Ty}
    {V : List (Option (List Ty))} {n k : Nat} {υs : List Ty} {υ' : Ty}
    (hw : (Ty.variants T τs V).WellFormed D Δ) (hl : Variants.lookup V n = some υs)
    (hF : Forgettable D Δ Γ Α b (.variants T τs V)) (hυ : Forgettable D Δ Γ Α b υ') :
    Forgettable D Δ Γ Α b (.variants T τs (V.set n (some (υs.set k υ')))) := by
  have hh := hF.forgetHead hD hw
  simp only [ForgetHead] at hh
  have hnV : n < V.length := Variants.lt_length_of_lookup hl
  obtain ⟨T_d, hT, hlenτ, hlenV, hlenυ⟩ := Ty.WellFormed.variantsDecl_m639 hw
  refine .variants rfl hT hlenτ (by rw [List.length_set]; exact hlenV.symm)
    (fun m ws hm => ?_) (fun m ws hm j hj => ?_)
  · by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV, Option.some.injEq] at hm
      subst hm
      rw [List.length_set]
      exact (hlenυ m υs hl).symm
    · rw [Variants.lookup_set_ne hmn] at hm
      exact (hlenυ m ws hm).symm
  · by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV, Option.some.injEq] at hm
      subst hm
      have hj' : j < υs.length := by simpa using hj
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        exact hυ
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hh υs (Variants.lookup_mem hl) _ (List.getElem_mem hj')
    · rw [Variants.lookup_set_ne hmn] at hm
      exact hh ws (Variants.lookup_mem hm) _ (List.getElem_mem hj)

/-- **The transparent path (`BC.Ty.ArlPathAt` with no element consumed) strips**: a target peeled
    by `BC.SubtypeTF.arlPeel` to a node that is not a layer is the target's strip. -/
theorem Ty.ArlPathAt.strip_m509B {D : DeclCtx} {τ τ₀ : Ty} {P : PathElems}
    (h : Ty.ArlPathAt D τ P τ₀) (hP : P = []) (hn : τ₀.NotLayer_m509B) : Ty.Strip_m509B τ τ₀ := by
  induction h with
  | nil => exact .base hn
  | box => cases hP
  | tuple => cases hP
  | cons => cases hP
  | mutBorrow => cases hP
  | consAdt => cases hP
  | variants => cases hP
  | mutLoan _ ih => exact .mutLoan (ih hP hn)
  | shrLoan _ ih => exact .shrLoan (ih hP hn)
  | resLoan _ ih => exact Ty.Strip_m509B.of_resLoanFut (ih hP hn)
  | resBorrow _ ih => exact Ty.Strip_m509B.of_resBorrowRev (ih hP hn)

end BorrowCheck.BC

end
