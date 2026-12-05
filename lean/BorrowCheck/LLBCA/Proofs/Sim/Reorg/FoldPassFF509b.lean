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
  | .shrBorrow .. | .bot .. | .ifThenElse .. | .fnPtr .. => ⟨_, .base trivial⟩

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
  | consAdt hs hT hσ hτ _ ih =>
      intro _ _ _ _ hr h'
      cases hr with
      | cons hg hr =>
          rw [hσ] at hg
          cases hg
          cases h' with
          | cons hs' => cases hs.det hs'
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
  cases h with
  | refl he =>
      subst he
      obtain ⟨Α', hcg⟩ := LoanCongrFP.refl_fwv (Γ := Γ) (Α := Α) hσ hwf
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
      | box | tuple | cons | mutBorrow | ite0 | ite1 =>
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
      | box | tuple | cons | mutBorrow | ite0 | ite1 =>
          exact .here (.inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩)) fun h => h.1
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
  | mutLoan _ ih => exact ih hx h.mutLoan_inv
  | shrLoan _ ih => exact ih hx h.shrLoan_inv

end Ty.Strip_m509B

/-- A loan path splits at a prefix. -/
theorem Ty.LoanAtFP.split_m509B : ∀ {τ : Ty} {P₁ P₂ : PathElems} {x : Ty},
    Ty.LoanAtFP τ (P₁ ++ P₂) x → ∃ y, Ty.LoanAtFP τ P₁ y ∧ Ty.LoanAtFP y P₂ x := by
  intro τ P₁
  induction P₁ generalizing τ with
  | nil => exact fun h => ⟨τ, .nil, h⟩
  | cons e P₁ ih =>
      intro P₂ x h
      cases h with
      | box h => obtain ⟨y, h₁, h₂⟩ := ih h; exact ⟨y, .box h₁, h₂⟩
      | tuple hg h => obtain ⟨y, h₁, h₂⟩ := ih h; exact ⟨y, .tuple hg h₁, h₂⟩
      | cons hg h => obtain ⟨y, h₁, h₂⟩ := ih h; exact ⟨y, .cons hg h₁, h₂⟩
      | mutBorrow h => obtain ⟨y, h₁, h₂⟩ := ih h; exact ⟨y, .mutBorrow h₁, h₂⟩
      | mutLoan h => obtain ⟨y, h₁, h₂⟩ := ih h; exact ⟨y, .mutLoan h₁, h₂⟩
      | shrLoan h => obtain ⟨y, h₁, h₂⟩ := ih h; exact ⟨y, .shrLoan h₁, h₂⟩
      | ite0 h => obtain ⟨y, h₁, h₂⟩ := ih h; exact ⟨y, .ite0 h₁, h₂⟩
      | ite1 h => obtain ⟨y, h₁, h₂⟩ := ih h; exact ⟨y, .ite1 h₁, h₂⟩

/-- **The core of a target that follows the source's loan path** (both `Ty.LoanAtFP` along `P`)
    is the strip of the target's node. -/
theorem Ty.CoreAlong_m509B.loanAt {D : DeclCtx} {σ τ : Ty} {P : PathElems} {c : Ty}
    (h : Ty.CoreAlong_m509B D σ τ P c) :
    ∀ {τ' y : Ty}, (∀ X, Ty.Strip_m509B τ X → Ty.Strip_m509B τ' X) → Ty.LoanAtFP τ' P y →
      Ty.Strip_m509B y c := by
  induction h with
  | nil hs =>
      intro τ' y hS hy
      cases hy.nil_inv
      exact hS _ hs
  | box hs _ ih =>
      intro τ' y hS hy
      cases hy with
      | box hy =>
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.box.injEq] at he
          subst he
          exact ih (fun _ h => h) hy
      | mutBorrow => cases (hS _ hs).det (.base trivial)
  | mutBorrow hs _ ih =>
      intro τ' y hS hy
      cases hy with
      | box => cases (hS _ hs).det (.base trivial)
      | mutBorrow hy =>
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.mutBorrow.injEq] at he
          obtain ⟨-, -, rfl⟩ := he
          exact ih (fun _ h => h) hy
  | tuple hs hσ hτ _ ih =>
      intro τ' y hS hy
      cases hy with
      | tuple hg hy =>
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.tuple.injEq] at he
          subst he
          rw [hτ] at hg
          cases hg
          exact ih (fun _ h => h) hy
      | cons => cases (hS _ hs).det (.base trivial)
      | ite0 => cases (hS _ hs).det (.base trivial)
      | ite1 => cases (hS _ hs).det (.base trivial)
  | cons hs hσ hτ _ ih =>
      intro τ' y hS hy
      cases hy with
      | cons hg hy =>
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.cons.injEq] at he
          obtain ⟨-, -, -, rfl⟩ := he
          rw [hτ] at hg
          cases hg
          exact ih (fun _ h => h) hy
      | tuple => cases (hS _ hs).det (.base trivial)
      | ite0 => cases (hS _ hs).det (.base trivial)
      | ite1 => cases (hS _ hs).det (.base trivial)
  | consAdt hs =>
      intro τ' y hS hy
      cases hy with
      | tuple => cases (hS _ hs).det (.base trivial)
      | cons => cases (hS _ hs).det (.base trivial)
      | ite0 => cases (hS _ hs).det (.base trivial)
      | ite1 => cases (hS _ hs).det (.base trivial)
  | mutLoan _ ih =>
      intro τ' y hS hy
      cases hy with
      | mutLoan hy => exact ih (fun X h => (hS X h).mutLoan_inv) hy
      | shrLoan hy => exact ih (fun X h => (hS X h).shrLoan_inv) hy
  | shrLoan _ ih =>
      intro τ' y hS hy
      cases hy with
      | mutLoan hy => exact ih (fun X h => (hS X h).mutLoan_inv) hy
      | shrLoan hy => exact ih (fun X h => (hS X h).shrLoan_inv) hy
  | ite0 hs _ ih =>
      intro τ' y hS hy
      cases hy with
      | ite0 hy =>
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.ifThenElse.injEq] at he
          obtain ⟨-, rfl, -⟩ := he
          exact ih (fun _ h => h) hy
      | tuple => cases (hS _ hs).det (.base trivial)
      | cons => cases (hS _ hs).det (.base trivial)
  | ite1 hs _ ih =>
      intro τ' y hS hy
      cases hy with
      | ite1 hy =>
          have he := (hS _ hs).det (.base trivial)
          simp only [Ty.ifThenElse.injEq] at he
          obtain ⟨-, -, rfl⟩ := he
          exact ih (fun _ h => h) hy
      | tuple => cases (hS _ hs).det (.base trivial)
      | cons => cases (hS _ hs).det (.base trivial)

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
  | mutLoan _ ih => exact .mutLoan (ih hP hn)
  | shrLoan _ ih => exact .shrLoan (ih hP hn)
  | resLoan _ ih => exact Ty.Strip_m509B.of_resLoanFut (ih hP hn)
  | resBorrow _ ih => exact Ty.Strip_m509B.of_resBorrowRev (ih hP hn)

end BorrowCheck.BC

end
