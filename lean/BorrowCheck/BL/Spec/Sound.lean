module

public import BorrowCheck.BL.Spec.FromBCV
public import BorrowCheck.BL.Spec.FromBCShared
public import BorrowCheck.BC.Proofs.Tactics.Lemmas
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.HR.CallPtrInst
public import BorrowCheck.BC.Proofs.FnPtrInst
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BL.Spec.DuesLe
public import BorrowCheck.BL.Spec.Formed
public import BorrowCheck.BL.Spec.FnCodesOk

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

/-! One meaning per BC judgement over the total translation `shareIn ι`, one record of obligations per judgement
    (a field per rule of BC's inductive, the judgements read by their meanings), and one theorem per judgement
    by induction on BC's own derivations. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC
open Worlds (dead)

variable [Adts]

section Meanings

variable (W A : Type) [Worlds W A]

/-- The order of `SubtypeM` at mode `m` under the enclosing target-side shared loans `Α`: the reader's order
    now; outside mode `shared`, the dues chained now (the owner's order under a lender that never ends) and the
    owner's order at every later world where the loans of `Α` are dead. -/
def SubOrd (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), Forgets Δ ι.args w → CodesOk ι w → Models ι.lft Γ w →
    w ⊩ shareIn ι τ ≤ʳ shareIn ι τ' ∧
      (m ≠ .shared → DuesLe w (shareIn ι τ) (shareIn ι τ') ∧
        ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) → v ⊩ shareIn ι τ ≤ shareIn ι τ')

/-- The meaning of `SubtypeM`: the order. Pointer types are leaves; what a call through a pointer needs is
    stated at the level of statements. -/
def SubSem (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode) (τ τ' : Ty) : Prop :=
  SubOrd W A Δ Γ Α m τ τ'

/-- The meaning of `SubtypeMV`. -/
def SubVSem (Δ : TyVarCtx) (Γ : LftCtx) (m : SubtypeMode) : Variance → Ty → Ty → Prop
  | .covariant, τ, τ' => SubSem W A Δ Γ ∅ m τ τ'
  | .contravariant, τ, τ' => SubSem W A Δ Γ ∅ m τ' τ
  | .invariant, τ, τ' => SubSem W A Δ Γ ∅ m τ τ' ∧ SubSem W A Δ Γ ∅ m τ' τ

/-- The meaning of `Forgettable`: funded, and outside an indirection droppable once the enclosing shared loans
    `Α` are dead (an alive lender is never droppable). -/
def ForgSem (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), Forgets Δ ι.args w → CodesOk ι w → Models ι.lft Γ w →
    (shareIn ι τ).Funded w ∧
      (inside = false → ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) → (shareIn ι τ).Droppable v)

/-- The meaning of `Ty.Endable`: the share settles on live existentials at the worlds that model `Γ` exactly. -/
def EndableSem (Δ : TyVarCtx) (Γ : LftCtx) (τ : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), Forgets Δ ι.args w → CodesOk ι w → ArgsAlive ι.args w → Models ι.lft Γ w →
    (∀ α, dead w (ι.lft α) → LftDead Γ α) → (shareIn ι τ).SettlesLive w

/-- The meaning of `Ty.EndLifetimes` at the context after the death: the two shares are equivalent. -/
def EndLftSem (Γ : LftCtx) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ReadsOn ι.args → CodesOk ι w → Models ι.lft Γ w →
    w ⊩ shareIn ι τ ≤ shareIn ι τ' ∧ w ⊩ shareIn ι τ' ≤ shareIn ι τ

end Meanings

section Laws

variable (W A : Type) [Worlds W A] (D : DeclCtx) (Δ : TyVarCtx)

/-- One field per rule of `SubtypeM` and of `SubtypeMV`: the rule with the judgements read by their meanings. -/
structure SubtypeLaws : Prop where
  refl : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ : Ty}, SubSem W A Δ Γ Α m τ τ
  trans : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ₀ τ₁ τ₂ : Ty}, SubSem W A Δ Γ Α m τ₀ τ₁ → SubSem W A Δ Γ Α m τ₁ τ₂ → SubSem W A Δ Γ Α m τ₀ τ₂
  literalValue : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {lit : Literal.Val}, v₀ = .lit (.val lit) → v₁ = lit.toType → SubSem W A Δ Γ Α m v₀ v₁
  mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Ty}, v₀ = .mutBorrow α τ_p τ_c → v₁ = .mutBorrow β τ'_p τ'_c → LftGe Γ α β → SubSem W A Δ Γ ∅ m τ'_p τ_p → SubSem W A Δ Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c → SubSem W A Δ Γ Α m v₀ v₁
  shrBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty}, v₀ = .shrBorrow α τ → v₁ = .shrBorrow β τ' → LftGe Γ α β → SubSem W A Δ Γ ∅ m.share τ τ' → SubSem W A Δ Γ Α m v₀ v₁
  resBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Ty}, v₀ = .resBorrow α τ_p β τ_f → v₁ = .resBorrow α' τ'_p β' τ'_f → LftLe Γ α α' → LftGe Γ β β' → SubSem W A Δ Γ (LftSet.filterLe Γ β Α) m τ_p τ'_p → SubSem W A Δ Γ ∅ m τ'_f τ_f → SubSem W A Δ Γ Α m v₀ v₁
  resBorrowActivate : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}, v₀ = .resBorrow α τ_p β τ_f → v₁ = .mutBorrow β τ_f τ_p → m ≠ .fnptr → LftDead Γ α → SubSem W A Δ Γ Α m v₀ v₁
  resBorrowRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}, v₀ = .mutBorrow β τ_f τ_p → v₁ = .resBorrow α τ_p β τ_f → SubSem W A Δ Γ Α m v₀ v₁
  mutLoan : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty}, v₀ = .mutLoan α τ → v₁ = .mutLoan β τ' → LftLe Γ α β → SubSem W A Δ Γ Α m τ τ' → SubSem W A Δ Γ Α m v₀ v₁
  shrLoan : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty}, v₀ = .shrLoan α τ → v₁ = .shrLoan β τ' → LftLe Γ α β → SubSem W A Δ Γ (Α ∪ {β}) m τ τ' → SubSem W A Δ Γ Α m v₀ v₁
  shrLoanSubsumed : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ : Ty} {α β : Option Lifetime} {τ τ' : Ty}, v₀ = .shrLoan α τ → m ≠ .fnptr → β ∈ Α → LftLe Γ α β → SubSem W A Δ Γ Α m τ τ' → SubSem W A Δ Γ Α m v₀ τ'
  resLoan : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}, v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .resLoan α' τ'_p τ'_c β' τ'_f → LftGe Γ α α' → LftLe Γ β β' → SubSem W A Δ Γ ∅ m τ'_p τ_p → SubSem W A Δ Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c → SubSem W A Δ Γ Α m τ_f τ'_f → SubSem W A Δ Γ Α m v₀ v₁
  resLoanActivate : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}, v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .mutLoan β τ_f → m ≠ .fnptr → LftDead Γ α → Compat D τ_c τ_f → ForgSem W A Δ Γ ∅ false (.mutBorrow α τ_p τ_c) → SubSem W A Δ Γ Α m v₀ v₁
  resLoanDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}, v₀ = .mutLoan β τ_f → v₁ = .resLoan α τ_p τ_c β τ_f → m ≠ .fnptr → LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f → SubSem W A Δ Γ Α m v₀ v₁
  box : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ τ' : Ty}, v₀ = .box τ → v₁ = .box τ' → SubSem W A Δ Γ Α m τ τ' → SubSem W A Δ Γ Α m v₀ v₁
  bot : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₁ τ τ_b : Ty}, v₁ = .bot τ_b → ForgSem W A Δ Γ Α false τ → Compat D τ_b τ → (m = .fnptr → ∃ τ'', τ = .bot τ'') → SubSem W A Δ Γ Α m τ v₁
  mutBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ_p τ_c : Ty}, v₁ = .mutBorrow α τ_p τ_c → m ≠ .fnptr → LftDead Γ α → ForgSem W A Δ Γ Α false τ₀ → Compat D τ_p τ_c → Compat D τ₀ (.mutBorrow α τ_p τ_c) → SubSem W A Δ Γ Α m τ₀ v₁
  shrBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ : Ty}, v₁ = .shrBorrow α τ → m ≠ .fnptr → LftDead Γ α → ForgSem W A Δ Γ Α false τ₀ → Compat D τ₀ (.shrBorrow α τ) → SubSem W A Δ Γ Α m τ₀ v₁
  mutLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ : Ty} {α : Option Lifetime} {τ τ' : Ty}, v₀ = .mutLoan α τ → m ≠ .fnptr → LftDead Γ α → SubSem W A Δ Γ Α m τ τ' → SubSem W A Δ Γ Α m v₀ τ'
  mutLoanRightForget : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty}, v₁ = .mutLoan α τ' → m ≠ .fnptr → SubSem W A Δ (Γ.killOpt α) Α m τ τ' → ForgSem W A Δ Γ Α true τ → SubSem W A Δ Γ Α m τ v₁
  mutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty}, v₁ = .mutLoan α τ' → SubSem W A Δ Γ Α m τ τ' → SubSem W A Δ Γ Α m τ v₁
  shrLoanDeadLeft : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ : Ty} {α : Option Lifetime} {τ τ' : Ty}, v₀ = .shrLoan α τ → m ≠ .fnptr → LftDead Γ α → SubSem W A Δ Γ Α m τ τ' → SubSem W A Δ Γ Α m v₀ τ'
  shrLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty}, v₁ = .shrLoan α τ' → SubSem W A Δ Γ (Α ∪ {α}) m τ τ' → SubSem W A Δ Γ Α m τ v₁
  tuple : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {τs τs' : List Ty}, v₀ = .tuple τs → v₁ = .tuple τs' → (hlen : τs.length = τs'.length) → (∀ i (hi : i < τs.length), SubSem W A Δ Γ Α m τs[i] τs'[i]) → SubSem W A Δ Γ Α m v₀ v₁
  adt : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}, v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d → (hlenα : αs.length = αs'.length) → (hlenτ : τs.length = τs'.length) → (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) → (∀ j (hj : j < τs.length), SubVSem W A Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] τs'[j]) → (∀ j (hj : j < τs.length), SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] τs'[j]) → v₀.WellFormed D Δ → v₁.WellFormed D Δ → SubSem W A Δ Γ Α m v₀ v₁
  cons : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {n : Nat} {τs τs' υs υs' : List Ty}, v₀ = .cons T n τs υs → v₁ = .cons T n τs' υs' → (hlenτ : τs.length = τs'.length) → (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) → (hlenυ : υs.length = υs'.length) → (∀ k (hk : k < υs.length), SubSem W A Δ Γ Α m υs[k] υs'[k]) → SubSem W A Δ Γ Α m v₀ v₁
  consAdt : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : Nat} {αs' : List (Option Lifetime)} {τs τs' υs : List Ty} {σ : Subst}, v₀ = .cons T n τs υs → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d → αs'.length = T_d.lifetimes.length → (hlenτ : τs.length = τs'.length) → τs'.length = T_d.typeVars.length → (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) → n < T_d.constructors.length → T_d.ctorExists n = [] → σ = T_d.substParams αs' τs' → (hlenυ : υs.length = (T_d.ctor n).fields.length) → (∀ k (hk : k < υs.length), SubSem W A Δ Γ Α m υs[k] (Ty.subst σ (T_d.ctor n).fields[k])) → SubSem W A Δ Γ Α m v₀ v₁
  adtStruct : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs τs' υs : List Ty} {σ : Subst}, v₀ = .adt T (αs.map LftVar.ofOpt) τs → v₁ = .cons T 0 τs' υs → D.HasTypeDecl T T_d → αs.length = T_d.lifetimes.length → T_d.constructors.length = 1 → T_d.ctorExists 0 = [] → (hlenτ : τs.length = τs'.length) → τs'.length = T_d.typeVars.length → (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) → σ = T_d.substParams αs τs → (hlenυ : υs.length = (T_d.ctor 0).fields.length) → (∀ k (hk : k < υs.length), SubSem W A Δ Γ Α m (Ty.subst σ (T_d.ctor 0).fields[k]) υs[k]) → SubSem W A Δ Γ Α m v₀ v₁
  fnPtr : ∀ {Γ Γ' Γ'' Γ''' : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ_fn τ'_fn : Ty} {γ δ : Lifetime} {n n' : Nat} {C C' : List LftVarConstraint} {C_o C'_o : List LftOptConstraint} {τs τs' : List Ty} {τ τ' : Ty} {βs ιs : List Lifetime}, γ ∉ Γ.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes → Γ' = Γ.freshBelow γ → Ty.replaceDead Γ γ τ_fn = .fnPtr n C τs τ → Ty.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ' → (hlen : τs.length = τs'.length) → Fresh n' βs (Γ'.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes) → LftVarConstraint.open (βs.map some) 0 C' = C'_o.map LftOptConstraint.toVar → Γ'' = Γ'.extend βs C'_o → δ ∉ Γ''.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes → Γ''' = Γ''.freshBelow δ → ιs.length = n → (∀ i (hi : i < ιs.length), LftLive Γ''' ιs[i]) → LftVarConstraint.open (ιs.map some) 0 C = C_o.map LftOptConstraint.toVar → Γ'''.SatisfiesList C_o → (∀ k (hk : k < τs.length), SubSem W A Δ Γ''' ∅ .fnptr (τs'[k].open (βs.map some)) (τs[k].open (ιs.map some))) → SubSem W A Δ Γ''' ∅ .fnptr (τ.open (ιs.map some)) (τ'.open (βs.map some)) → SubtypeM D Δ Γ ∅ .fnptr τ_fn τ'_fn → τ_fn.WellFormed D Δ → SubSem W A Δ Γ Α m τ_fn τ'_fn
  symbolicElim : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {s : SymbolicId} {τ_lit : Literal.Ty}, v₀ = .symbolic s τ_lit → v₁ = .lit τ_lit → m ≠ .fnptr → SubSem W A Δ Γ Α m v₀ v₁
  symbolicSubtype : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {s : SymbolicId} {τ_lit τ'_lit : Literal.Ty}, v₀ = .symbolic s τ_lit → v₁ = .symbolic s τ'_lit → m ≠ .fnptr → SubSem W A Δ Γ Α m (.lit τ_lit) (.lit τ'_lit) → SubSem W A Δ Γ Α m v₀ v₁
  ifThenElse : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId}, v₀ = .ifThenElse s τ₀ τ₁ → v₁ = .ifThenElse s τ'₀ τ'₁ → SubSem W A Δ Γ Α m τ₀ τ'₀ → SubSem W A Δ Γ Α m τ₁ τ'₁ → SubSem W A Δ Γ Α m v₀ v₁
  variants : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {τs τs' : List Ty} {V V' : List (Option (List Ty))} {σ : Subst}, v₀ = .variants T τs V → v₁ = .variants T τs' V' → D.HasTypeDecl T T_d → (hlenτ : τs.length = τs'.length) → τs'.length = T_d.typeVars.length → (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) → V.length = V'.length → V'.length = T_d.constructors.length → (∀ n, Variants.lookup V n ≠ none → Variants.lookup V' n ≠ none) → (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' → υs.length = υs'.length) → (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' → ∀ k (hk : k < υs.length) (hk' : k < υs'.length), SubSem W A Δ Γ Α m υs[k] υs'[k]) → σ = T_d.substParams T_d.emptyLftArgs τs' → (∀ n υs', Variants.lookup V n = none ∧ Variants.lookup V' n = some υs' → υs'.length = (T_d.ctor n).fields.length) → (∀ n υs', Variants.lookup V n = none ∧ Variants.lookup V' n = some υs' → ∀ k (hk : k < υs'.length) (hk' : k < (T_d.ctor n).fields.length), Compat D (Ty.subst σ (T_d.ctor n).fields[k]) υs'[k]) → SubSem W A Δ Γ Α m v₀ v₁
  consVariants : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : Nat} {τs υs : List Ty} {V : List (Option (List Ty))}, v₀ = .cons T n τs υs → v₁ = .variants T τs V → D.HasTypeDecl T T_d → V.length = T_d.constructors.length → Variants.lookup V n = some υs → (∀ n', n' ≠ n → Variants.lookup V n' = none) → SubSem W A Δ Γ Α m v₀ v₁
  variantsCons : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : Nat} {τs τs' υs υs' : List Ty} {V : List (Option (List Ty))}, v₀ = .variants T τs V → v₁ = .cons T n τs' υs' → D.HasTypeDecl T T_d → V.length = T_d.constructors.length → (hlenτ : τs.length = τs'.length) → (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) → Variants.lookup V n = some υs → (∀ n', n' ≠ n → Variants.lookup V n' = none) → (hlenυ : υs.length = υs'.length) → (∀ k (hk : k < υs.length), SubSem W A Δ Γ Α m υs[k] υs'[k]) → SubSem W A Δ Γ Α m v₀ v₁
  variantsAdt : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs' : List (Option Lifetime)} {τs τs' : List Ty} {V : List (Option (List Ty))} {σ : Subst}, v₀ = .variants T τs V → v₁ = .adt T (αs'.map LftVar.ofOpt) τs' → D.HasTypeDecl T T_d → αs'.length = T_d.lifetimes.length → (hlenτ : τs.length = τs'.length) → τs'.length = T_d.typeVars.length → (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) → V.length = T_d.constructors.length → (∀ n υs, Variants.lookup V n = some υs → T_d.ctorExists n = []) → σ = T_d.substParams αs' τs' → (∀ n υs, Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length) → (∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length), SubSem W A Δ Γ Α m υs[k] (Ty.subst σ (T_d.ctor n).fields[k])) → SubSem W A Δ Γ Α m v₀ v₁
  sharedBot : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₁ τ τ_p : Ty}, m = .shared → v₁ = .bot τ_p → Compat D τ τ_p → SubSem W A Δ Γ Α m τ v₁
  sharedMutBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ_p τ_c : Ty}, m = .shared → v₁ = .mutBorrow α τ_p τ_c → LftDead Γ α → Compat D τ₀ (.mutBorrow α τ_p τ_c) → SubSem W A Δ Γ Α m τ₀ v₁
  sharedShrBorrowDeadRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ₀ τ : Ty}, m = .shared → v₁ = .shrBorrow α τ → LftDead Γ α → Compat D τ₀ (.shrBorrow α τ) → SubSem W A Δ Γ Α m τ₀ v₁
  sharedMutLoanRight : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty}, m = .shared → v₁ = .mutLoan α τ' → SubSem W A Δ (Γ.killOpt α) Α .shared τ τ' → SubSem W A Δ Γ Α m τ v₁
  sharedShrLoanLeft : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ : Ty} {α : Option Lifetime} {τ τ' : Ty}, m = .shared → v₀ = .shrLoan α τ → SubSem W A Δ Γ Α .shared τ τ' → SubSem W A Δ Γ Α m v₀ τ'
  sharedResLoan : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}, m = .shared → v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .resLoan α' τ'_p τ'_c β' τ'_f → LftGe Γ α α' → LftLe Γ β β' → Compat D τ_p τ'_p → SubSem W A Δ Γ (LftSet.filterLe Γ α Α) .shared τ_c τ'_c → SubSem W A Δ Γ Α .shared τ_f τ'_f → SubSem W A Δ Γ Α m v₀ v₁
  sharedResLoanActivate : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}, m = .shared → v₀ = .resLoan α τ_p τ_c β τ_f → v₁ = .mutLoan β τ_f → LftDead Γ α → Compat D τ_p τ_c → Compat D τ_c τ_f → SubSem W A Δ Γ Α m v₀ v₁
  covariant : ∀ {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Ty}, SubSem W A Δ Γ ∅ m τ τ' → SubVSem W A Δ Γ m .covariant τ τ'
  contravariant : ∀ {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Ty}, SubSem W A Δ Γ ∅ m τ' τ → SubVSem W A Δ Γ m .contravariant τ τ'
  invariant : ∀ {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Ty}, SubSem W A Δ Γ ∅ m τ τ' → SubSem W A Δ Γ ∅ m τ' τ → SubVSem W A Δ Γ m .invariant τ τ'

/-- One field per rule of `Forgettable`. -/
structure ForgettableLaws : Prop where
  subtype : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ τ' : Ty}, SubSem W A Δ Γ Α .regular τ τ' → ForgSem W A Δ Γ Α inside τ' → ForgSem W A Δ Γ Α inside τ
  var : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {a : String}, v = .var a → TyVarForget Δ a → ForgSem W A Δ Γ Α inside v
  box : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ : Ty}, v = .box τ → ForgSem W A Δ Γ Α true τ → ForgSem W A Δ Γ Α inside v
  lit : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {τ_lit : Literal.Ty}, v = .lit τ_lit → ForgSem W A Δ Γ Α inside v
  bot : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ : Ty}, v = .bot τ → ForgSem W A Δ Γ Α inside v
  fnPtr : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}, v = .fnPtr n C τs τ → ForgSem W A Δ Γ Α inside v
  tuple : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {τs : List Ty}, v = .tuple τs → (∀ i (hi : i < τs.length), ForgSem W A Δ Γ Α inside τs[i]) → ForgSem W A Δ Γ Α inside v
  mutBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ_p τ_c : Ty}, v = .mutBorrow β τ_p τ_c → SubSem W A Δ (Γ.killOpt β) ∅ .regular τ_c τ_p → ForgSem W A Δ Γ (LftSet.filterLe Γ β Α) true τ_c → ForgSem W A Δ Γ Α inside v
  shrBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty}, v = .shrBorrow β τ → ForgSem W A Δ Γ Α inside v
  resBorrow : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}, v = .resBorrow α τ_p β τ_f → ForgSem W A Δ Γ Α inside (.mutBorrow β τ_f τ_p) → ForgSem W A Δ Γ Α inside v
  mutLoan : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty}, v = .mutLoan β τ → ForgSem W A Δ Γ Α inside τ → (inside = true ∨ LftDead Γ β) → ForgSem W A Δ Γ Α inside v
  shrLoan : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty}, v = .shrLoan β τ → ForgSem W A Δ Γ (Α ∪ {β}) inside τ → (inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) → ForgSem W A Δ Γ Α inside v
  resLoan : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}, v = .resLoan α τ_p τ_c β τ_f → ForgSem W A Δ Γ Α inside (.mutBorrow α τ_p τ_c) → ForgSem W A Δ Γ Α inside (.mutLoan β τ_f) → ForgSem W A Δ Γ Α inside v
  adt : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}, v = .adt T (αs.map LftVar.ofOpt) τs → v.WellFormed D Δ → D.HasTypeDecl T T_d → /- The value is applied at the declared arity. Substitution into a declared field type is positional, so without this the clause premise below would say nothing about the type variables left unsubstituted. -/ (hlenα : T_d.lifetimes.length = αs.length) → (hlenτ : T_d.typeVars.length = τs.length) → AdtLftForgettable D Γ T αs → (∀ j (hj : j < τs.length), T_d.varIsForget j = true → ForgSem W A Δ Γ ∅ false τs[j]) → ForgSem W A Δ Γ Α inside v
  cons : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {n : Nat} {τs υs : List Ty}, v = .cons T n τs υs → D.HasTypeDecl T T_d → (hlenτ : T_d.typeVars.length = τs.length) → (hn : n < T_d.constructors.length) → (hlenυ : υs.length = (T_d.ctor n).fields.length) → (∀ k (hk : k < υs.length), ForgSem W A Δ Γ Α inside υs[k]) → ForgSem W A Δ Γ Α inside v
  struct : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {σ : Subst}, v = .adt T (αs.map LftVar.ofOpt) τs → D.HasTypeDecl T T_d → (hlenα : T_d.lifetimes.length = αs.length) → (hlenτ : T_d.typeVars.length = τs.length) → T_d.constructors.length = 1 → T_d.ctorExists 0 = [] → σ = T_d.substParams αs τs → (∀ k (hk : k < (T_d.ctor 0).fields.length), ForgSem W A Δ Γ Α inside (Ty.subst σ (T_d.ctor 0).fields[k])) → ForgSem W A Δ Γ Α inside v
  symbolic : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty}, v = .symbolic s τ_lit → ForgSem W A Δ Γ Α inside v
  ifThenElse : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ₀ τ₁ : Ty} {s : SymbolicId}, v = .ifThenElse s τ₀ τ₁ → ForgSem W A Δ Γ Α inside τ₀ → ForgSem W A Δ Γ Α inside τ₁ → ForgSem W A Δ Γ Α inside v
  variants : ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {τs : List Ty} {V : List (Option (List Ty))}, v = .variants T τs V → D.HasTypeDecl T T_d → T_d.typeVars.length = τs.length → V.length = T_d.constructors.length → (∀ n υs, Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length) → (∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), ForgSem W A Δ Γ Α inside υs[k]) → ForgSem W A Δ Γ Α inside v

/-- One field per rule of `Ty.Endable`. -/
structure EndableLaws : Prop where
  lit : ∀ {Γ : LftCtx}, ∀ {v : Ty} {τ_lit : Literal.Ty}, v = .lit τ_lit → EndableSem W A Δ Γ v
  var : ∀ {Γ : LftCtx}, ∀ {v : Ty} {a : String}, v = .var a → EndableSem W A Δ Γ v
  tuple : ∀ {Γ : LftCtx}, ∀ {v : Ty} {τs : List Ty}, v = .tuple τs → (∀ i (hi : i < τs.length), EndableSem W A Δ Γ τs[i]) → EndableSem W A Δ Γ v
  mutBorrow : ∀ {Γ : LftCtx}, ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty}, v = .mutBorrow α τ_p τ_c → (LftDead Γ α → SubSem W A Δ Γ ∅ .regular τ_c τ_p) → EndableSem W A Δ Γ τ_c → EndableSem W A Δ Γ v
  shrBorrow : ∀ {Γ : LftCtx}, ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}, v = .shrBorrow α τ → EndableSem W A Δ Γ v
  resBorrow : ∀ {Γ : LftCtx}, ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}, v = .resBorrow α τ_p β τ_f → EndableSem W A Δ Γ τ_p → (LftDead Γ β → SubSem W A Δ Γ ∅ .regular τ_p τ_f) → EndableSem W A Δ Γ v
  mutLoan : ∀ {Γ : LftCtx}, ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}, v = .mutLoan α τ → EndableSem W A Δ Γ τ → EndableSem W A Δ Γ v
  shrLoan : ∀ {Γ : LftCtx}, ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}, v = .shrLoan α τ → EndableSem W A Δ Γ τ → EndableSem W A Δ Γ v
  resLoan : ∀ {Γ : LftCtx}, ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}, v = .resLoan α τ_p τ_c β τ_f → EndableSem W A Δ Γ τ_c → EndableSem W A Δ Γ τ_f → (LftDead Γ α → SubSem W A Δ Γ ∅ .regular (.mutBorrow α τ_p τ_c) (.bot (.mutBorrow α τ_p τ_c))) → EndableSem W A Δ Γ v
  box : ∀ {Γ : LftCtx}, ∀ {v τ : Ty}, v = .box τ → EndableSem W A Δ Γ τ → EndableSem W A Δ Γ v
  bot : ∀ {Γ : LftCtx}, ∀ {v τ : Ty}, v = .bot τ → EndableSem W A Δ Γ v
  fnPtr : ∀ {Γ : LftCtx}, ∀ {v : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}, v = .fnPtr n C τs τ → EndableSem W A Δ Γ v
  adtPending : ∀ {Γ : LftCtx}, ∀ {v : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}, v = .adt T (αs.map LftVar.ofOpt) τs → D.HasTypeDecl T T_d → AdtLftPending Γ αs → ForgSem W A Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs) → EndableSem W A Δ Γ v
  adt : ∀ {Γ : LftCtx}, ∀ {v : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}, v = .adt T (αs.map LftVar.ofOpt) τs → D.HasTypeDecl T T_d → T_d.lifetimes.length = αs.length → ¬ AdtLftPending Γ αs → (∀ j (hj : j < τs.length), T_d.varIsForget j = true → EndableSem W A Δ Γ τs[j]) → EndableSem W A Δ Γ v
  cons : ∀ {Γ : LftCtx}, ∀ {v : Ty} {T : String} {n : Nat} {τs υs : List Ty}, v = .cons T n τs υs → (∀ k (hk : k < υs.length), EndableSem W A Δ Γ υs[k]) → EndableSem W A Δ Γ v
  symbolic : ∀ {Γ : LftCtx}, ∀ {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty}, v = .symbolic s τ_lit → EndableSem W A Δ Γ v
  ifThenElse : ∀ {Γ : LftCtx}, ∀ {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty}, v = .ifThenElse s τ₀ τ₁ → EndableSem W A Δ Γ τ₀ → EndableSem W A Δ Γ τ₁ → EndableSem W A Δ Γ v
  variants : ∀ {Γ : LftCtx}, ∀ {v : Ty} {T : String} {τs : List Ty} {V : List (Option (List Ty))}, v = .variants T τs V → (∀ n υs, Variants.lookup V n = some υs → ∀ k (hk : k < υs.length), EndableSem W A Δ Γ υs[k]) → EndableSem W A Δ Γ v

/-- One field per rule of `Ty.EndLifetimes`. -/
structure EndLftLaws : Prop where
  lit : ∀ {Γ : LftCtx} {v v' : Ty} {τ_lit : Literal.Ty}, v = .lit τ_lit → v' = .lit τ_lit → EndLftSem W A Γ v v'
  var : ∀ {Γ : LftCtx} {v v' : Ty} {a : String}, v = .var a → v' = .var a → EndLftSem W A Γ v v'
  box : ∀ {Γ : LftCtx} {v v' τ τ' : Ty}, v = .box τ → v' = .box τ' → EndLftSem W A Γ τ τ' → EndLftSem W A Γ v v'
  mutBorrowDead : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty}, v = .mutBorrow α τ_p τ_c → v' = .mutBorrow none τ'_p τ'_c → LftDead Γ α → EndLftSem W A Γ τ_p τ'_p → EndLftSem W A Γ τ_c τ'_c → EndLftSem W A Γ v v'
  mutBorrowLive : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty}, v = .mutBorrow α τ_p τ_c → v' = .mutBorrow α τ'_p τ'_c → LftLiveOpt Γ α → EndLftSem W A Γ τ_p τ'_p → EndLftSem W A Γ τ_c τ'_c → EndLftSem W A Γ v v'
  shrBorrowDead : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime} {τ τ' : Ty}, v = .shrBorrow α τ → v' = .shrBorrow none τ' → LftDead Γ α → EndLftSem W A Γ τ τ' → EndLftSem W A Γ v v'
  shrBorrowLive : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime} {τ τ' : Ty}, v = .shrBorrow α τ → v' = .shrBorrow α τ' → LftLiveOpt Γ α → EndLftSem W A Γ τ τ' → EndLftSem W A Γ v v'
  resBorrow : ∀ {Γ : LftCtx} {v v' τ_p τ'_p τ_f τ'_f : Ty} {α α' β β' : Option Lifetime}, v = .resBorrow α τ_p β τ_f → v' = .resBorrow α' τ'_p β' τ'_f → α' = Γ.endLft α → β' = Γ.endLft β → EndLftSem W A Γ τ_p τ'_p → EndLftSem W A Γ τ_f τ'_f → EndLftSem W A Γ v v'
  mutLoanDead : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime} {τ τ' : Ty}, v = .mutLoan α τ → v' = .mutLoan none τ' → LftDead Γ α → EndLftSem W A Γ τ τ' → EndLftSem W A Γ v v'
  mutLoanLive : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime} {τ τ' : Ty}, v = .mutLoan α τ → v' = .mutLoan α τ' → LftLiveOpt Γ α → EndLftSem W A Γ τ τ' → EndLftSem W A Γ v v'
  shrLoanDead : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime} {τ τ' : Ty}, v = .shrLoan α τ → v' = .shrLoan none τ' → LftDead Γ α → EndLftSem W A Γ τ τ' → EndLftSem W A Γ v v'
  shrLoanLive : ∀ {Γ : LftCtx} {v v' : Ty} {α : Option Lifetime} {τ τ' : Ty}, v = .shrLoan α τ → v' = .shrLoan α τ' → LftLiveOpt Γ α → EndLftSem W A Γ τ τ' → EndLftSem W A Γ v v'
  resLoan : ∀ {Γ : LftCtx} {v v' τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty} {α α' β β' : Option Lifetime}, v = .resLoan α τ_p τ_c β τ_f → v' = .resLoan α' τ'_p τ'_c β' τ'_f → α' = Γ.endLft α → β' = Γ.endLft β → EndLftSem W A Γ τ_p τ'_p → EndLftSem W A Γ τ_c τ'_c → EndLftSem W A Γ τ_f τ'_f → EndLftSem W A Γ v v'
  bot : ∀ {Γ : LftCtx} {v v' τ τ' : Ty}, v = .bot τ → v' = .bot τ' → Compat D τ τ' → EndLftSem W A Γ v v'
  fnPtr : ∀ {Γ : LftCtx} {Γ' : LftCtx} {v v' τ τ' τ'' : Ty} {n : Nat} {C C' : List LftVarConstraint} {C_o : List LftOptConstraint} {τs τs' τs'' : List Ty} {βs : List Lifetime}, v = .fnPtr n C τs τ → v' = .fnPtr n C' τs' τ' → Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes) → Γ' = Γ.addLives βs → (hlen : τs.length = τs'.length) → (hlen' : τs'.length = τs''.length) → /- `∀ k. End(…, τ''_k) ∧ τ'_k = close(βs, τ''_k)` is split in two premises: Lean does not accept the judgement nested inside a conjunction -/ (∀ k (hk : k < τs.length), EndLftSem W A Γ' (τs[k].open (βs.map some)) τs''[k]) → (∀ k (hk : k < τs.length), τs'[k] = τs''[k].close βs) → EndLftSem W A Γ' (τ.open (βs.map some)) τ'' → τ' = τ''.close βs → LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar → C' = LftOptConstraint.close βs (endConstraints Γ' C_o) → Ty.EndLifetimes D Γ v v' → (∃ Δ : TyVarCtx, Δ.names.Finite ∧ v.WellFormed D Δ) → EndLftSem W A Γ v v'
  tuple : ∀ {Γ : LftCtx} {v v' : Ty} {τs τs' : List Ty}, v = .tuple τs → v' = .tuple τs' → (hlen : τs.length = τs'.length) → (∀ i (hi : i < τs.length), EndLftSem W A Γ τs[i] τs'[i]) → EndLftSem W A Γ v v'
  adt : ∀ {Γ : LftCtx} {v v' : Ty} {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}, v = .adt T (αs.map LftVar.ofOpt) τs → v' = .adt T (αs'.map LftVar.ofOpt) τs' → (hlenα : αs.length = αs'.length) → (∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i]) → (hlen : τs.length = τs'.length) → (∀ j (hj : j < τs.length), EndLftSem W A Γ τs[j] τs'[j]) → (∀ j (hj : j < τs.length), Ty.EndLifetimes D Γ τs[j] τs'[j]) → (∃ Δ : TyVarCtx, Δ.names.Finite ∧ v.WellFormed D Δ) → EndLftSem W A Γ v v'
  cons : ∀ {Γ : LftCtx} {v v' : Ty} {T : String} {n : Nat} {τs τs' υs υs' : List Ty}, v = .cons T n τs υs → v' = .cons T n τs' υs' → (hlenτ : τs.length = τs'.length) → (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) → (hlenυ : υs.length = υs'.length) → (∀ k (hk : k < υs.length), EndLftSem W A Γ υs[k] υs'[k]) → EndLftSem W A Γ v v'
  symbolic : ∀ {Γ : LftCtx} {v v' : Ty} {s : SymbolicId} {τ_lit : Literal.Ty}, v = .symbolic s τ_lit → v' = .symbolic s τ_lit → EndLftSem W A Γ v v'
  ifThenElse : ∀ {Γ : LftCtx} {v v' τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId}, v = .ifThenElse s τ₀ τ₁ → v' = .ifThenElse s τ'₀ τ'₁ → EndLftSem W A Γ τ₀ τ'₀ → EndLftSem W A Γ τ₁ τ'₁ → EndLftSem W A Γ v v'
  variants : ∀ {Γ : LftCtx} {v v' : Ty} {T : String} {τs τs' : List Ty} {V V' : List (Option (List Ty))}, v = .variants T τs V → v' = .variants T τs' V' → (hlenτ : τs.length = τs'.length) → (∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) → V.length = V'.length → (∀ n, Variants.lookup V n = none ↔ Variants.lookup V' n = none) → (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' → υs.length = υs'.length) → (∀ n υs υs', Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' → ∀ k (hk : k < υs.length) (hk' : k < υs'.length), EndLftSem W A Γ υs[k] υs'[k]) → EndLftSem W A Γ v v'

end Laws

variable {W A : Type} [Worlds W A] {D : DeclCtx} {Δ : TyVarCtx}

/-- Splits the well-formedness of a type built by a constructor into its components. -/
local macro "wf_split" : tactic => `(tactic| (try subst_vars) <;> (try simp only [Ty.WellFormed.tuple_iff,
  Ty.WellFormed.mutBorrow_iff, Ty.WellFormed.shrBorrow_iff, Ty.WellFormed.mutLoan_iff, Ty.WellFormed.shrLoan_iff,
  Ty.WellFormed.box_iff, Ty.WellFormed.resLoan_iff, Ty.WellFormed.resBorrow_iff, Ty.WellFormed.bot_iff,
  Ty.WellFormed.ifThenElse_iff, Ty.WellFormed.adt_iff, Ty.WellFormed.cons_iff] at *) <;> (try casesm* _ ∧ _, ∃ _, _))

/-- An induction hypothesis at the components. -/
local macro "wf_ih" : tactic => `(tactic| solve_by_elim (maxDepth := 10) [List.getElem_mem, Compat.symm])

end BorrowCheck.BL.Sound
