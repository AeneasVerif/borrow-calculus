module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath
public import BorrowCheck.LLBCA.Proofs.BCFieldTypesExists
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PinAlong
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

/-!
# Dead clauses along the transparent paths, closed under subtyping (round m256A)

`reports/bc3-wA-m256.md`. LLBCα-side file: BC-type lemmas only (no BC file is edited).

`BC.Ty.GPath_m256A` is the transparent path of `Ty.ArlPathAt` extended with the current type of a
reserved loan, the branches of a conditional, and ADT field instances whose existential lifetimes
satisfy a side condition `ok` (at the instance level: not dead). `BC.Ty.DeadGood_m256A Γ τ` says every
mutable-borrow type with a dead region read along such a path of `τ` has its dead clause.

* `BC.ForgetHead.gpath_m256A`: forgettability (read as `ForgetHead`) descends along the paths, so a
  forgettable type is dead-good (`BC.Forgettable.deadGood_m256A`): the kill-step of
  Forgettable-MutableBorrow at a dead region is the dead clause.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m256A): the transparent paths of `Ty.ArlPathAt`, extended with the current type
    of a reserved loan (`loan`), the two branches of a conditional, and the field instances of an
    ADT type at a constructor with existentials `γs` satisfying `ok`. -/
inductive Ty.GPath_m256A (D : DeclCtx) (ok : Option Lifetime → Prop) : Ty → PathElems → Ty → Prop
  | nil {τ : Ty} : Ty.GPath_m256A D ok τ [] τ
  | box {τ u : Ty} {P : PathElems} :
      Ty.GPath_m256A D ok τ P u → Ty.GPath_m256A D ok (.box τ) (.deref :: P) u
  | tuple {τs : List Ty} {i : Nat} {τ u : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.GPath_m256A D ok τ P u →
      Ty.GPath_m256A D ok (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.GPath_m256A D ok υ P u →
      Ty.GPath_m256A D ok (.cons T n τs υs) (.field k :: P) u
  | mutBorrow {α : Option LftVar} {τ_p τ_c u : Ty} {P : PathElems} :
      Ty.GPath_m256A D ok τ_c P u → Ty.GPath_m256A D ok (.mutBorrow α τ_p τ_c) (.deref :: P) u
  | mutLoan {ρ : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.GPath_m256A D ok τ P u → Ty.GPath_m256A D ok (.mutLoan ρ τ) P u
  | shrLoan {ρ : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.GPath_m256A D ok τ P u → Ty.GPath_m256A D ok (.shrLoan ρ τ) P u
  | resLoan {α β : Option LftVar} {τ_p τ_c τ_f u : Ty} {P : PathElems} :
      Ty.GPath_m256A D ok (.mutLoan β τ_f) P u →
      Ty.GPath_m256A D ok (.resLoan α τ_p τ_c β τ_f) P u
  | resLoanCur {α β : Option LftVar} {τ_p τ_c τ_f u : Ty} {P : PathElems} :
      Ty.GPath_m256A D ok τ_c P u →
      Ty.GPath_m256A D ok (.resLoan α τ_p τ_c β τ_f) (.loan :: P) u
  | resBorrow {α β : Option LftVar} {τ_p τ_f u : Ty} {P : PathElems} :
      Ty.GPath_m256A D ok (.mutBorrow β τ_f τ_p) P u →
      Ty.GPath_m256A D ok (.resBorrow α τ_p β τ_f) P u
  | ite0 {s : SymbolicId} {τ₀ τ₁ u : Ty} {P : PathElems} :
      Ty.GPath_m256A D ok τ₀ P u → Ty.GPath_m256A D ok (.ifThenElse s τ₀ τ₁) P u
  | ite1 {s : SymbolicId} {τ₀ τ₁ u : Ty} {P : PathElems} :
      Ty.GPath_m256A D ok τ₁ P u → Ty.GPath_m256A D ok (.ifThenElse s τ₀ τ₁) P u
  | adt {T : String} {T_d : TypeDecl} {n k : Nat} {αs : List (Option Lifetime)}
      {τs : List Ty} {γs : List (Option Lifetime)} {F u : Ty} {P : PathElems} :
      D.HasTypeDecl T T_d → γs.length = (T_d.ctorExists n).length → (∀ g ∈ γs, ok g) →
      (T_d.fieldTypesExists n αs τs γs)[k]? = some F → Ty.GPath_m256A D ok F P u →
      Ty.GPath_m256A D ok (.adt T (αs.map LftVar.ofOpt) τs) (.field k :: P) u
  /-- Round m638B: a field of a present variant of a set of variants (as `Ty.ArlPathAt`). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {m k : Nat}
      {υs : List Ty} {υ u : Ty} {P : PathElems} :
      Variants.lookup V m = some υs → υs[k]? = some υ → Ty.GPath_m256A D ok υ P u →
      Ty.GPath_m256A D ok (.variants T τs V) (.field k :: P) u

namespace Ty.GPath_m256A

theorem append {D : DeclCtx} {ok : Option Lifetime → Prop} {τ m u : Ty} {P₁ P₂ : PathElems}
    (h₁ : Ty.GPath_m256A D ok τ P₁ m) (h₂ : Ty.GPath_m256A D ok m P₂ u) :
    Ty.GPath_m256A D ok τ (P₁ ++ P₂) u := by
  induction h₁ with
  | nil => exact h₂
  | box _ ih => exact .box (ih h₂)
  | tuple hget _ ih => exact .tuple hget (ih h₂)
  | cons hget _ ih => exact .cons hget (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)
  | mutLoan _ ih => exact .mutLoan (ih h₂)
  | shrLoan _ ih => exact .shrLoan (ih h₂)
  | resLoan _ ih => exact .resLoan (ih h₂)
  | resLoanCur _ ih => exact .resLoanCur (ih h₂)
  | resBorrow _ ih => exact .resBorrow (ih h₂)
  | ite0 _ ih => exact .ite0 (ih h₂)
  | ite1 _ ih => exact .ite1 (ih h₂)
  | adt hd hl hok hF _ ih => exact .adt hd hl hok hF (ih h₂)
  | variants hl hk _ ih => exact .variants hl hk (ih h₂)

/-- A weaker side condition on the existentials keeps the path. -/
theorem mono {D : DeclCtx} {ok ok' : Option Lifetime → Prop} (hok : ∀ g, ok g → ok' g)
    {τ u : Ty} {P : PathElems} (h : Ty.GPath_m256A D ok τ P u) : Ty.GPath_m256A D ok' τ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | resLoan _ ih => exact .resLoan ih
  | resLoanCur _ ih => exact .resLoanCur ih
  | resBorrow _ ih => exact .resBorrow ih
  | ite0 _ ih => exact .ite0 ih
  | ite1 _ ih => exact .ite1 ih
  | adt hd hl hg hF _ ih => exact .adt hd hl (fun g hm => hok g (hg g hm)) hF ih
  | variants hl hk _ ih => exact .variants hl hk ih

/-- `Ty.ArlPathAt` is a path (existential-free constructors). -/
theorem of_arlPathAt {D : DeclCtx} {ok : Option Lifetime → Prop} {τ u : Ty} {P : PathElems}
    (h : Ty.ArlPathAt D τ P u) : Ty.GPath_m256A D ok τ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | resLoan _ ih => exact .resLoan ih
  | resBorrow _ ih => exact .resBorrow ih
  | @consAdt T T_d n k αs τs F u P hd hex hF _ ih =>
      refine .adt (n := n) (γs := []) hd (by simp [hex]) (by simp) ?_ ih
      rw [TypeDecl.fieldTypes_of_ctorExists_nil hex]
      exact hF
  | variants hl hk _ ih => exact .variants hl hk ih

end Ty.GPath_m256A

/-- Proof-only (round m256A): **every mutable-borrow type with a dead region read along a path of `τ`
    whose ADT steps take non-dead existentials has its dead clause**, for paths of length at most
    `k`. -/
def Ty.DeadGoodN_m256A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (k : Nat) (τ : Ty) : Prop :=
  ∀ (P : PathElems) (b : Option Lifetime) (p c : Ty), P.length ≤ k →
    Ty.GPath_m256A D (fun g => ¬ LftDead Γ g) τ P (.mutBorrow (LftVar.ofOpt b) p c) →
    LftDead Γ b → Subtype D Δ Γ ∅ c p

/-- Proof-only (round m256A): `Ty.DeadGoodN_m256A` at every length. -/
def Ty.DeadGood_m256A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ : Ty) : Prop :=
  ∀ k, Ty.DeadGoodN_m256A D Δ Γ k τ

theorem Ty.DeadGood_m256A.of_forall {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty}
    (h : ∀ (P : PathElems) (b : Option Lifetime) (p c : Ty),
      Ty.GPath_m256A D (fun g => ¬ LftDead Γ g) τ P (.mutBorrow (LftVar.ofOpt b) p c) →
      LftDead Γ b → Subtype D Δ Γ ∅ c p) : Ty.DeadGood_m256A D Δ Γ τ :=
  fun _ P b p c _ hp hb => h P b p c hp hb

theorem Ty.DeadGood_m256A.apply {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty}
    (h : Ty.DeadGood_m256A D Δ Γ τ) {P : PathElems} {b : Option Lifetime} {p c : Ty}
    (hp : Ty.GPath_m256A D (fun g => ¬ LftDead Γ g) τ P (.mutBorrow (LftVar.ofOpt b) p c))
    (hb : LftDead Γ b) : Subtype D Δ Γ ∅ c p :=
  h P.length P b p c le_rfl hp hb

/-- The dead-good fact is inherited along a path (the suffix of a path is a path). -/
theorem Ty.DeadGood_m256A.along {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ m : Ty}
    {Q : PathElems} (h : Ty.DeadGood_m256A D Δ Γ τ)
    (hq : Ty.GPath_m256A D (fun g => ¬ LftDead Γ g) τ Q m) : Ty.DeadGood_m256A D Δ Γ m :=
  Ty.DeadGood_m256A.of_forall fun _ _ _ _ hp hb => h.apply (hq.append hp) hb


/-! ### The dead-good fact, head by head -/

namespace Ty.DeadGoodN_m256A

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- Paths are monotone in the length bound. -/
theorem mono {k k' : Nat} (hk : k' ≤ k) {τ : Ty} (h : Ty.DeadGoodN_m256A D Δ Γ k τ) :
    Ty.DeadGoodN_m256A D Δ Γ k' τ :=
  fun P b p c hl hp hb => h P b p c (hl.trans hk) hp hb

/-- A head with no path step (and no mutable-borrow head) is dead-good. -/
theorem leaf {k : Nat} {τ : Ty} (hτ : ∀ ρ p c, τ ≠ .mutBorrow ρ p c)
    (hstep : ∀ {P u}, Ty.GPath_m256A D (fun g => ¬ LftDead Γ g) τ P u → P = [] ∧ u = τ) :
    Ty.DeadGoodN_m256A D Δ Γ k τ := by
  intro P b p c _ hp _
  obtain ⟨-, hu⟩ := hstep hp
  exact absurd hu.symm (hτ _ _ _)

theorem mutBorrow_intro {k : Nat} {ρ : Option LftVar} {τ_p τ_c : Ty}
    (hcl : ∀ b, ρ = LftVar.ofOpt b → LftDead Γ b → Subtype D Δ Γ ∅ τ_c τ_p)
    (hc : ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' τ_c) :
    Ty.DeadGoodN_m256A D Δ Γ k (.mutBorrow ρ τ_p τ_c) := by
  intro P b p c hl hp hb
  cases hp with
  | nil => exact hcl b rfl hb
  | mutBorrow hp' =>
      simp only [List.length_cons] at hl
      exact hc _ (by omega) _ b p c le_rfl hp' hb

theorem mutBorrow_elim {k : Nat} {ρ : Option LftVar} {τ_p τ_c : Ty}
    (h : Ty.DeadGoodN_m256A D Δ Γ k (.mutBorrow ρ τ_p τ_c)) :
    (∀ b, ρ = LftVar.ofOpt b → LftDead Γ b → Subtype D Δ Γ ∅ τ_c τ_p) ∧
      ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' τ_c := by
  refine ⟨fun b hρ hb => ?_, fun k' hk' P b p c hl hp hb => ?_⟩
  · subst hρ
    exact h [] b τ_p τ_c (Nat.zero_le _) .nil hb
  · exact h (.deref :: P) b p c (by simp only [List.length_cons]; omega) (.mutBorrow hp) hb

theorem box_intro {k : Nat} {τ : Ty} (hc : ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' τ) :
    Ty.DeadGoodN_m256A D Δ Γ k (.box τ) := by
  intro P b p c hl hp hb
  cases hp with
  | box hp' =>
      simp only [List.length_cons] at hl
      exact hc _ (by omega) _ b p c le_rfl hp' hb

theorem box_elim {k : Nat} {τ : Ty} (h : Ty.DeadGoodN_m256A D Δ Γ k (.box τ)) :
    ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' τ :=
  fun _ hk' P b p c hl hp hb =>
    h (.deref :: P) b p c (by simp only [List.length_cons]; omega) (.box hp) hb

theorem tuple_intro {k : Nat} {τs : List Ty}
    (hc : ∀ (i : Nat) (τ : Ty), τs[i]? = some τ → ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' τ) :
    Ty.DeadGoodN_m256A D Δ Γ k (.tuple τs) := by
  intro P b p c hl hp hb
  cases hp with
  | tuple hget hp' =>
      simp only [List.length_cons] at hl
      exact hc _ _ hget _ (by omega) _ b p c le_rfl hp' hb

theorem tuple_elim {k : Nat} {τs : List Ty} (h : Ty.DeadGoodN_m256A D Δ Γ k (.tuple τs)) :
    ∀ (i : Nat) (τ : Ty), τs[i]? = some τ → ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' τ :=
  fun _ _ hget _ hk' P b p c hl hp hb =>
    h (.field _ :: P) b p c (by simp only [List.length_cons]; omega) (.tuple hget hp) hb

theorem cons_intro {k : Nat} {T : String} {n : Nat} {τs υs : List Ty}
    (hc : ∀ (i : Nat) (υ : Ty), υs[i]? = some υ → ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' υ) :
    Ty.DeadGoodN_m256A D Δ Γ k (.cons T n τs υs) := by
  intro P b p c hl hp hb
  cases hp with
  | cons hget hp' =>
      simp only [List.length_cons] at hl
      exact hc _ _ hget _ (by omega) _ b p c le_rfl hp' hb

theorem cons_elim {k : Nat} {T : String} {n : Nat} {τs υs : List Ty}
    (h : Ty.DeadGoodN_m256A D Δ Γ k (.cons T n τs υs)) :
    ∀ (i : Nat) (υ : Ty), υs[i]? = some υ → ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' υ :=
  fun _ _ hget _ hk' P b p c hl hp hb =>
    h (.field _ :: P) b p c (by simp only [List.length_cons]; omega) (.cons hget hp) hb

theorem mutLoan_intro {k : Nat} {ρ : Option LftVar} {τ : Ty}
    (hc : Ty.DeadGoodN_m256A D Δ Γ k τ) : Ty.DeadGoodN_m256A D Δ Γ k (.mutLoan ρ τ) := by
  intro P b p c hl hp hb
  cases hp with
  | mutLoan hp' => exact hc P b p c hl hp' hb

theorem mutLoan_elim {k : Nat} {ρ : Option LftVar} {τ : Ty}
    (h : Ty.DeadGoodN_m256A D Δ Γ k (.mutLoan ρ τ)) : Ty.DeadGoodN_m256A D Δ Γ k τ :=
  fun P b p c hl hp hb => h P b p c hl (.mutLoan hp) hb

theorem shrLoan_intro {k : Nat} {ρ : Option LftVar} {τ : Ty}
    (hc : Ty.DeadGoodN_m256A D Δ Γ k τ) : Ty.DeadGoodN_m256A D Δ Γ k (.shrLoan ρ τ) := by
  intro P b p c hl hp hb
  cases hp with
  | shrLoan hp' => exact hc P b p c hl hp' hb

theorem shrLoan_elim {k : Nat} {ρ : Option LftVar} {τ : Ty}
    (h : Ty.DeadGoodN_m256A D Δ Γ k (.shrLoan ρ τ)) : Ty.DeadGoodN_m256A D Δ Γ k τ :=
  fun P b p c hl hp hb => h P b p c hl (.shrLoan hp) hb

theorem resLoan_intro {k : Nat} {α β : Option LftVar} {τ_p τ_c τ_f : Ty}
    (hc : ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' τ_c)
    (hf : Ty.DeadGoodN_m256A D Δ Γ k (.mutLoan β τ_f)) :
    Ty.DeadGoodN_m256A D Δ Γ k (.resLoan α τ_p τ_c β τ_f) := by
  intro P b p c hl hp hb
  cases hp with
  | resLoan hp' => exact hf P b p c hl hp' hb
  | resLoanCur hp' =>
      simp only [List.length_cons] at hl
      exact hc _ (by omega) _ b p c le_rfl hp' hb

theorem resLoan_elim {k : Nat} {α β : Option LftVar} {τ_p τ_c τ_f : Ty}
    (h : Ty.DeadGoodN_m256A D Δ Γ k (.resLoan α τ_p τ_c β τ_f)) :
    (∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' τ_c) ∧
      Ty.DeadGoodN_m256A D Δ Γ k (.mutLoan β τ_f) :=
  ⟨fun _ hk' P b p c hl hp hb =>
      h (.loan :: P) b p c (by simp only [List.length_cons]; omega) (.resLoanCur hp) hb,
    fun P b p c hl hp hb => h P b p c hl (.resLoan hp) hb⟩

theorem resBorrow_intro {k : Nat} {α β : Option LftVar} {τ_p τ_f : Ty}
    (hc : Ty.DeadGoodN_m256A D Δ Γ k (.mutBorrow β τ_f τ_p)) :
    Ty.DeadGoodN_m256A D Δ Γ k (.resBorrow α τ_p β τ_f) := by
  intro P b p c hl hp hb
  cases hp with
  | resBorrow hp' => exact hc P b p c hl hp' hb

theorem resBorrow_elim {k : Nat} {α β : Option LftVar} {τ_p τ_f : Ty}
    (h : Ty.DeadGoodN_m256A D Δ Γ k (.resBorrow α τ_p β τ_f)) :
    Ty.DeadGoodN_m256A D Δ Γ k (.mutBorrow β τ_f τ_p) :=
  fun P b p c hl hp hb => h P b p c hl (.resBorrow hp) hb

theorem ite_intro {k : Nat} {s : SymbolicId} {τ₀ τ₁ : Ty}
    (h₀ : Ty.DeadGoodN_m256A D Δ Γ k τ₀) (h₁ : Ty.DeadGoodN_m256A D Δ Γ k τ₁) :
    Ty.DeadGoodN_m256A D Δ Γ k (.ifThenElse s τ₀ τ₁) := by
  intro P b p c hl hp hb
  cases hp with
  | ite0 hp' => exact h₀ P b p c hl hp' hb
  | ite1 hp' => exact h₁ P b p c hl hp' hb

theorem ite_elim {k : Nat} {s : SymbolicId} {τ₀ τ₁ : Ty}
    (h : Ty.DeadGoodN_m256A D Δ Γ k (.ifThenElse s τ₀ τ₁)) :
    Ty.DeadGoodN_m256A D Δ Γ k τ₀ ∧ Ty.DeadGoodN_m256A D Δ Γ k τ₁ :=
  ⟨fun P b p c hl hp hb => h P b p c hl (.ite0 hp) hb,
    fun P b p c hl hp hb => h P b p c hl (.ite1 hp) hb⟩

/-- The ADT step: every field instance at non-dead existentials. -/
def AdtFields (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (k : Nat) (T : String)
    (αs : List (Option Lifetime)) (τs : List Ty) : Prop :=
  ∀ (T_d : TypeDecl) (n : Nat) (γs : List (Option Lifetime)) (i : Nat) (F : Ty),
    D.HasTypeDecl T T_d → γs.length = (T_d.ctorExists n).length → (∀ g ∈ γs, ¬ LftDead Γ g) →
    (T_d.fieldTypesExists n αs τs γs)[i]? = some F →
    ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' F

theorem adt_intro {k : Nat} {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
    (hc : AdtFields D Δ Γ k T αs τs) :
    Ty.DeadGoodN_m256A D Δ Γ k (.adt T (αs.map LftVar.ofOpt) τs) := by
  intro P b p c hl hp hb
  generalize hτ : Ty.adt T (αs.map LftVar.ofOpt) τs = τ at hp
  cases hp with
  | nil => cases hτ
  | adt hd hlen hok hF hp' =>
      injection hτ with hT hαs hτs
      rw [LftVar.map_ofOpt_inj] at hαs
      subst hT hαs hτs
      simp only [List.length_cons] at hl
      exact hc _ _ _ _ _ hd hlen hok hF _ (by omega) _ b p c le_rfl hp' hb
  | _ => cases hτ

theorem adt_elim {k : Nat} {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
    (h : Ty.DeadGoodN_m256A D Δ Γ k (.adt T (αs.map LftVar.ofOpt) τs)) :
    AdtFields D Δ Γ k T αs τs :=
  fun _ _ _ _ _ hd hlen hok hF _ hk' P b p c hl hp hb =>
    h (.field _ :: P) b p c (by simp only [List.length_cons]; omega) (.adt hd hlen hok hF hp) hb

/-- Round m638B: the fields of the present variants of a set of variants. -/
theorem variants_intro {k : Nat} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (hc : ∀ (m : Nat) (υs : List Ty), Variants.lookup V m = some υs → ∀ (i : Nat) (υ : Ty),
      υs[i]? = some υ → ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' υ) :
    Ty.DeadGoodN_m256A D Δ Γ k (.variants T τs V) := by
  intro P b p c hl hp hb
  cases hp with
  | variants hlk hget hp' =>
      simp only [List.length_cons] at hl
      exact hc _ _ hlk _ _ hget _ (by omega) _ b p c le_rfl hp' hb

theorem variants_elim {k : Nat} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (h : Ty.DeadGoodN_m256A D Δ Γ k (.variants T τs V)) :
    ∀ (m : Nat) (υs : List Ty), Variants.lookup V m = some υs → ∀ (i : Nat) (υ : Ty),
      υs[i]? = some υ → ∀ k', k' < k → Ty.DeadGoodN_m256A D Δ Γ k' υ :=
  fun _ _ hlk _ _ hget _ hk' P b p c hl hp hb =>
    h (.field _ :: P) b p c (by simp only [List.length_cons]; omega) (.variants hlk hget hp) hb

end Ty.DeadGoodN_m256A

/-! ### Forgettability descends along the paths -/

/-- A closed optional lifetime variable is the coercion of a free one. -/
theorem LftVar.eq_ofOpt_m256A {a : Option LftVar} (h : LftVar.ClosedIn [] a) :
    a = LftVar.ofOpt (LftVar.toFree? a) :=
  (LftVar.ofOpt_toFree?_of_closed h).symm

/-- **`ForgetHead` descends along the paths, for any side condition on the existentials**
    (round m256A): a structural step, a loan content, the current type of a reserved loan
    (Forgettable-ReservedLoan), the mutable loan of its future type (the same premises), the mutable
    borrow a reserved borrow stands for (the same premises), a conditional's branches and the field
    instances of an ADT type (`ForgetHead` of an ADT type: every field instance at every
    existential instantiation). -/
theorem ForgetHead.gpath_m256A {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {ok : Option Lifetime → Prop} :
    ∀ {τ : Ty} {P : PathElems} {u : Ty}, Ty.GPath_m256A D ok τ P u →
      ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool}, τ.WellFormed D Δ →
      ForgetHead D Δ Γ inside Α τ →
      u.WellFormed D Δ ∧ ∃ (Α' : LftSet) (inside' : Bool), ForgetHead D Δ Γ inside' Α' u := by
  intro τ P u h
  induction h with
  | nil => exact fun hw hh => ⟨hw, _, _, hh⟩
  | box _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      have hw' := Ty.WellFormed.box_iff.mp hw
      exact ih hw' (hh.forgetHead hD hw')
  | tuple hget _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      have hw' := Ty.WellFormed.tuple_iff.mp hw _ hmem
      exact ih hw' ((hh _ hmem).forgetHead hD hw')
  | cons hget _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      have hmem := List.mem_of_getElem? hget
      have hw' := (Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem
      exact ih hw' ((hh _ hmem).forgetHead hD hw')
  | mutBorrow _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      have hw' := (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
      exact ih hw' (hh.2.forgetHead hD hw')
  | mutLoan _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.2
  | shrLoan _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      exact ih (Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.2
  | resLoan _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      obtain ⟨-, -, -, -, hfw, -, hβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
      refine ih (Α := Α) (inside := inside) (Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, hβ⟩) ?_
      simp only [ForgetHead]
      exact hh.2
  | resLoanCur _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      have hw' := (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
      exact ih hw' (hh.1.2.forgetHead hD hw')
  | resBorrow _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      obtain ⟨hc, hpw, hfw, -, hβ⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      refine ih (Α := Α) (inside := inside) (Ty.WellFormed.mutBorrow_iff.mpr ⟨Compat.symm hc, hfw, hpw, hβ⟩) ?_
      simp only [ForgetHead]
      exact hh
  | ite0 _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      have hw' := (Ty.WellFormed.ifThenElse_iff.mp hw).2.1
      exact ih hw' (hh.1.forgetHead hD hw')
  | ite1 _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      have hw' := (Ty.WellFormed.ifThenElse_iff.mp hw).2.2
      exact ih hw' (hh.2.forgetHead hD hw')
  | @adt T T_d n k αs τs γs F u P hd _ _ hF _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
        List.map_id'] at hh
      have hk : k < (T_d.fieldTypesExists n αs τs γs).length := (List.getElem?_eq_some_iff.mp hF).1
      have hFw : F.WellFormed D Δ := by
        rw [← (List.getElem?_eq_some_iff.mp hF).2]
        exact TypeDecl.fieldTypesExists_wellFormed hD hd hw k hk
      exact ih hFw ((hh T_d hd n γs F (List.mem_of_getElem? hF)).forgetHead hD hFw)
  | @variants T τs V m k υs υ u P hl hget _ ih =>
      intro Γ Α inside hw hh
      simp only [ForgetHead] at hh
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      have hw' := (Ty.WellFormed.variants_inv hw).2 m υs hl k hk
      exact ih hw' ((hh υs (Variants.lookup_mem hl) _ (List.getElem_mem hk)).forgetHead hD hw')

/-- **A forgettable type has the kill-step of every mutable-borrow type along its paths.** -/
theorem Forgettable.gpath_kill_m256A {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {ok : Option Lifetime → Prop} {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty}
    (hw : τ.WellFormed D Δ) (hf : Forgettable D Δ Γ Α inside τ) {P : PathElems}
    {ρ : Option LftVar} {p c : Ty} (hp : Ty.GPath_m256A D ok τ P (.mutBorrow ρ p c)) :
    Subtype D Δ (Γ.killOpt (LftVar.toFree? ρ)) ∅ c p := by
  obtain ⟨-, Α', ins', hh⟩ := ForgetHead.gpath_m256A hD hp hw (hf.forgetHead hD hw)
  simp only [ForgetHead] at hh
  exact hh.1

/-- **A forgettable type is dead-good** (round m256A). -/
theorem Forgettable.deadGood_m256A {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty} (hw : τ.WellFormed D Δ)
    (hf : Forgettable D Δ Γ Α inside τ) : Ty.DeadGood_m256A D Δ Γ τ := by
  refine Ty.DeadGood_m256A.of_forall fun P b p c hp hb => ?_
  have h := Forgettable.gpath_kill_m256A hD hw hf hp
  rw [LftVar.toFree?_ofOpt, LftCtx.kill_eq_of_dead hb] at h
  exact h

/-! ### (GD) the dead-good fact goes DOWN any regular subtyping -/

/-- **(GD) The dead-good fact goes down any regular subtyping** (round m256A; transitivity included).
    A congruence carries each dead clause down as (HD) does (`BC.SubtypeTF.hdrGoodIf_down_m254A`): the
    index below a dead region is dead, the promise is contravariant and the current covariant; the
    rules whose source is forgettable (Subtype-Bot, the Dead-Right rules, RightForget, and the current
    type of ReservedLoan-Activate) are covered by `BC.Forgettable.deadGood_m256A`; an ADT step goes
    through the variance lemma `TypeDecl.fieldTypesExists_subtype` at the same existentials, on a
    strictly shorter path. Induction on the path length (outer) and on the derivation (inner). -/
theorem Ty.DeadGoodN_m256A.down {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    ∀ (k : Nat) {Γ : LftCtx} {Α : LftSet} {a b : Ty}, Subtype D Δ Γ Α a b → a.WellFormed D Δ →
      Ty.DeadGoodN_m256A D Δ Γ k b → Ty.DeadGoodN_m256A D Δ Γ k a := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  have key : ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {a b : Ty}
      (h : SubtypeM D Δ Γ Α m a b),
      (fun Γ _ m a b _ => m = .regular → a.WellFormed D Δ →
        Ty.DeadGoodN_m256A D Δ Γ k b → Ty.DeadGoodN_m256A D Δ Γ k a) Γ Α m a b h := by
    refine @SubtypeM.recAll D Δ
      (fun Γ _ m a b _ => m = .regular → a.WellFormed D Δ →
        Ty.DeadGoodN_m256A D Δ Γ k b → Ty.DeadGoodN_m256A D Δ Γ k a)
      (fun _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget
      ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim
      ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight ?sharedMutLoanRight
      ?sharedResLoan ?sharedResLoanActivate ?covariant ?contravariant ?invariant ?fSubtype
      ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow
      ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse ?fVariants
    case refl =>
      intro Γ Α m v₀ τ he _ _ hG
      subst he
      exact hG
    case transRule =>
      intro Γ Α m v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hm hw hG
      exact ih₀ hm hw (ih₁ hm (h₀.wf_fwd hD hw) hG)
    case literalValue =>
      intro Γ Α m v₀ v₁ lit he₀ _ _ _ _
      subst he₀
      exact Ty.DeadGoodN_m256A.leaf (fun _ _ _ h => by cases h)
        (fun hp => by cases hp; exact ⟨rfl, rfl⟩)
    case mutBorrow =>
      intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge hp hc _ _ hm hw hG
      subst he₀ he₁ hm
      obtain ⟨hcl, hcur⟩ := Ty.DeadGoodN_m256A.mutBorrow_elim hG
      have hwc := (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
      refine Ty.DeadGoodN_m256A.mutBorrow_intro (fun b hρ hb => ?_)
        (fun k' hk' => ihk k' hk' hc hwc (hcur k' hk'))
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hρ
      subst hρ
      have hc' : Subtype D Δ Γ ∅ τ_c τ'_c :=
        hc.to_empty_alpha (fun x hx => hb.leDead (LftSet.le_of_mem_filterLe hx))
      exact Subtype.trans (Subtype.trans hc'
        (hcl β (LftVar.monadLift_eq_ofOpt β) (hb.leDead hge))) hp
    case shrBorrow =>
      intro Γ Α m v₀ v₁ α β τ τ' he₀
      intros
      subst he₀
      exact Ty.DeadGoodN_m256A.leaf (fun _ _ _ h => by cases h)
        (fun hp => by cases hp; exact ⟨rfl, rfl⟩)
    case mutLoan =>
      intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ ih hm hw hG
      subst he₀ he₁ hm
      exact Ty.DeadGoodN_m256A.mutLoan_intro
        (ih rfl (Ty.WellFormed.mutLoan_iff.mp hw).1 (Ty.DeadGoodN_m256A.mutLoan_elim hG))
    case shrLoan =>
      intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ ih hm hw hG
      subst he₀ he₁ hm
      exact Ty.DeadGoodN_m256A.shrLoan_intro
        (ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 (Ty.DeadGoodN_m256A.shrLoan_elim hG))
    case resBorrow =>
      intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ _ hβ hp hf _ _ hm hw hG
      subst he₀ he₁ hm
      obtain ⟨hcl, hcur⟩ :=
        Ty.DeadGoodN_m256A.mutBorrow_elim (Ty.DeadGoodN_m256A.resBorrow_elim hG)
      have hpw := (Ty.WellFormed.resBorrow_iff.mp hw).2.1
      refine Ty.DeadGoodN_m256A.resBorrow_intro (Ty.DeadGoodN_m256A.mutBorrow_intro
        (fun b hρ hb => ?_) (fun k' hk' => ihk k' hk' hp hpw (hcur k' hk')))
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hρ
      subst hρ
      have hp' : Subtype D Δ Γ ∅ τ_p τ'_p :=
        hp.to_empty_alpha (fun x hx => hb.leDead (LftSet.le_of_mem_filterLe hx))
      exact Subtype.trans (Subtype.trans hp'
        (hcl β' (LftVar.monadLift_eq_ofOpt β') (hb.leDead hβ))) hf
    case resBorrowActivate =>
      intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ _ _ hG
      subst he₀ he₁
      exact Ty.DeadGoodN_m256A.resBorrow_intro hG
    case resBorrowRight =>
      intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ hG
      subst he₀ he₁
      exact Ty.DeadGoodN_m256A.resBorrow_elim hG
    case resLoan =>
      intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ hc _ _ _ ihf hm hw hG
      subst he₀ he₁ hm
      obtain ⟨hcur, hfut⟩ := Ty.DeadGoodN_m256A.resLoan_elim hG
      obtain ⟨-, -, -, hwc, hwf, -, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      exact Ty.DeadGoodN_m256A.resLoan_intro (fun k' hk' => ihk k' hk' hc hwc (hcur k' hk'))
        (Ty.DeadGoodN_m256A.mutLoan_intro (ihf rfl hwf (Ty.DeadGoodN_m256A.mutLoan_elim hfut)))
    case resLoanActivate =>
      intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ hforg _ _ hw hG
      subst he₀ he₁
      obtain ⟨hpc, -, hwp, hwc, -, hcα, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
      have hgm := Forgettable.deadGood_m256A hD
        (Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, hcα⟩) hforg
      exact Ty.DeadGoodN_m256A.resLoan_intro
        (fun k' _ => (Ty.DeadGoodN_m256A.mutBorrow_elim (hgm (k' + 1))).2 k' (by omega)) hG
    case resLoanDeadRight =>
      intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ hG
      subst he₀ he₁
      exact (Ty.DeadGoodN_m256A.resLoan_elim hG).2
    case shrLoanSubsumed =>
      intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ _ ih hm hw hG
      subst he₀ he₁ hm
      exact Ty.DeadGoodN_m256A.shrLoan_intro (ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 hG)
    case box =>
      intro Γ Α m v₀ v₁ τ τ' he₀ he₁ hs _ hm hw hG
      subst he₀ he₁ hm
      exact Ty.DeadGoodN_m256A.box_intro fun k' hk' =>
        ihk k' hk' hs (Ty.WellFormed.box_iff.mp hw) (Ty.DeadGoodN_m256A.box_elim hG k' hk')
    case tuple =>
      intro Γ Α m v₀ v₁ τs τs' he₀ he₁ hlen hall _ hm hw hG
      subst he₀ he₁ hm
      refine Ty.DeadGoodN_m256A.tuple_intro fun i τ hget k' hk' => ?_
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ihk k' hk' (hall i hi) (Ty.WellFormed.tuple_iff.mp hw _ (List.getElem_mem hi))
        (Ty.DeadGoodN_m256A.tuple_elim hG i _ (List.getElem?_eq_getElem (by omega)) k' hk')
    case bot =>
      intro Γ Α m v₀ v₁ τ τ_b he₀ _ hf _ _ _ _ hw _
      subst he₀
      exact Forgettable.deadGood_m256A hD hw hf k
    case mutBorrowDeadRight =>
      intro Γ Α m v₀ v₁ α τ_0 τ_p τ_c he₀ _ _ _ hf _ _ _ _ hw _
      subst he₀
      exact Forgettable.deadGood_m256A hD hw hf k
    case shrBorrowDeadRight =>
      intro Γ Α m v₀ v₁ α τ_0 τ he₀ _ _ _ hf _ _ _ hw _
      subst he₀
      exact Forgettable.deadGood_m256A hD hw hf k
    case mutLoanDeadLeft =>
      intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hw hG
      subst he₀ he₁ hm
      exact Ty.DeadGoodN_m256A.mutLoan_intro (ih rfl (Ty.WellFormed.mutLoan_iff.mp hw).1 hG)
    case shrLoanDeadLeft =>
      intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hw hG
      subst he₀ he₁ hm
      exact Ty.DeadGoodN_m256A.shrLoan_intro (ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 hG)
    case mutLoanRightForget =>
      intro Γ Α m v₀ v₁ α τ τ' he₀ _ _ _ hf _ _ _ hw _
      subst he₀
      exact Forgettable.deadGood_m256A hD hw hf k
    case mutLoanRight =>
      intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hw hG
      subst he₀ he₁ hm
      exact ih rfl hw (Ty.DeadGoodN_m256A.mutLoan_elim hG)
    case shrLoanRight =>
      intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hw hG
      subst he₀ he₁ hm
      exact ih rfl hw (Ty.DeadGoodN_m256A.shrLoan_elim hG)
    case adt =>
      intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ _ hm hw hG
      subst he₀ he₁ hm
      have hw' := (SubtypeM.adtOld (Α := Α) rfl rfl hd hlenα hα hlenτ hτ).wf_fwd hD hw
      obtain ⟨⟨T_dw, hdw, -, hlenw⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hdw
      obtain ⟨-, hargs', -⟩ := Ty.WellFormed.adt_iff.mp hw'
      have hok : SubstWfOk D T_d Δ τs τs' :=
        ⟨hD, hlenw, hlenw.trans hlenτ, fun v hv => (hargs v hv).toL,
          fun v hv => (hargs' v hv).toL,
          List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
            simp only [List.getElem_map]
            exact (hτ j (by simpa using hj)).toShape,
          fun v hv => (hargs v hv).closed, fun v hv => (hargs' v hv).closed⟩
      have hG' := Ty.DeadGoodN_m256A.adt_elim hG
      refine Ty.DeadGoodN_m256A.adt_intro fun T_d' n γs i F hd' hlen hokγ hF k' hk' => ?_
      obtain rfl := hd.unique hd'
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hF
      have hsub := TypeDecl.fieldTypesExists_subtype (Α := ∅) (n := n) (γs := γs)
        (hD.consistent hd) (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) (hD.wfCall hd) hok
        hlenα hα hlenτ hτ hargs hargs' i hi
      exact ihk k' hk' hsub (TypeDecl.fieldTypesExists_wellFormed hD hd hw i hi)
        (hG' T_d n γs i _ hd hlen hokγ (List.getElem?_eq_getElem _) k' hk')
    case cons =>
      intro Γ Α m v₀ v₁ T n τs τs' υs υs' he₀ he₁ _ _ hlenυ hυ _ hm hw hG
      subst he₀ he₁ hm
      refine Ty.DeadGoodN_m256A.cons_intro fun i υ hget k' hk' => ?_
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ihk k' hk' (hυ i hi) ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
        (Ty.DeadGoodN_m256A.cons_elim hG i _ (List.getElem?_eq_getElem (by omega)) k' hk')
    case consAdt =>
      intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf he₀ he₁ hd _ _ _ _ hτf hlenυ hυ _ _ hex hm hw hG
      subst he₀ he₁ hm hτf
      have hG' := Ty.DeadGoodN_m256A.adt_elim hG
      refine Ty.DeadGoodN_m256A.cons_intro fun i υ hget k' hk' => ?_
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      have hF : (T_d.fieldTypesExists n αs' τs' [])[i]? =
          some ((T_d.fieldTypes n αs' τs')[i]'(by omega)) := by
        rw [TypeDecl.fieldTypes_of_ctorExists_nil hex]
        exact List.getElem?_eq_getElem _
      exact ihk k' hk' (hυ i hi) ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
        (hG' T_d n [] i _ hd (by simp [hex]) (by simp) hF k' hk')
    case adtStruct =>
      intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf he₀ he₁ hd _ hone _ _ hτf hlenυ hυ _ _ hex hm hw hG
      subst he₀ he₁ hm hτf
      refine Ty.DeadGoodN_m256A.adt_intro fun T_d' n γs i F hd' hlen hokγ hF k' hk' => ?_
      obtain rfl := hd.unique hd'
      cases n with
      | zero =>
          rw [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hF
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hF
          have hFw : ((T_d.fieldTypes 0 αs τs)[i]).WellFormed D Δ := by
            have h := TypeDecl.fieldTypesExists_wellFormed (n := 0) (γs := []) hD hd hw i
              (by rw [TypeDecl.fieldTypes_of_ctorExists_nil hex]; exact hi)
            simpa only [TypeDecl.fieldTypes_of_ctorExists_nil hex] using h
          exact ihk k' hk' (hυ i hi) hFw
            (Ty.DeadGoodN_m256A.cons_elim hG i _ (List.getElem?_eq_getElem (by omega)) k' hk')
      | succ n =>
          simp [TypeDecl.fieldTypesExists, TypeDecl.ctor,
            List.getElem?_eq_none (show T_d.constructors.length ≤ n + 1 by omega)] at hF
    case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀
      intros
      unfold Ty.replaceDead at hv₀
      obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
      exact Ty.DeadGoodN_m256A.leaf (fun _ _ _ h => by cases h)
        (fun hp => by cases hp; exact ⟨rfl, rfl⟩)
    case symbolicElim =>
      intro Γ Α m v₀ v₁ s τ_lit he₀
      intros
      subst he₀
      exact Ty.DeadGoodN_m256A.leaf (fun _ _ _ h => by cases h)
        (fun hp => by cases hp; exact ⟨rfl, rfl⟩)
    case symbolicSubtype =>
      intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀
      intros
      subst he₀
      exact Ty.DeadGoodN_m256A.leaf (fun _ _ _ h => by cases h)
        (fun hp => by cases hp; exact ⟨rfl, rfl⟩)
    case ifThenElse =>
      intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hm hw hG
      subst he₀ he₁ hm
      obtain ⟨g₀, g₁⟩ := Ty.DeadGoodN_m256A.ite_elim hG
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      exact Ty.DeadGoodN_m256A.ite_intro (ih₀ rfl hw₀ g₀) (ih₁ rfl hw₁ g₁)
    case variants =>
      intro Γ Α m v₀ v₁ T T_d τs τs' V V' σ he₀ he₁ _ _ _ _ _ _ hnone hlenυ hυ _ _ _ _ hm hw hG
      subst he₀ he₁ hm
      refine Ty.DeadGoodN_m256A.variants_intro fun n υs hn i υ hget k' hk' => ?_
      obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp (hnone n (by simp [hn]))
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      have hl := hlenυ n υs υs' ⟨hn, hn'⟩
      exact ihk k' hk' (hυ n υs υs' ⟨hn, hn'⟩ i hi (hl ▸ hi))
        ((Ty.WellFormed.variants_inv hw).2 n υs hn i hi)
        (Ty.DeadGoodN_m256A.variants_elim hG n υs' hn' i _
          (List.getElem?_eq_getElem (hl ▸ hi)) k' hk')
    case consVariants =>
      intro Γ Α m v₀ v₁ T T_d n τs υs V he₀ he₁ _ _ hn _ hm _ hG
      subst he₀ he₁ hm
      exact Ty.DeadGoodN_m256A.cons_intro fun i υ hget k' hk' =>
        Ty.DeadGoodN_m256A.variants_elim hG n υs hn i υ hget k' hk'
    case variantsCons =>
      intro Γ Α m v₀ v₁ T T_d n τs τs' υs υs' V he₀ he₁ _ _ _ _ hn hnone hlenυ hυ _ hm hw hG
      subst he₀ he₁ hm
      refine Ty.DeadGoodN_m256A.variants_intro fun n' υs₀ hn' i υ hget k' hk' => ?_
      obtain ⟨-, rfl⟩ := Variants.eq_of_lookup_singleton hn hnone hn'
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ihk k' hk' (hυ i hi) ((Ty.WellFormed.variants_inv hw).2 n _ hn i hi)
        (Ty.DeadGoodN_m256A.cons_elim hG i _ (List.getElem?_eq_getElem (by omega)) k' hk')
    case variantsAdt =>
      intro Γ Α m v₀ v₁ T T_d αs' τs τs' V σ he₀ he₁ hd _ _ _ _ _ hex hσ hlen hυ _ hm hw hG
      subst he₀ he₁ hm hσ
      have hG' := Ty.DeadGoodN_m256A.adt_elim hG
      refine Ty.DeadGoodN_m256A.variants_intro fun n υs hn i υ hget k' hk' => ?_
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      have hi' : i < (T_d.ctor n).fields.length := hlen n υs hn ▸ hi
      have hif : i < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hi'
      have hF : (T_d.fieldTypesExists n αs' τs' [])[i]? =
          some (Ty.subst (T_d.substParams αs' τs') (T_d.ctor n).fields[i]) := by
        rw [TypeDecl.fieldTypes_of_ctorExists_nil (hex n υs hn), List.getElem?_eq_getElem hif,
          TypeDecl.getElem_fieldTypes hif hi']
      exact ihk k' hk' (hυ n υs hn i hi hi') ((Ty.WellFormed.variants_inv hw).2 n υs hn i hi)
        (hG' T_d n [] i _ hd (by simp [hex n υs hn]) (by simp) hF k' hk')
    case sharedShrLoanLeft =>
      intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedBot =>
      intro _ _ m _ _ _ _ hsh _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedMutBorrowDeadRight =>
      intro _ _ m _ _ _ _ _ _ hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedShrBorrowDeadRight =>
      intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedMutLoanRight =>
      intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedResLoan =>
      intro _ _ m _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case sharedResLoanActivate =>
      intro _ _ m _ _ _ _ _ _ _ hsh _ _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
    case covariant => intros; trivial
    case contravariant => intros; trivial
    case invariant => intros; trivial
    case fSubtype => intros; trivial
    case fVar => intros; trivial
    case fBox => intros; trivial
    case fTuple => intros; trivial
    case fLit => intros; trivial
    case fMutBorrow => intros; trivial
    case fShrBorrow => intros; trivial
    case fMutLoan => intros; trivial
    case fShrLoan => intros; trivial
    case fResBorrow => intros; trivial
    case fResLoan => intros; trivial
    case fAdt => intros; trivial
    case fCons => intros; trivial
    case fStruct => intros; trivial
    case fBot => intros; trivial
    case fFnPtr => intros; trivial
    case fSymbolic => intros; trivial
    case fIfThenElse => intros; trivial
    case fVariants => intros; trivial
  intro Γ Α a b h hw hG
  exact key h rfl hw hG

/-- (GD) at every length. -/
theorem Ty.DeadGood_m256A.down {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Α : LftSet} {a b : Ty} (h : Subtype D Δ Γ Α a b) (hw : a.WellFormed D Δ)
    (hG : Ty.DeadGood_m256A D Δ Γ b) : Ty.DeadGood_m256A D Δ Γ a :=
  fun k => Ty.DeadGoodN_m256A.down hD k h hw (hG k)

/-! ### Declared field types: the dead borrows of an instance lie in forget-marked arguments -/

/-- **A path of a declared type is a path of its instantiation** (any side condition upstream, none
    downstream): the instantiation commutes with every step, an ADT step through
    `TypeDecl.fieldTypesExists_substDecl` (the existentials instantiated as the other lifetimes). -/
theorem Ty.GPath_m256A.substDecl {D : DeclCtx} (hD : D.WellFormed) {ok : Option Lifetime → Prop}
    {U : TypeDecl} {Lv : List (Option Lifetime)} {τs : List Ty} {Δ' : TyVarCtx} :
    ∀ {s : Ty} {P : PathElems} {u : Ty}, Ty.GPath_m256A D ok s P u → s.WellFormed D Δ' →
      Ty.GPath_m256A D (fun _ => True) (s.substDecl U (Lv.map LftVar.ofOpt) τs) P
        (u.substDecl U (Lv.map LftVar.ofOpt) τs) := by
  intro s P u h
  induction h with
  | nil => exact fun _ => .nil
  | box _ ih =>
      intro hw
      simp only [Ty.substDecl]
      exact .box (ih (Ty.WellFormed.box_iff.mp hw))
  | tuple hget _ ih =>
      intro hw
      simp only [Ty.substDecl]
      refine .tuple (by rw [List.getElem?_map, hget]; rfl) (ih ?_)
      exact Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget)
  | cons hget _ ih =>
      intro hw
      simp only [Ty.substDecl]
      refine .cons (by rw [List.getElem?_map, hget]; rfl) (ih ?_)
      exact (Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget)
  | mutBorrow _ ih =>
      intro hw
      simp only [Ty.substDecl]
      exact .mutBorrow (ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1)
  | mutLoan _ ih =>
      intro hw
      simp only [Ty.substDecl]
      exact .mutLoan (ih (Ty.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoan _ ih =>
      intro hw
      simp only [Ty.substDecl]
      exact .shrLoan (ih (Ty.WellFormed.shrLoan_iff.mp hw).1)
  | resLoan _ ih =>
      intro hw
      obtain ⟨-, -, -, -, hfw, -, hβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
      have h' := ih (Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, hβ⟩)
      simp only [Ty.substDecl] at h' ⊢
      exact .resLoan h'
  | resLoanCur _ ih =>
      intro hw
      simp only [Ty.substDecl]
      exact .resLoanCur (ih (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1)
  | resBorrow _ ih =>
      intro hw
      obtain ⟨hc, hpw, hfw, -, hβ⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      have h' := ih (Ty.WellFormed.mutBorrow_iff.mpr ⟨Compat.symm hc, hfw, hpw, hβ⟩)
      simp only [Ty.substDecl] at h' ⊢
      exact .resBorrow h'
  | ite0 _ ih =>
      intro hw
      simp only [Ty.substDecl]
      exact .ite0 (ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.1)
  | ite1 _ ih =>
      intro hw
      simp only [Ty.substDecl]
      exact .ite1 (ih (Ty.WellFormed.ifThenElse_iff.mp hw).2.2)
  | @adt T T_d n k αs τs' γs F u P hd hlen _ hF _ ih =>
      intro hw
      have hk : k < (T_d.fieldTypesExists n αs τs' γs).length :=
        (List.getElem?_eq_some_iff.mp hF).1
      have hFw : F.WellFormed D Δ' := by
        rw [← (List.getElem?_eq_some_iff.mp hF).2]
        exact TypeDecl.fieldTypesExists_wellFormed hD hd hw k hk
      obtain ⟨⟨T_dw, hdw, -, hlenw⟩, -, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hdw
      have hcomp := TypeDecl.fieldTypesExists_substDecl (T_d := U) (αs := Lv) (τs := τs)
        (n := n) (βs := αs) (υs := τs') (γs := γs) hD hd (le_of_eq hlenw)
      simp only [Ty.substDecl]
      rw [TypeDecl.map_substLftVar_ofOpt]
      refine .adt (γs := γs.map fun b => b.bind (U.lftArg Lv)) hd (by simpa using hlen)
        (fun _ _ => trivial) ?_ (ih hFw)
      rw [← hcomp, List.getElem?_map, hF]
      rfl
  | @variants T τs' V m k υs υ u P hl hget _ ih =>
      intro hw
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      rw [Ty.substDecl_variants]
      exact .variants (m := m) (Variants.lookup_map_optMap_eq_some.mpr ⟨υs, hl, rfl⟩)
        (by rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl)
        (ih ((Ty.WellFormed.variants_inv hw).2 m υs hl k hk))

/-- The binders of a declaration name a value of a long enough argument list. -/
theorem TypeDecl.lftArg_mem_m256A {U : TypeDecl} {Lv : List (Option Lifetime)} {x : Lifetime}
    (hx : x ∈ U.boundLifetimes) (hlen : U.lifetimes.length ≤ Lv.length) : U.lftArg Lv x ∈ Lv := by
  simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  have hsome : (U.lifetimes.findIdx? (fun c => c.name = b.name)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨b, hb, by simp⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  have hilt : i < U.lifetimes.length := (List.findIdx?_eq_some_iff_getElem.mp hi).1
  simp only [TypeDecl.lftArg, hi, List.getElem?_eq_getElem (show i < Lv.length by omega),
    Option.getD_some]
  exact List.getElem_mem _

/-- The binders of a constructor: the lifetimes of the declaration, then its existentials. -/
theorem TypeDecl.mem_ctorBinders_bound_m256A {T_d : TypeDecl} {n : Nat} {x : Lifetime}
    (hx : x ∈ T_d.boundLifetimes ∪ (T_d.ctor n).exists.toFinset) :
    x ∈ (T_d.ctorBinders n).boundLifetimes := by
  simp only [TypeDecl.ctorBinders, TypeDecl.boundLifetimes, List.map_append, List.map_map,
    List.toFinset_append, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact .inl hx
  · right
    simpa [Function.comp_def, TypeDecl.ctorExists] using hx

/-- The facts on a declared field read off a well-formed declaration. -/
theorem TypeDecl.fieldFacts_m256A {D : DeclCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {n k : Nat} {αs : List (Option Lifetime)} {τs : List Ty}
    {γs : List (Option Lifetime)} {F : Ty} (hF : (T_d.fieldTypesExists n αs τs γs)[k]? = some F) :
    ∃ (hcons : T_d.Consistent) (f : Ty),
      F = f.substDecl (T_d.ctorBinders n)
        ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt) τs ∧
      f.WellFormed D T_d.tyVarCtx ∧ ForgetHead D T_d.tyVarCtx (T_d.ctorLftCtx n hcons) false ∅ f ∧
      f.noEmptyLifetime ∧ (∀ x ∈ f.lifetimes, x ∈ (T_d.ctorBinders n).boundLifetimes) ∧
      (∃ i : Nat, (T_d.ctor n).types[i]? = some f) := by
  have hF' := hF
  rw [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hF'
  obtain ⟨f, hf, hfτ⟩ := Option.map_eq_some_iff.mp hF'
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp [TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      Constructor.types] at hf
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hfmem : f ∈ (T_d.ctor n).types := List.mem_of_getElem? hf
  have hcons := (hD.typeDecl hd).1
  have hfw : f.WellFormed D T_d.tyVarCtx := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfmem
    exact (hD.wellFormedCtors hd).types hctor i hi
  have hdecl : Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hcons) ∅ false f :=
    (hD.typeDecl hd).2.2.2.2.2.1.types hn hfmem
  exact ⟨hcons, f, hfτ.symm, hfw, hdecl.forgetHead hD hfw, hcons.2.2.1 _ hctor f hfmem,
    fun x hx => TypeDecl.mem_ctorBinders_bound_m256A ((hcons.1 _ hctor f hfmem).1 hx), _, hf⟩

/-- A forget-marked type variable of a declaration is a forget-selected parameter. -/
theorem TypeDecl.tyVarForget_m256A {T_d : TypeDecl} {a : String}
    (h : TyVarForget T_d.tyVarCtx a) :
    ∃ j, ∃ hj : j < T_d.typeVars.length, T_d.varIsForget j = true ∧ a = (T_d.typeVars[j]).name := by
  have h' := h
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at h'
  obtain ⟨j, hj, hvj, heq⟩ := h'
  simp only [TyVarConstraint.mk.injEq, and_true] at heq
  exact ⟨j, hj, hvj, heq⟩

/-! ### Inverting an instantiation, head by head -/

section SubstDeclInv

variable {U : TypeDecl} {L : List (Option LftVar)} {τs : List Ty}

theorem substDecl_eq_box_m256A {f τ : Ty} (hv : ∀ a, f ≠ .var a)
    (h : f.substDecl U L τs = .box τ) : ∃ g, f = .box g ∧ g.substDecl U L τs = τ := by
  cases f with
  | box g =>
      simp only [Ty.substDecl, Ty.box.injEq] at h
      exact ⟨g, rfl, h⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

theorem substDecl_eq_tuple_m256A {f : Ty} {us : List Ty} (hv : ∀ a, f ≠ .var a)
    (h : f.substDecl U L τs = .tuple us) :
    ∃ gs, f = .tuple gs ∧ gs.map (Ty.substDecl U L τs) = us := by
  cases f with
  | tuple gs =>
      simp only [Ty.substDecl, Ty.tuple.injEq] at h
      exact ⟨gs, rfl, h⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

theorem substDecl_eq_cons_m256A {f : Ty} {T : String} {n : Nat} {ts us : List Ty}
    (hv : ∀ a, f ≠ .var a) (h : f.substDecl U L τs = .cons T n ts us) :
    ∃ gs ws, f = .cons T n gs ws ∧ ws.map (Ty.substDecl U L τs) = us := by
  cases f with
  | cons T' m gs ws =>
      simp only [Ty.substDecl, Ty.cons.injEq] at h
      obtain ⟨rfl, rfl, -, h⟩ := h
      exact ⟨gs, ws, rfl, h⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

/-- Round m638B. -/
theorem substDecl_eq_variants_m256A {f : Ty} {T : String} {ts : List Ty}
    {V : List (Option (List Ty))} (hv : ∀ a, f ≠ .var a)
    (h : f.substDecl U L τs = .variants T ts V) :
    ∃ gs gV, f = .variants T gs gV ∧
      gV.map (Option.map (List.map (Ty.substDecl U L τs))) = V := by
  cases f with
  | variants T' gs gV =>
      rw [Ty.substDecl_variants] at h
      simp only [Ty.variants.injEq] at h
      obtain ⟨rfl, -, h⟩ := h
      exact ⟨gs, gV, rfl, h⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

theorem substDecl_eq_mutBorrow_m256A {f : Ty} {β : Option LftVar} {p c : Ty}
    (hv : ∀ a, f ≠ .var a) (h : f.substDecl U L τs = .mutBorrow β p c) :
    ∃ β_d p_d c_d, f = .mutBorrow β_d p_d c_d ∧ U.substLftVar L β_d = β ∧
      p_d.substDecl U L τs = p ∧ c_d.substDecl U L τs = c := by
  cases f with
  | mutBorrow β_d p_d c_d =>
      simp only [Ty.substDecl, Ty.mutBorrow.injEq] at h
      exact ⟨β_d, p_d, c_d, rfl, h.1, h.2.1, h.2.2⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

theorem substDecl_eq_mutLoan_m256A {f : Ty} {β : Option LftVar} {t : Ty}
    (hv : ∀ a, f ≠ .var a) (h : f.substDecl U L τs = .mutLoan β t) :
    ∃ β_d t_d, f = .mutLoan β_d t_d ∧ t_d.substDecl U L τs = t := by
  cases f with
  | mutLoan β_d t_d =>
      simp only [Ty.substDecl, Ty.mutLoan.injEq] at h
      exact ⟨β_d, t_d, rfl, h.2⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

theorem substDecl_eq_shrLoan_m256A {f : Ty} {β : Option LftVar} {t : Ty}
    (hv : ∀ a, f ≠ .var a) (h : f.substDecl U L τs = .shrLoan β t) :
    ∃ β_d t_d, f = .shrLoan β_d t_d ∧ t_d.substDecl U L τs = t := by
  cases f with
  | shrLoan β_d t_d =>
      simp only [Ty.substDecl, Ty.shrLoan.injEq] at h
      exact ⟨β_d, t_d, rfl, h.2⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

theorem substDecl_eq_resLoan_m256A {f : Ty} {α β : Option LftVar} {p c t : Ty}
    (hv : ∀ a, f ≠ .var a) (h : f.substDecl U L τs = .resLoan α p c β t) :
    ∃ α_d p_d c_d β_d t_d, f = .resLoan α_d p_d c_d β_d t_d ∧ c_d.substDecl U L τs = c ∧
      (Ty.mutLoan β_d t_d).substDecl U L τs = .mutLoan β t := by
  cases f with
  | resLoan α_d p_d c_d β_d t_d =>
      simp only [Ty.substDecl, Ty.resLoan.injEq] at h
      obtain ⟨-, -, hc, hβ, ht⟩ := h
      refine ⟨α_d, p_d, c_d, β_d, t_d, rfl, hc, ?_⟩
      simp only [Ty.substDecl, hβ, ht]
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

theorem substDecl_eq_resBorrow_m256A {f : Ty} {α β : Option LftVar} {p t : Ty}
    (hv : ∀ a, f ≠ .var a) (h : f.substDecl U L τs = .resBorrow α p β t) :
    ∃ α_d p_d β_d t_d, f = .resBorrow α_d p_d β_d t_d ∧
      (Ty.mutBorrow β_d t_d p_d).substDecl U L τs = .mutBorrow β t p := by
  cases f with
  | resBorrow α_d p_d β_d t_d =>
      simp only [Ty.substDecl, Ty.resBorrow.injEq] at h
      obtain ⟨-, hp, hβ, ht⟩ := h
      refine ⟨α_d, p_d, β_d, t_d, rfl, ?_⟩
      simp only [Ty.substDecl, hβ, ht, hp]
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

theorem substDecl_eq_ite_m256A {f : Ty} {s : SymbolicId} {t₀ t₁ : Ty}
    (hv : ∀ a, f ≠ .var a) (h : f.substDecl U L τs = .ifThenElse s t₀ t₁) :
    ∃ g₀ g₁, f = .ifThenElse s g₀ g₁ ∧ g₀.substDecl U L τs = t₀ ∧ g₁.substDecl U L τs = t₁ := by
  cases f with
  | ifThenElse s' g₀ g₁ =>
      simp only [Ty.substDecl, Ty.ifThenElse.injEq] at h
      obtain ⟨rfl, h₀, h₁⟩ := h
      exact ⟨g₀, g₁, rfl, h₀, h₁⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

theorem substDecl_eq_adt_m256A {f : Ty} {T : String} {Ls : List (Option LftVar)} {ts : List Ty}
    (hv : ∀ a, f ≠ .var a) (h : f.substDecl U L τs = .adt T Ls ts) :
    ∃ Ld gs, f = .adt T Ld gs ∧ Ld.map (U.substLftVar L) = Ls ∧
      gs.map (Ty.substDecl U L τs) = ts := by
  cases f with
  | adt T' Ld gs =>
      simp only [Ty.substDecl, Ty.adt.injEq] at h
      obtain ⟨rfl, hL, hg⟩ := h
      exact ⟨Ld, gs, rfl, hL, hg⟩
  | var a => exact absurd rfl (hv a)
  | _ => simp [Ty.substDecl] at h

end SubstDeclInv

/-- The member of an instantiated list at an index is the instantiation of a member. -/
theorem getElem?_map_substDecl_m256A {U : TypeDecl} {L : List (Option LftVar)} {τs : List Ty}
    {gs : List Ty} {i : Nat} {t : Ty} (h : (gs.map (Ty.substDecl U L τs))[i]? = some t) :
    ∃ g, gs[i]? = some g ∧ g.substDecl U L τs = t := by
  rw [List.getElem?_map] at h
  exact Option.map_eq_some_iff.mp h

/-- The variable case of the declared-field descent. -/
theorem declDescent_var_m256A {D : DeclCtx} {ok : Option Lifetime → Prop} {Δ_d : TyVarCtx}
    {Γ_d : LftCtx} {ins : Bool} {Α : LftSet} {U : TypeDecl} {Lv : List (Option LftVar)}
    {τs : List Ty} {a : String} {t : Ty} {P : PathElems} {u : Ty}
    (hsf : ForgetHead D Δ_d Γ_d ins Α (.var a)) (ht : (Ty.var a).substDecl U Lv τs = t)
    (hp : Ty.GPath_m256A D ok t P u) :
    ∃ a', TyVarForget Δ_d a' ∧ (∃ P₁, Ty.GPath_m256A D (fun _ => True) (.var a) P₁ (.var a')) ∧
      ∃ P₂ : PathElems, P₂.length ≤ P.length ∧
        Ty.GPath_m256A D ok ((U.tyArg τs a').getD (.var a')) P₂ u := by
  simp only [Ty.substDecl] at ht
  subst ht
  simp only [ForgetHead] at hsf
  exact ⟨a, hsf, ⟨[], .nil⟩, P, le_rfl, hp⟩

/-- **The declared-field descent** (round m256A; piece (ii) of `reports/bc3-wA-m254.md` cp. 3). Let `s`
    be a type of a declaration (its type variables those of `Δ_d`), forgettable there (read as
    `ForgetHead`), with no empty lifetime and every lifetime a binder of `U`, and instantiate it at
    `U`'s binders with non-dead lifetimes `Lv`. A path of the instance whose ADT steps take non-dead
    existentials and that ends at a mutable-borrow type with a DEAD region passes through a
    FORGET-MARKED type variable `a` of `s`: the dead type lies along a path of the argument of `a`.
    A declared region is a binder, hence non-dead, so the dead borrow is no node of the declaration
    itself; an ADT node of the declaration is entered at the nested declaration's own field (its
    forgettability, `TypeDecl.WfForgettable`), which reaches a forget-marked variable of the nested
    declaration, whose argument is again a type of `s`'s declaration, forgettable there because the
    nested field instance is (`ForgetHead` of an ADT type) and forgettability descends
    (`BC.ForgetHead.gpath_m256A`). Strong induction on the path length. -/
theorem Ty.declDescent_m256A {D : DeclCtx} (hD : D.WellFormed) {Θ : LftCtx} :
    ∀ (k : Nat) {t : Ty} {P : PathElems} {u : Ty},
      Ty.GPath_m256A D (fun g => ¬ LftDead Θ g) t P u → P.length ≤ k →
      ∀ {b : Option Lifetime} {p c : Ty}, u = .mutBorrow (LftVar.ofOpt b) p c → LftDead Θ b →
      ∀ {Δ_d : TyVarCtx} {Γ_d : LftCtx} {ins : Bool} {Α : LftSet} {U : TypeDecl}
        {Lv : List (Option Lifetime)} {τs : List Ty} {s : Ty},
        s.substDecl U (Lv.map LftVar.ofOpt) τs = t → s.WellFormed D Δ_d →
        ForgetHead D Δ_d Γ_d ins Α s → s.noEmptyLifetime →
        (∀ x ∈ s.lifetimes, x ∈ U.boundLifetimes) → (∀ g ∈ Lv, ¬ LftDead Θ g) →
        U.lifetimes.length ≤ Lv.length →
        ∃ a, TyVarForget Δ_d a ∧ (∃ P₁, Ty.GPath_m256A D (fun _ => True) s P₁ (.var a)) ∧
          ∃ P₂ : PathElems, P₂.length ≤ P.length ∧
            Ty.GPath_m256A D (fun g => ¬ LftDead Θ g) ((U.tyArg τs a).getD (.var a)) P₂ u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro t P u hp
  induction hp with
  | @nil τ =>
      intro _ b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht .nil
      have hv' : ∀ a, s ≠ .var a := fun a h => hv ⟨a, h⟩
      subst hu
      obtain ⟨β_d, p_d, c_d, rfl, hβ, -, -⟩ := substDecl_eq_mutBorrow_m256A hv' ht
      obtain ⟨-, -, -, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hsw
      simp only [Ty.noEmptyLifetime] at hne
      rw [LftVar.eq_ofOpt_m256A hcl] at hβ hne hbnd
      obtain ⟨x, hx⟩ : ∃ x, LftVar.toFree? β_d = some x := by
        cases h : LftVar.toFree? β_d with
        | none => exact absurd (by rw [h]; rfl) hne.1
        | some x => exact ⟨x, rfl⟩
      rw [hx, TypeDecl.substLftVar_ofOpt, LftVar.ofOpt_inj] at hβ
      have hxm : x ∈ U.boundLifetimes := by
        rw [hx] at hbnd
        refine hbnd x ?_
        simp only [Ty.lifetimes, Finset.mem_union]
        left; left
        simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?]
      have hmem := TypeDecl.lftArg_mem_m256A (Lv := Lv) hxm hLl
      simp only [Option.bind_some] at hβ
      exact absurd (hβ ▸ hb) (hLv _ hmem)
  | @box τ' u' P' hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.box hp')
      obtain ⟨g, rfl, hg⟩ := substDecl_eq_box_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      have hgw := Ty.WellFormed.box_iff.mp hsw
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hb hg hgw
        (hsf.forgetHead hD hgw) hne (fun x hx => hbnd x (by simpa [Ty.lifetimes] using hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .box hP₁⟩, P₂, by simp only [List.length_cons]; omega, hp₂⟩
  | @tuple ts i τ' u' P' hget hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.tuple hget hp')
      obtain ⟨gs, rfl, hgs⟩ := substDecl_eq_tuple_m256A (fun a h => hv ⟨a, h⟩) ht
      rw [← hgs] at hget
      obtain ⟨g, hgget, hg⟩ := getElem?_map_substDecl_m256A hget
      have hgm := List.mem_of_getElem? hgget
      simp only [ForgetHead] at hsf
      have hgw := Ty.WellFormed.tuple_iff.mp hsw g hgm
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hb hg hgw
        ((hsf g hgm).forgetHead hD hgw) (hne g hgm)
        (fun x hx => hbnd x (by
          simp only [Ty.lifetimes]
          exact Tys.mem_foldl_lifetimes hgm hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .tuple hgget hP₁⟩, P₂, by simp only [List.length_cons]; omega, hp₂⟩
  | @cons T n ts us i υ u' P' hget hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.cons hget hp')
      obtain ⟨gs, ws, rfl, hws⟩ := substDecl_eq_cons_m256A (fun a h => hv ⟨a, h⟩) ht
      rw [← hws] at hget
      obtain ⟨g, hgget, hg⟩ := getElem?_map_substDecl_m256A hget
      have hgm := List.mem_of_getElem? hgget
      simp only [ForgetHead] at hsf
      have hgw := (Ty.WellFormed.cons_iff.mp hsw).2.2 g hgm
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hb hg hgw
        ((hsf g hgm).forgetHead hD hgw) (hne.2 g hgm)
        (fun x hx => hbnd x (by
          simp only [Ty.lifetimes]
          exact Tys.mem_foldl_lifetimes hgm hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .cons hgget hP₁⟩, P₂, by simp only [List.length_cons]; omega, hp₂⟩
  | @variants T τs₀ V m i υs υ u' P' hlk hget hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.variants hlk hget hp')
      obtain ⟨gs, gV, rfl, hgV⟩ := substDecl_eq_variants_m256A (fun a h => hv ⟨a, h⟩) ht
      subst hgV
      obtain ⟨gυs, hgl, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hlk
      obtain ⟨g, hgget, hg⟩ := getElem?_map_substDecl_m256A hget
      have hgm := List.mem_of_getElem? hgget
      have hmV := Variants.lookup_mem hgl
      simp only [ForgetHead] at hsf
      have hgw : g.WellFormed D Δ_d := by
        obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hgget
        exact (Ty.WellFormed.variants_inv hsw).2 _ _ hgl _ hk
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hb hg hgw
        ((hsf gυs hmV g hgm).forgetHead hD hgw) (hne.2 gυs hmV g hgm)
        (fun x hx => hbnd x (Ty.mem_lifetimes_variants.mpr ⟨gυs, hmV, g, hgm, hx⟩)) hLv hLl
      exact ⟨a, hfa, ⟨_, .variants hgl hgget hP₁⟩, P₂, by simp only [List.length_cons]; omega,
        hp₂⟩
  | @mutBorrow ρ τ_p τ_c u' P' hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.mutBorrow hp')
      obtain ⟨β_d, p_d, c_d, rfl, -, -, hc⟩ := substDecl_eq_mutBorrow_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      have hcw := (Ty.WellFormed.mutBorrow_iff.mp hsw).2.2.1
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hb hc hcw
        (hsf.2.forgetHead hD hcw) hne.2.2
        (fun x hx => hbnd x (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .mutBorrow hP₁⟩, P₂, by simp only [List.length_cons]; omega, hp₂⟩
  | @mutLoan ρ τ' u' P' hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.mutLoan hp')
      obtain ⟨β_d, t_d, rfl, htd⟩ := substDecl_eq_mutLoan_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih hl hu hb htd
        (Ty.WellFormed.mutLoan_iff.mp hsw).1 hsf.2.2 hne.2
        (fun x hx => hbnd x (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .mutLoan hP₁⟩, P₂, hl₂, hp₂⟩
  | @shrLoan ρ τ' u' P' hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.shrLoan hp')
      obtain ⟨β_d, t_d, rfl, htd⟩ := substDecl_eq_shrLoan_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih hl hu hb htd
        (Ty.WellFormed.shrLoan_iff.mp hsw).1 hsf.2.2 hne.2
        (fun x hx => hbnd x (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .shrLoan hP₁⟩, P₂, hl₂, hp₂⟩
  | @resLoan α β τ_p τ_c τ_f u' P' hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.resLoan hp')
      obtain ⟨α_d, p_d, c_d, β_d, t_d, rfl, -, hml⟩ :=
        substDecl_eq_resLoan_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      obtain ⟨-, -, -, -, hfw, -, hβc⟩ := Ty.WellFormed.resLoan_iff.mp hsw
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih hl hu hb hml
        (Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, hβc⟩) (by simp only [ForgetHead]; exact hsf.2)
        (by simp only [Ty.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2.2⟩)
        (fun x hx => hbnd x (by
          simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
          rcases hx with hx | hx
          · exact .inl (.inr hx)
          · exact .inr hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .resLoan hP₁⟩, P₂, hl₂, hp₂⟩
  | @resLoanCur α β τ_p τ_c τ_f u' P' hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.resLoanCur hp')
      obtain ⟨α_d, p_d, c_d, β_d, t_d, rfl, hc, -⟩ :=
        substDecl_eq_resLoan_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      have hcw := (Ty.WellFormed.resLoan_iff.mp hsw).2.2.2.1
      simp only [Ty.noEmptyLifetime] at hne
      simp only [List.length_cons] at hl
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (by omega) hu hb hc hcw
        (hsf.1.2.forgetHead hD hcw) hne.2.2.2.1
        (fun x hx => hbnd x (by
          simp only [Ty.lifetimes, Finset.mem_union]
          exact .inl (.inl (.inr hx)))) hLv hLl
      exact ⟨a, hfa, ⟨_, .resLoanCur hP₁⟩, P₂, by simp only [List.length_cons]; omega, hp₂⟩
  | @resBorrow α β τ_p τ_f u' P' hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.resBorrow hp')
      obtain ⟨α_d, p_d, β_d, t_d, rfl, hmb⟩ :=
        substDecl_eq_resBorrow_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      obtain ⟨hcpt, hpw, hfw, -, hβc⟩ := Ty.WellFormed.resBorrow_iff.mp hsw
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih (ins := ins) hl hu hb hmb
        (Ty.WellFormed.mutBorrow_iff.mpr ⟨Compat.symm hcpt, hfw, hpw, hβc⟩)
        (by simp only [ForgetHead]; exact hsf)
        (by simp only [Ty.noEmptyLifetime]; exact ⟨hne.2.1, hne.2.2.2, hne.2.2.1⟩)
        (fun x hx => hbnd x (by
          simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
          rcases hx with (hx | hx) | hx
          · exact .inl (.inr hx)
          · exact .inr hx
          · exact .inl (.inl (.inr hx)))) hLv hLl
      exact ⟨a, hfa, ⟨_, .resBorrow hP₁⟩, P₂, hl₂, hp₂⟩
  | @ite0 sy τ₀ τ₁ u' P' hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.ite0 hp')
      obtain ⟨g₀, g₁, rfl, h₀, -⟩ := substDecl_eq_ite_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      have hw₀ := (Ty.WellFormed.ifThenElse_iff.mp hsw).2.1
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih hl hu hb h₀ hw₀
        (hsf.1.forgetHead hD hw₀) hne.1
        (fun x hx => hbnd x (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inl hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .ite0 hP₁⟩, P₂, hl₂, hp₂⟩
  | @ite1 sy τ₀ τ₁ u' P' hp' ih =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.ite1 hp')
      obtain ⟨g₀, g₁, rfl, -, h₁⟩ := substDecl_eq_ite_m256A (fun a h => hv ⟨a, h⟩) ht
      simp only [ForgetHead] at hsf
      have hw₁ := (Ty.WellFormed.ifThenElse_iff.mp hsw).2.2
      simp only [Ty.noEmptyLifetime] at hne
      obtain ⟨a, hfa, ⟨P₁, hP₁⟩, P₂, hl₂, hp₂⟩ := ih hl hu hb h₁ hw₁
        (hsf.2.forgetHead hD hw₁) hne.2
        (fun x hx => hbnd x (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hx)) hLv hLl
      exact ⟨a, hfa, ⟨_, .ite1 hP₁⟩, P₂, hl₂, hp₂⟩
  | @adt T' T_d' n' k' αs' τs' γs' F' u' P' hd' hlen' hok' hF' hp' _ =>
      intro hl b p c hu hb Δ_d Γ_d ins Α U Lv τs s ht hsw hsf hne hbnd hLv hLl
      by_cases hv : ∃ a, s = .var a
      · obtain ⟨a, rfl⟩ := hv
        exact declDescent_var_m256A hsf ht (.adt hd' hlen' hok' hF' hp')
      obtain ⟨Ld, gs, rfl, hLd, hgs⟩ := substDecl_eq_adt_m256A (fun a h => hv ⟨a, h⟩) ht
      obtain ⟨⟨T_dw, hdw, hlα, hlτ⟩, hargs, hclosed⟩ := Ty.WellFormed.adt_iff.mp hsw
      obtain rfl := hd'.unique hdw
      have hLdo : Ld = (Ld.map LftVar.toFree?).map LftVar.ofOpt :=
        (LftVar.map_ofOpt_toFree?_of_closed hclosed).symm
      set αs_d := Ld.map LftVar.toFree? with hαs_d
      rw [hLdo, TypeDecl.map_substLftVar_ofOpt, LftVar.map_ofOpt_inj] at hLd
      subst hLd hgs
      simp only [Ty.noEmptyLifetime] at hne
      -- the lifetime arguments of the nested node are not dead
      have hαnd : ∀ α ∈ αs_d.map (fun b => b.bind (U.lftArg Lv)), ¬ LftDead Θ α := by
        intro α hα
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hα
        obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hx
        have hℓne := hne.1 ℓ hℓ
        rw [LftVar.eq_ofOpt_m256A (hclosed ℓ hℓ)] at hℓne
        obtain ⟨y, hy⟩ : ∃ y, LftVar.toFree? ℓ = some y := by
          cases h : LftVar.toFree? ℓ with
          | none => exact absurd (by rw [h]; rfl) hℓne
          | some y => exact ⟨y, rfl⟩
        rw [hy, Option.bind_some]
        refine hLv _ (TypeDecl.lftArg_mem_m256A (hbnd y ?_) hLl)
        simp only [Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        exact .inl ⟨ℓ, hℓ, by simp [hy]⟩
      obtain ⟨hcons', f', hFf, hfw, hffh, hfne, hfbnd, i_f, hif⟩ := TypeDecl.fieldFacts_m256A hD hd' hF'
      have hlenαs : (αs_d.map (fun b => b.bind (U.lftArg Lv))).length = T_d'.lifetimes.length := by
        simp [αs_d, hlα]
      -- first descent: inside the nested declaration's field
      have hLv' : ∀ g ∈ T_d'.lifetimes.mapIdx
          (fun i _ => ((αs_d.map (fun b => b.bind (U.lftArg Lv)))[i]?).getD none) ++ γs',
          ¬ LftDead Θ g := by
        intro g hg
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hg
          rw [List.getElem?_eq_getElem (by rw [hlenαs]; exact hi), Option.getD_some]
          exact hαnd _ (List.getElem_mem _)
        · exact hok' g hg
      have hLl' : (T_d'.ctorBinders n').lifetimes.length ≤ (T_d'.lifetimes.mapIdx
          (fun i _ => ((αs_d.map (fun b => b.bind (U.lftArg Lv)))[i]?).getD none) ++ γs').length := by
        simp [TypeDecl.ctorBinders, hlen']
      simp only [List.length_cons] at hl
      obtain ⟨a', hfa', ⟨P₁', hP₁'⟩, P₂', hl₂', hp₂'⟩ :=
        ihk P'.length (by omega) hp' le_rfl hu hb hFf.symm hfw hffh hfne hfbnd hLv' hLl'
      obtain ⟨j', hj', hvj', rfl⟩ := TypeDecl.tyVarForget_m256A hfa'
      have hjτ : j' < gs.length := by omega
      have htyA : ((T_d'.ctorBinders n').tyArg (gs.map (Ty.substDecl U (Lv.map LftVar.ofOpt) τs))
          (T_d'.typeVars[j']).name).getD (.var (T_d'.typeVars[j']).name) =
          (gs[j']).substDecl U (Lv.map LftVar.ofOpt) τs := by
        have htyArg : (T_d'.ctorBinders n').tyArg (gs.map (Ty.substDecl U (Lv.map LftVar.ofOpt) τs)) =
            T_d'.tyArg (gs.map (Ty.substDecl U (Lv.map LftVar.ofOpt) τs)) := rfl
        rw [htyArg, TypeDecl.tyArg_getElem hcons'.2.2.2.2.2.1 hj', List.getElem?_map,
          List.getElem?_eq_getElem hjτ]
        rfl
      rw [htyA] at hp₂'
      -- the argument is forgettable in `s`'s declaration
      simp only [ForgetHead] at hsf
      have hGmem : (T_d'.fieldTypesExists n' αs_d gs γs')[i_f]? =
          some (f'.substDecl (T_d'.ctorBinders n')
            ((T_d'.lifetimes.mapIdx (fun i _ => (αs_d[i]?).getD none) ++ γs').map LftVar.ofOpt) gs) := by
        rw [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map, hif]
        rfl
      have hGf := hsf T_d' hd' n' γs' _ (List.mem_of_getElem? hGmem)
      have hGw : (f'.substDecl (T_d'.ctorBinders n')
          ((T_d'.lifetimes.mapIdx (fun i _ => (αs_d[i]?).getD none) ++ γs').map LftVar.ofOpt)
            gs).WellFormed D Δ_d := by
        have hk := (List.getElem?_eq_some_iff.mp hGmem).1
        rw [← (List.getElem?_eq_some_iff.mp hGmem).2]
        refine TypeDecl.fieldTypesExists_wellFormed hD hd' ?_ i_f hk
        rw [← hLdo]
        exact hsw
      have hPs := Ty.GPath_m256A.substDecl (U := T_d'.ctorBinders n')
        (Lv := T_d'.lifetimes.mapIdx (fun i _ => (αs_d[i]?).getD none) ++ γs') (τs := gs) hD hP₁' hfw
      have htyA' : (Ty.var (T_d'.typeVars[j']).name).substDecl (T_d'.ctorBinders n')
          ((T_d'.lifetimes.mapIdx (fun i _ => (αs_d[i]?).getD none) ++ γs').map LftVar.ofOpt) gs =
          gs[j'] := by
        have htyArg : (T_d'.ctorBinders n').tyArg gs = T_d'.tyArg gs := rfl
        simp only [Ty.substDecl]
        rw [htyArg, TypeDecl.tyArg_getElem hcons'.2.2.2.2.2.1 hj', List.getElem?_eq_getElem hjτ]
        rfl
      rw [htyA'] at hPs
      obtain ⟨hgw, Α', ins', hgfh⟩ := ForgetHead.gpath_m256A hD hPs hGw (hGf.forgetHead hD hGw)
      have hgm : gs[j'] ∈ gs := List.getElem_mem _
      -- second descent: back in `s`'s declaration, at the argument
      obtain ⟨a, hfa, ⟨P₁'', hP₁''⟩, P₂, hl₂, hp₂⟩ :=
        ihk P₂'.length (by omega) hp₂' le_rfl hu hb rfl hgw hgfh (hne.2 _ hgm)
          (fun x hx => hbnd x (by
            simp only [Ty.lifetimes, Finset.mem_union]
            exact .inr (Tys.mem_foldl_lifetimes hgm hx))) hLv hLl
      refine ⟨a, hfa, ⟨.field i_f :: (P₁' ++ P₁''), ?_⟩, P₂,
        by simp only [List.length_cons]; omega, hp₂⟩
      rw [hLdo]
      exact .adt hd' hlen' (fun _ _ => trivial) hGmem (hPs.append hP₁'')

/-! ### An endable type is dead-good -/

/-- Round m638B: Endable-Variants, inverted at a field of a present variant. -/
theorem Ty.Endable.variants_field_m638B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String}
    {τs : List Ty} {V : List (Option (List Ty))} (h : Ty.Endable D Δ Γ (.variants T τs V))
    {n : Nat} {υs : List Ty} (hn : Variants.lookup V n = some υs) (k : Nat)
    (hk : k < υs.length) : υs[k].Endable D Δ Γ := by
  cases h with
  | variants heq h =>
      cases heq
      exact h n υs hn k hk
  | _ => cases ‹_ = _›

/-- **An endable type is dead-good** (round m256A): `Endable` descends along the paths (box, tuple,
    constructor fields, the current of a mutable borrow, loan contents, the current and the future of
    a reserved loan, the mutable borrow a reserved borrow stands for, a conditional's branches) and
    gives the dead clause at a mutable borrow; at an ADT step, a pending ADT is forgettable
    (Endable-Adt-Pending: the kill-steps of `BC.Forgettable.gpath_kill_m256A`), and a non-pending one
    sends the dead borrow into a forget-marked, hence endable, argument (`BC.Ty.declDescent_m256A`),
    on a strictly shorter path. -/
theorem Ty.Endable.deadGoodN_m256A {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : LftCtx} : ∀ (k : Nat) {τ : Ty}, τ.Endable D Δ Θ → τ.WellFormed D Δ →
      Ty.DeadGoodN_m256A D Δ Θ k τ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  suffices h : ∀ {t : Ty} {P : PathElems} {u : Ty},
      Ty.GPath_m256A D (fun g => ¬ LftDead Θ g) t P u → P.length ≤ k → t.Endable D Δ Θ →
      t.WellFormed D Δ → ∀ {b : Option Lifetime} {p c : Ty},
      u = .mutBorrow (LftVar.ofOpt b) p c → LftDead Θ b → Subtype D Δ Θ ∅ c p by
    intro τ hend hw P b p c hl hp hb
    exact h hp hl hend hw rfl hb
  intro t P u hp
  induction hp with
  | nil =>
      intro _ hend _ b p c hu hb
      subst hu
      exact (Ty.Endable_mutBorrow.mp hend).1 hb
  | box _ ih =>
      intro hl hend hw b p c hu hb
      simp only [List.length_cons] at hl
      exact ih (by omega) (Ty.Endable_box.mp hend) (Ty.WellFormed.box_iff.mp hw) hu hb
  | tuple hget _ ih =>
      intro hl hend hw b p c hu hb
      simp only [List.length_cons] at hl
      have hmem := List.mem_of_getElem? hget
      exact ih (by omega) (Ty.Endable_tuple.mp hend _ hmem) (Ty.WellFormed.tuple_iff.mp hw _ hmem)
        hu hb
  | cons hget _ ih =>
      intro hl hend hw b p c hu hb
      simp only [List.length_cons] at hl
      have hmem := List.mem_of_getElem? hget
      exact ih (by omega) (Ty.Endable_cons.mp hend _ hmem)
        ((Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) hu hb
  | variants hlk hget _ ih =>
      intro hl hend hw b p c hu hb
      simp only [List.length_cons] at hl
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ih (by omega) (hend.variants_field_m638B hlk _ hi)
        ((Ty.WellFormed.variants_inv hw).2 _ _ hlk _ hi) hu hb
  | @mutBorrow ρ τ_p τ_c u' P' _ ih =>
      intro hl hend hw b p c hu hb
      simp only [List.length_cons] at hl
      have hc : τ_c.Endable D Δ Θ := by
        cases hend with
        | mutBorrow heq _ hc =>
            injection heq with _ _ h3
            subst h3
            exact hc
        | _ => cases ‹_ = _›
      exact ih (by omega) hc (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hu hb
  | mutLoan _ ih =>
      intro hl hend hw b p c hu hb
      exact ih hl (SubtypeInvNodes.endable_mutLoan_inner hend) (Ty.WellFormed.mutLoan_iff.mp hw).1
        hu hb
  | shrLoan _ ih =>
      intro hl hend hw b p c hu hb
      exact ih hl (SubtypeInvNodes.endable_shrLoan_inner hend) (Ty.WellFormed.shrLoan_iff.mp hw).1
        hu hb
  | resLoan _ ih =>
      intro hl hend hw b p c hu hb
      obtain ⟨-, -, -, -, hfw, -, hβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
      exact ih hl (SubtypeInvNodes.endable_resLoan_inner hend).2
        (Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, hβ⟩) hu hb
  | resLoanCur _ ih =>
      intro hl hend hw b p c hu hb
      simp only [List.length_cons] at hl
      exact ih (by omega) (SubtypeInvNodes.endable_resLoan_inner hend).1
        (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1 hu hb
  | resBorrow _ ih =>
      intro hl hend hw b p c hu hb
      obtain ⟨hc, hpw, hfw, -, hβ⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      exact ih hl (SubtypeInvNodes.endable_resBorrow_inner hend)
        (Ty.WellFormed.mutBorrow_iff.mpr ⟨Compat.symm hc, hfw, hpw, hβ⟩) hu hb
  | ite0 _ ih =>
      intro hl hend hw b p c hu hb
      exact ih hl (Ty.Endable_ifThenElse.mp hend).1 (Ty.WellFormed.ifThenElse_iff.mp hw).2.1 hu hb
  | ite1 _ ih =>
      intro hl hend hw b p c hu hb
      exact ih hl (Ty.Endable_ifThenElse.mp hend).2 (Ty.WellFormed.ifThenElse_iff.mp hw).2.2 hu hb
  | @adt T T_d n k' αs τs γs F u' P' hd hlen hok hF hp' _ =>
      intro hl hend hw b p c hu hb
      simp only [List.length_cons] at hl
      obtain ⟨T_d', hd', hcase⟩ := Ty.Endable_adt.mp hend
      obtain rfl := hd.unique hd'
      have hk : k' < (T_d.fieldTypesExists n αs τs γs).length := (List.getElem?_eq_some_iff.mp hF).1
      have hFw : F.WellFormed D Δ := by
        rw [← (List.getElem?_eq_some_iff.mp hF).2]
        exact TypeDecl.fieldTypesExists_wellFormed hD hd hw k' hk
      by_cases hpend : AdtLftPending Θ αs
      · rw [if_pos hpend] at hcase
        have hh := hcase.forgetHead hD hw
        simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
          List.map_id'] at hh
        have hfg := hh T_d hd n γs F (List.mem_of_getElem? hF)
        subst hu
        have hkill := Forgettable.gpath_kill_m256A hD hFw hfg hp'
        rw [LftVar.toFree?_ofOpt, LftCtx.kill_eq_of_dead hb] at hkill
        exact hkill
      · rw [if_neg hpend] at hcase
        obtain ⟨⟨T_dw, hdw, hlα, hlτ⟩, -, -⟩ := Ty.WellFormed.adt_iff.mp hw
        obtain rfl := hd.unique hdw
        simp only [List.length_map] at hlα
        obtain ⟨hcons, f, hFf, hfw, hffh, hfne, hfbnd, -⟩ := TypeDecl.fieldFacts_m256A hD hd hF
        have hLv : ∀ g ∈ T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs,
            ¬ LftDead Θ g := by
          intro g hg
          rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hg
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
            exact fun hd' => hpend ⟨i, by omega, hd'⟩
          · exact hok g hg
        have hLl : (T_d.ctorBinders n).lifetimes.length ≤
            (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).length := by
          simp [TypeDecl.ctorBinders, hlen]
        obtain ⟨a, hfa, -, P₂, hl₂, hp₂⟩ :=
          Ty.declDescent_m256A hD P'.length hp' le_rfl hu hb hFf.symm hfw hffh hfne hfbnd hLv hLl
        obtain ⟨j, hj, hvj, rfl⟩ := TypeDecl.tyVarForget_m256A hfa
        have hjτ : j < τs.length := by omega
        have htyArg : (T_d.ctorBinders n).tyArg τs = T_d.tyArg τs := rfl
        rw [htyArg, TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj, List.getElem?_eq_getElem hjτ,
          Option.getD_some] at hp₂
        obtain ⟨-, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
        subst hu
        exact ihk P₂.length (by omega) (hcase j hjτ hvj) (hargs _ (List.getElem_mem hjτ)) P₂ b p c
          le_rfl hp₂ hb

/-- An endable type is dead-good, at every length. -/
theorem Ty.Endable.deadGood_m256A {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : LftCtx} {τ : Ty} (hend : τ.Endable D Δ Θ) (hw : τ.WellFormed D Δ) :
    Ty.DeadGood_m256A D Δ Θ τ :=
  fun k => Ty.Endable.deadGoodN_m256A hD k hend hw

end BorrowCheck.BC


/-! ## The value-level descent: the dead-good fact along a pin path (ED-1) -/

namespace BorrowCheck.LLBCA
open BorrowCheck BorrowCheck.BC

/-- The coercion of a list of optional lifetimes is the pointwise coercion. -/
theorem coe_list_ofOpt_m256A (αs : List (Option Lifetime)) :
    (αs : List (Option BC.LftVar)) = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a as ih =>
      show BC.LftVar.ofOpt a :: (as : List (Option BC.LftVar)) = _
      rw [ih]
      rfl

/-- A pin path has no bottom step. -/
theorem Value.PinAlong.bot_not_mem_m256A : ∀ {v : Value} {Q : PathElems}, v.PinAlong Q →
    PathElem.bot ∉ Q
  | _, [], _ => by simp
  | v, e :: Q, h => by
      obtain ⟨c, hc, hQ⟩ := h
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · subst he
        unfold Value.pinChildAt at hc
        split at hc
        next => simp_all
        next => simp_all
        next => simp_all
        next => simp_all
        next => simp_all
        next => simp_all
        next => simp_all
        next => simp_all
        next => simp_all
        next => simp_all
        next => simp_all
        next => simp_all
      · exact Value.PinAlong.bot_not_mem_m256A hQ hm

/-- **One step of the pin-path descent** (round m256A): the dead-good fact of a node's BC view goes to
    the BC view of a pin child. A visible child is a path step of the view; a folded field is typed by
    the field instance (a path step of the view `T<αs, τs>` at the hidden, hence live, existentials),
    the content of an activated reserved borrow (loan) by `&β mut (τ_f | τ_p)` (`τ_f`), and (GD)
    carries the fact down the typing. -/
theorem Value.deadGood_pinChild_m256A {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {v c : Value} {e : PathElem}
    (hpc : v.pinChildAt e = some c) (hwf : v.WellFormed D Δ Θ Α ad) (hah : v.AnchorsHidden)
    (hhl : v.HiddenLive Θ) (hcw : c.toBC.WellFormed D Δ.toBC)
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC Θ v.toBC) : BC.Ty.DeadGood_m256A D Δ.toBC Θ c.toBC := by
  unfold Value.pinChildAt at hpc
  split at hpc
  next vs i =>
    simp only [Value.toBC] at hg
    exact hg.along (.tuple (by rw [List.getElem?_map, hpc]; rfl) .nil)
  next ℓ α₀ α τp0 τp w =>
    cases hpc
    simp only [Value.toBC] at hg
    exact hg.along (.mutBorrow .nil)
  next α w =>
    cases hpc
    simp only [Value.toBC] at hg
    exact hg.along (.mutLoan .nil)
  next vis ℓ α w =>
    cases hpc
    cases vis with
    | true =>
        simp only [Value.toBC] at hg
        exact hg.along (.shrLoan .nil)
    | false =>
        simp only [Value.toBC] at hg
        exact hg
  next ℓ α₀ α τp w vis β₀ β τf τs =>
    cases hpc
    simp only [Value.toBC] at hg
    exact hg.along (.resLoanCur .nil)
  next w =>
    cases hpc
    simp only [Value.toBC] at hg
    exact hg.along (.box .nil)
  next T n cn h τs vs ηs ζ φ i =>
    cases cn with
    | true =>
        simp only [Value.toBC] at hg
        exact hg.along (.cons (by rw [List.getElem?_map, hpc]; rfl) .nil)
    | false =>
        simp only [Value.AnchorsHidden] at hah
        obtain ⟨rfl, -⟩ := hah
        simp only [Value.WellFormed] at hwf
        obtain ⟨T_d, hd, hcn, -, -, -, -, hex, hlenv, -, htyp, -, -⟩ := hwf
        cases h with
        | none => exact absurd (hcn.mpr rfl) (by simp)
        | some hd' =>
            obtain ⟨αs, θ₀⟩ := hd'
            simp only [Value.toBC] at hg
            rw [coe_list_ofOpt_m256A] at hg
            simp only [Option.map_some, Option.getD_some, if_false, Bool.false_eq_true] at hlenv htyp
            obtain ⟨hηl, -, -⟩ := hex trivial
            obtain ⟨hik, rfl⟩ := List.getElem?_eq_some_iff.mp hpc
            have hik' : i < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by omega
            have hty := htyp trivial i hik hik'
            simp only [BC.LftCtx.killOpt] at hty
            have hok : ∀ g ∈ ηs.map some, ¬ BC.LftDead Θ g := by
              intro g hg' hdead
              obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
              cases hdead with
              | dead heq hnl =>
                  cases heq
                  exact hnl (hhl η (by simp [Value.hidden, hη]))
              | emptyDead heq => cases heq
            have hF := hg.along (.adt hd (by simpa using hηl) hok
              (List.getElem?_eq_getElem hik') .nil)
            exact BC.Ty.DeadGood_m256A.down hD hty hcw hF
  next T n τs vs V i =>
    have hn : n < V.length := hwf.variants_lt_length_ksb
    simp only [Value.toBC] at hg
    exact hg.along (.variants (BC.Variants.lookup_set_self hn)
      (by rw [List.getElem?_map, hpc]; rfl) .nil)
  next s b w τi0 τ =>
    cases hpc
    cases b with
    | true =>
        simp only [Value.toBC, if_true] at hg
        exact hg.along (.ite0 .nil)
    | false =>
        simp only [Value.toBC, if_false, Bool.false_eq_true] at hg
        exact hg.along (.ite1 .nil)
  next α τ_p β τ_f w =>
    cases hpc
    simp only [Value.WellFormed] at hwf
    obtain ⟨-, -, hty⟩ := hwf
    simp only [Value.toBC] at hg
    exact BC.Ty.DeadGood_m256A.down hD hty hcw (hg.along (.resBorrow .nil))
  next α τ_p τ_c β τ_f w =>
    cases hpc
    simp only [Value.WellFormed] at hwf
    obtain ⟨-, -, -, hty⟩ := hwf
    simp only [Value.toBC] at hg
    exact BC.Ty.DeadGood_m256A.down hD hty hcw (hg.along (.resLoan .nil))
  next => cases hpc

/-- **The dead-good fact along a pin path** (round m256A): from a node whose BC view is dead-good
    (its anchors hidden, its hidden lifetimes live), every node read along a pin path has a dead-good
    BC view. -/
theorem Value.deadGood_pinAlong_m256A {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Θ : BC.LftCtx} : ∀ {Q : PathElems} {v u : Value} {Α : BC.LftSet} {ad : Bool},
      v.PinAlong Q → Read v Q u → v.WellFormed D Δ Θ Α ad → v.AnchorsHidden → v.HiddenLive Θ →
      BC.Ty.DeadGood_m256A D Δ.toBC Θ v.toBC → BC.Ty.DeadGood_m256A D Δ.toBC Θ u.toBC
  | [], v, u, _, _, _, hr, _, _, _, hg => by
      obtain rfl : u = v := hr.det (.base rfl rfl)
      exact hg
  | e :: Q, v, u, _, _, hpa, hr, hwf, hah, hhl, hg => by
      obtain ⟨c, hpc, hQ⟩ := hpa
      obtain ⟨c', hc', hrc⟩ := Read.cons_iff.mp hr
      rw [Value.pinChildAt_childAt hpc] at hc'
      cases hc'
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, Value.pinChildAt_childAt hpc, .base rfl rfl⟩
      obtain ⟨Α', hcw⟩ := hwf.read hr1 hD
      have he : PathElem.bot ∉ [e] := Value.PinAlong.bot_not_mem_m256A (Q := [e]) ⟨c, hpc, trivial⟩
      exact Value.deadGood_pinAlong_m256A hD hQ hrc hcw (hr1.anchorsHidden he hah)
        (fun η hη => hhl η (hr1.hidden_subset η hη))
        (Value.deadGood_pinChild_m256A hD hpc hwf hah hhl (hcw.weak hD).toBCWF hg)

/-- **ED-1 (round m256A; no escape)**: at an activated reserved loan read along a pin path of a named
    root whose BC view is endable in `Γ`, the stored future type is dead-good in `Γ^Ω`. The root's view
    names no hidden lifetime, so it is endable in `Γ^Ω` (`BC.Ty.Endable.hctx_of_not_mem`), hence
    dead-good (`BC.Ty.Endable.deadGood_m256A`); the descent keeps it (`Value.deadGood_pinAlong_m256A`);
    the future type is a path step of the activated node's view. -/
theorem Env.deadGood_arlFutureLoan_m256A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat}
    {x : String} {root : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ) {Q : PathElems} (hpa : root.PinAlong Q)
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hr : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) :
    BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) (.mutLoan (BC.LftVar.ofOpt β) τ_f) := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfr := hwfL.bindingsWf _ hmem
  have hw := (hwfr.weak hD).toBCWF
  have hdisj := hhw.2.2.1 x root hmem
  have hX : ∀ y ∈ Ω.hidden, y ∉ root.toBC.lifetimes := by
    intro y hy hyl
    have hm : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hyl⟩
    rw [hdisj] at hm
    simp at hm
  have hendH := BC.Ty.Endable.hctx_of_not_mem hD hendr hX hw.toL hw.closed
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hg := Value.deadGood_pinAlong_m256A hD hpa hr hwfr (hhw.2.2.2 _ _ hmem)
    (Env.hiddenLive_of_lookup_hctx hl Γ) (BC.Ty.Endable.deadGood_m256A hD hendH hw)
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hg
  exact hg.along (.resLoan .nil)

/-- ED-1, at the future type itself. -/
theorem Env.deadGood_arlFuture_m256A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ) {Q : PathElems} (hpa : root.PinAlong Q)
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hr : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) :
    BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ_f :=
  (Env.deadGood_arlFutureLoan_m256A hwfL hhw hget hendr hpa hr).along (.mutLoan .nil)

/-- **The image of an activated reserved loan's future type is good** (round m256A; E3): under the
    hypotheses of `Env.deadGood_arlFuture_m256A`, a mutable-borrow image (`Env.ArlMBImg`: a mutable
    borrow, or a reserved borrow standing for one) read along a transparent path of `mut_loan β τ_f`
    with a region dead in `Γ^Ω` has its dead clause. This refutes the row `rnfBad` at a current-frame
    root named in `E`. -/
theorem Env.arlImgClause_m256A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat} {x : String}
    {root : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hendr : root.toBC.Endable D Δ.toBC Γ) {Q : PathElems} (hpa : root.PinAlong Q)
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hr : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) {R : BC.PathElems}
    {img : BC.Ty} {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hst : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) R img)
    (himg : Env.ArlMBImg img b τ'_p τ'_c) (hb : BC.LftDead (Env.hctx Γ Ω) b) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_c τ'_p := by
  have hg := Env.deadGood_arlFutureLoan_m256A hwfL hhw hget hendr hpa hr
  have hp : BC.Ty.GPath_m256A D (fun g => ¬ BC.LftDead (Env.hctx Γ Ω) g)
      (.mutLoan (BC.LftVar.ofOpt β) τ_f) R img := BC.Ty.GPath_m256A.of_arlPathAt hst
  rcases himg with rfl | ⟨a', rfl⟩
  · exact hg.apply hp hb
  · exact hg.apply (hp.append (.resBorrow .nil)) hb

end BorrowCheck.LLBCA

end
