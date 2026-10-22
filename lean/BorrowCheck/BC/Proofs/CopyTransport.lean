/-
  BorrowCheck.BC.Proofs.CopyTransport — copyability travels backwards along
  subtyping, once it is relaxed.

  `Subtype μ τ → Copyable τ → Copyable μ` is **false**:
  `Subtype-SharedBorrow-Dead-Right` puts *any* forgettable type below
  `&ᵈ α τ`, and a shared borrow is copyable. The usual repair is to require
  every lifetime in sight to be frozen, but that cannot survive
  `Subtype-Trans`: nothing constrains the intermediate type.

  `Value.CopyableD` is copyability relaxed so that it *is* preserved by going
  down a subtyping, with the lifetime conditions turned from "frozen" into the
  two facts the proof actually uses:

  * a copyable shared borrow needs `¬ LftDead Γ α`, not `α = some _` — the two
    agree on a frozen lifetime, and `none` is always dead;
  * a mutable loan is admitted *only* at a dead lifetime, which is how
    `Subtype-MutableLoan-Dead-Left` and `-MutableLoan-Right` leave one behind.

  Frozenness then enters only at the two ends, through `Value.AllFrozen`:
  `CopyableD_of_copyable` going in and `copyable_of_CopyableD` coming out.
-/
module

public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.Frozen

@[expose] public section

namespace BorrowCheck.BC

/-! ### The relaxed predicate -/

mutual

/-- `Value.Copyable`, relaxed so that it transports backwards along `Subtype`
    (see the module docstring). -/
def Value.CopyableD (Γ : LftCtx) (Δ : TyVarCtx) : Value → Prop
  | .lit _ => True
  | .var a => TyVarCopy Δ a
  | .tuple τs => Values.CopyableD Γ Δ τs
  /- The lifetime of a copyable shared borrow is a free lifetime which is not
     dead. -/
  | .shrBorrow α _ => ∃ a, α = LftVar.ofOpt a ∧ ¬ LftDead Γ a
  | .shrLoan α τ => LftVar.Closed α ∧ Value.CopyableD Γ Δ τ
  /- A mutable loan is never copyable, but `Subtype-MutableLoan-Dead-Left`
     lets one sit below a copyable type — always at a dead lifetime, which
     `Value.AllFrozen` then refutes at the end. -/
  | .mutLoan α τ => (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ a) ∧ Value.CopyableD Γ Δ τ
  /- Reserved loans are not copyable. The relaxed future branch accounts only
     for activation paths and is excluded by frozen future lifetimes. -/
  | .resLoan _ _ _ β τ_f =>
      (∃ b, β = LftVar.ofOpt b ∧ LftDead Γ b) ∧ τ_f.CopyableD Γ Δ
  | .resBorrow .. => False
  | .mutBorrow .. => False
  | .box _ => False
  | .adt .. => False
  | .cons .. => False
  | .bot _ => False
  | .fnPtr .. => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.CopyableD Γ Δ ∧ τ₁.CopyableD Γ Δ

/-- The pointwise extension of `Value.CopyableD`. -/
def Values.CopyableD (Γ : LftCtx) (Δ : TyVarCtx) : List Value → Prop
  | [] => True
  | τ :: τs => Value.CopyableD Γ Δ τ ∧ Values.CopyableD Γ Δ τs

end

theorem Values.CopyableD_get {Γ : LftCtx} {Δ : TyVarCtx} :
    ∀ {τs : List Value}, Values.CopyableD Γ Δ τs →
      ∀ i (hi : i < τs.length), τs[i].CopyableD Γ Δ := by
  intro τs
  induction τs with
  | nil => intro _ i hi; simp at hi
  | cons τ τs ih =>
      intro h i hi
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.CopyableD_of_get {Γ : LftCtx} {Δ : TyVarCtx} :
    ∀ {τs : List Value},
      (∀ i (hi : i < τs.length), τs[i].CopyableD Γ Δ) →
      Values.CopyableD Γ Δ τs := by
  intro τs
  induction τs with
  | nil => intro _; trivial
  | cons τ τs ih =>
      intro h
      refine ⟨h 0 (by simp), ih (fun i hi => ?_)⟩
      have := h (i + 1) (by simpa using hi)
      simpa only [List.getElem_cons_succ] using this

/-! ### Going in and coming out

Frozenness enters only here, and only through the two facts the proof uses:
a frozen lifetime is not dead (`hnd`), and `none` is always dead. -/

theorem Value.CopyableD_of_copyable {Γ : LftCtx} {Δ : TyVarCtx}
    (hnd : ∀ α : Option Lifetime, LftFrozenOpt Γ α → ¬ LftDead Γ α)
    {τ : Value} (hfrozen : τ.AllFrozen Γ) (h : Copyable Δ τ) :
    τ.CopyableD Γ Δ := by
  induction h with
  | lit he => subst he; trivial
  | symbolic he => subst he; trivial
  | ifThenElse he h₀ h₁ ih₀ ih₁ =>
      subst he
      simp only [Value.AllFrozen] at hfrozen
      exact ⟨ih₀ hfrozen.1, ih₁ hfrozen.2⟩
  | var he hcopy => subst he; exact hcopy
  | @shrBorrow _ α _ he =>
      subst he
      simp only [Value.AllFrozen, LftFrozenOptOrBound] at hfrozen
      exact ⟨some α, rfl, hnd _ hfrozen.1⟩
  | tuple he _ ih =>
      subst he
      simp only [Value.AllFrozen] at hfrozen
      rename_i τs _
      exact Values.CopyableD_of_get (fun i hi =>
        ih i hi (hfrozen _ (List.getElem_mem hi)))
  | shrLoan he _ ih =>
      subst he
      simp only [Value.AllFrozen] at hfrozen
      exact ⟨LftVar.closedIn_bind_free [] _, ih hfrozen.2⟩
  | fnPtr he => subst he; trivial

private theorem Value.copyable_of_CopyableD {Γ : LftCtx} {Δ : TyVarCtx}
    (hnd : ∀ α : Option Lifetime, LftFrozenOpt Γ α → ¬ LftDead Γ α) :
    ∀ {τ : Value}, τ.AllFrozen Γ → τ.CopyableD Γ Δ → Copyable Δ τ := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro _ _; exact .lit rfl
  | symbolic s l => intro hfrozen h; exact .symbolic rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hfrozen h
      simp only [Value.AllFrozen] at hfrozen
      exact .ifThenElse rfl (ih₀ hfrozen.1 h.1) (ih₁ hfrozen.2 h.2)
  | var _ => intro _ h; exact .var rfl h
  | tuple τs ih =>
      intro hfrozen h
      simp only [Value.AllFrozen] at hfrozen
      refine .tuple rfl (fun i hi => ?_)
      exact ih τs[i] (List.getElem_mem hi) (hfrozen _ (List.getElem_mem hi))
        (Values.CopyableD_get h i hi)
  | shrBorrow α τ _ =>
      intro _ h
      obtain ⟨a, rfl, hnd'⟩ := h
      cases a with
      | none => exact absurd LftDead.empty hnd'
      | some a => exact .shrBorrow rfl
  | shrLoan α τ ih =>
      intro hfrozen h
      simp only [Value.AllFrozen] at hfrozen
      obtain ⟨hcl, h⟩ := h
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hcl
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .shrLoan rfl (ih hfrozen.2 h)
  | mutLoan α τ _ =>
      intro hfrozen h
      simp only [Value.AllFrozen] at hfrozen
      obtain ⟨⟨a, rfl, hd⟩, -⟩ := h
      simp only [LftFrozenOptOrBound_ofOpt] at hfrozen
      exact absurd hd (hnd _ hfrozen.1)
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hfrozen h
      simp only [Value.AllFrozen] at hfrozen
      obtain ⟨⟨b, rfl, hd⟩, -⟩ := h
      simp only [LftFrozenOptOrBound_ofOpt] at hfrozen
      exact absurd hd (hnd _ hfrozen.2.1)
  | resBorrow _ _ _ _ _ _ => intro _ h; exact h.elim
  | mutBorrow _ _ _ _ _ => intro _ h; exact h.elim
  | box _ _ => intro _ h; exact h.elim
  | adt _ _ _ _ => intro _ h; exact h.elim
  | cons _ _ _ _ _ _ => intro _ h; exact h.elim
  | bot _ _ => intro _ h; exact h.elim
  | fnPtr _ _ _ _ => intro _ _; exact .fnPtr rfl

/-! ### The backward transport

The point of the relaxation: `Value.CopyableD` *is* preserved by going down a
subtyping, so `Subtype-Trans` is a plain composition. The two rules that defeat
`Copyable` become vacuous instead:
`Subtype-SharedBorrow-Dead-Right` because the target's clause says its lifetime
is not dead, and `Subtype-Bot` (with `-MutableBorrow-Dead-Right`, `-Box`,
`-Adt`, `-Cons`, `-Cons-Adt`, `-MutableBorrow`) because the target's clause is
`False`.

`Subtype-MutableLoan-Right` is the only rule whose premise sits at `Γ.kill α`;
its target's clause supplies `LftDead Γ α`, and `hkill` turns that into
`Γ.kill α = Γ`. -/

set_option maxHeartbeats 1000000 in
/-- **Relaxed copyability is preserved by going down a subtyping.** -/
theorem Subtype.copyableD {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {μ τ : Value} (h : Subtype D Δ Γ Α μ τ) :
    (∀ α : Option Lifetime, LftDead Γ α → Γ.kill α = Γ) →
    τ.CopyableD Γ Δ' → μ.CopyableD Γ Δ' := by
  refine Subtype.recSub (t := h)
    (motive_1 := fun Γ₀ _ μ τ _ =>
      (∀ α : Option Lifetime, LftDead Γ₀ α → Γ₀.kill α = Γ₀) →
      τ.CopyableD Γ₀ Δ' → μ.CopyableD Γ₀ Δ')
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box
    ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons
    ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse
  case literalValue => intros; subst_vars; trivial
  case symbolicElim => intros; subst_vars; trivial
  case symbolicSubtype => intros; subst_vars; trivial
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ hkill hc
      subst he₀; subst he₁
      exact ⟨ih₀ hkill hc.1, ih₁ hkill hc.2⟩
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ _ _ ihc ihf hkill hc
      subst he₀; subst he₁
      obtain ⟨⟨b, hb, hd⟩, hcf⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hβ⟩, ihf hkill hcf⟩
  case resBorrow | resBorrowActivate | resBorrowRight =>
      intros
      subst_vars
      simp only [Value.CopyableD] at *
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ _ _ _ _ hc
      subst he₀; subst he₁
      exact hc
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd _ _ _ _ _ hc
      subst he₀; subst he₁
      exact hc
  case fResLoan => intros; trivial
  case fResBorrow => intros; trivial
  case refl =>
      intros
      rename_i he₀ _ hc
      subst he₀
      exact hc
  case transRule =>
      intros
      rename_i _ _ ih₀ ih₁ hkill hc
      exact ih₀ hkill (ih₁ hkill hc)
  /- Every rule whose *target* is a mutable borrow, a box, an ADT, a folded
     constructor application or a bottom is vacuous: those heads are not
     relaxed-copyable. -/
  case mutBorrow | box | adt | cons | consAdt | adtStruct | bot =>
      intros
      subst_vars
      simp only [Value.CopyableD] at *
  case shrBorrow =>
      intros
      rename_i he₀ he₁ hlft _ _ hc
      subst he₀; subst he₁
      simp only [Value.CopyableD] at hc ⊢
      obtain ⟨b, hb, hnd⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact ⟨_, LftVar.monadLift_eq_ofOpt _, fun hdead => hnd (.leDead hdead hlft)⟩
  case mutLoan =>
      intros
      rename_i he₀ he₁ hlft _ ih hkill hc
      subst he₀; subst he₁
      obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hlft⟩, ih hkill hcτ⟩
  case shrLoan =>
      intros
      rename_i he₀ he₁ _ _ ih hkill hc
      subst he₀; subst he₁
      exact ⟨LftVar.closedIn_bind_free [] _, ih hkill hc.2⟩
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source's shared loan is dropped
         and relaxed copyability of the inner type is all that is needed. -/
      intros
      rename_i he₀ he₁ _ _ _ ih hkill hc
      subst he₀; subst he₁
      exact ⟨LftVar.closedIn_bind_free [] _, ih hkill hc⟩
  case tuple =>
      intros
      rename_i he₀ he₁ hlen _ ih hkill hc
      subst he₀; subst he₁
      refine Values.CopyableD_of_get (fun i hi => ?_)
      exact ih i hi hkill (Values.CopyableD_get hc i (by omega))
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead _ ih hkill hc
      subst he₀; subst he₁
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hdead⟩, ih hkill hc⟩
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ _ _ ih hkill hc
      subst he₀; subst he₁
      exact ⟨LftVar.closedIn_bind_free [] _, ih hkill hc⟩
  case mutLoanRight =>
      intros
      rename_i he₀ he₁ _ _ ih _ hkill hc
      subst he₀; subst he₁
      obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      rw [hkill _ hd] at ih
      exact ih hkill hcτ
  case mutLoanSame =>
      intros
      rename_i he₀ he₁ _ ih hkill hc
      subst he₀; subst he₁
      exact ih hkill hc.2
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ _ ih hkill hc
      subst he₀; subst he₁
      exact ih hkill hc.2
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀ hv₁
      intros
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
      trivial
  case covariant | contravariant | invariant
  | fVar | fBox | fTuple | fLit | fMutBorrow
  | fShrBorrow | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot | fFnPtr =>
      intros; trivial

set_option maxHeartbeats 1000000 in
/-- **Relaxed copyability is preserved by going down a *shared* subtyping.**

The mirror of `Subtype.copyableD` for `SharedSubtype`. Primitive shared
transitivity composes the two backward induction hypotheses.

`SharedSubtype-MutableLoan-Dead-Left` is the rule the `mutLoan` clause of
`Value.CopyableD` was relaxed for: it supplies the `LftDead Γ α` the clause
asks for, and its premise supplies the rest. `SharedSubtype-SharedBorrow-Dead-
Right` is vacuous because the target's clause forbids a dead lifetime, and every
rule whose target is a mutable borrow, a box, an ADT, a folded constructor
application or a bottom is vacuous because those heads are not
relaxed-copyable. -/
theorem SharedSubtype.copyableD {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx}
    {μ τ : Value} (h : SharedSubtype D Δ Γ μ τ) :
    (∀ α : Option Lifetime, LftDead Γ α → Γ.kill α = Γ) →
    τ.CopyableD Γ Δ' → μ.CopyableD Γ Δ' := by
  refine SharedSubtype.recShared (t := h)
    (motive_1 := fun Γ₀ μ τ _ =>
      (∀ α : Option Lifetime, LftDead Γ₀ α → Γ₀.kill α = Γ₀) →
      τ.CopyableD Γ₀ Δ' → μ.CopyableD Γ₀ Δ')
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?covariant ?contravariant ?invariant
  case literalValue => intros; subst_vars; trivial
  case symbolicElim => intros; subst_vars; trivial
  case symbolicSubtype => intros; subst_vars; trivial
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ hkill hc
      subst he₀; subst he₁
      exact ⟨ih₀ hkill hc.1, ih₁ hkill hc.2⟩
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ _ _ _ _ ihc ihf hkill hc
      subst he₀; subst he₁
      obtain ⟨⟨b, hb, hd⟩, hcf⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hβ⟩, ihf hkill hcf⟩
  case resBorrow | resBorrowActivate | resBorrowRight =>
      intros
      subst_vars
      simp only [Value.CopyableD] at *
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ _ _ _ hc
      subst he₀; subst he₁
      exact hc
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd _ _ _ _ _ hc
      subst he₀; subst he₁
      exact hc
  case refl =>
      intros
      rename_i he₀ _ hc
      subst he₀
      exact hc
  case transRule =>
      intros
      rename_i ih₀ ih₁ hkill hc
      exact ih₀ hkill (ih₁ hkill hc)
  /- Every rule whose *target* is a mutable borrow, a box, an ADT, a folded
     constructor application or a bottom is vacuous: those heads are not
     relaxed-copyable. -/
  case mutBorrow | box | bot | adt | cons | consAdt
  | adtStruct =>
      intros
      subst_vars
      simp only [Value.CopyableD] at *
  case shrBorrow =>
      intros
      rename_i he₀ he₁ hlft _ _ _ hc
      subst he₀; subst he₁
      simp only [Value.CopyableD] at hc ⊢
      obtain ⟨b, hb, hnd⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact ⟨_, LftVar.monadLift_eq_ofOpt _, fun hdead => hnd (.leDead hdead hlft)⟩
  case mutLoan =>
      intros
      rename_i he₀ he₁ hlft _ ih hkill hc
      subst he₀; subst he₁
      obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, .leDead hd hlft⟩, ih hkill hcτ⟩
  case shrLoan =>
      intros
      rename_i he₀ he₁ _ ih hkill hc
      subst he₀; subst he₁
      exact ⟨LftVar.closedIn_bind_free [] _, ih hkill hc.2⟩
  case tuple =>
      intros
      rename_i he₀ he₁ hlen _ ih hkill hc
      subst he₀; subst he₁
      refine Values.CopyableD_of_get (fun i hi => ?_)
      exact ih i hi hkill (Values.CopyableD_get hc i (by omega))
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead _ ih hkill hc
      subst he₀; subst he₁
      exact ⟨⟨_, LftVar.monadLift_eq_ofOpt _, hdead⟩, ih hkill hc⟩
  case shrLoanLeft =>
      intros
      rename_i he₀ he₁ _ ih hkill hc
      subst he₀; subst he₁
      exact ⟨LftVar.closedIn_bind_free [] _, ih hkill hc⟩
  case mutLoanRight =>
      /- The only rule whose premise sits at `Γ.kill α`; the target's clause
         supplies `LftDead Γ α`, and `hkill` turns that into `Γ.kill α = Γ`. -/
      intros
      rename_i he₀ he₁ _ ih hkill hc
      subst he₀; subst he₁
      obtain ⟨⟨b, hb, hd⟩, hcτ⟩ := hc
      rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
      subst hb
      rw [hkill _ hd] at ih
      exact ih hkill hcτ
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ _ ih hkill hc
      subst he₀; subst he₁
      exact ih hkill hc.2
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀ hv₁
      intros
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₀
      obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
      trivial
  case covariant | contravariant | invariant =>
      intros; trivial

/-- **Copyability travels backwards along subtyping between frozen types.** -/
theorem Subtype.copyable {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    (hnd : ∀ α : Option Lifetime, LftFrozenOpt Γ α → ¬ LftDead Γ α)
    (hkill : ∀ α : Option Lifetime, LftDead Γ α → Γ.kill α = Γ)
    {μ τ : Value} (hμ : μ.AllFrozen Γ) (hτ : τ.AllFrozen Γ)
    (h : Subtype D Δ Γ Α μ τ) (hcopy : Copyable Δ' τ) : Copyable Δ' μ :=
  Value.copyable_of_CopyableD hnd hμ
    (h.copyableD hkill (Value.CopyableD_of_copyable hnd hτ hcopy))


end BorrowCheck.BC

end
