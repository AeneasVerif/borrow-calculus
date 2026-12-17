module

public import BorrowCheck.BL.Typing.RuleMatchShrCompleteI
public import BorrowCheck.BL.Typing.RuleMatchLoanI
public import BorrowCheck.BL.Sem.NarrowGPureLoc

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: the dispatch of an `Eval-Match-Adt` place derivation at `immut` by its first node among Enter-SharedLoan and
    Deref-SharedBorrow: (1) neither; (2) a shared reference first; (3) a shared loan first and no shared reference
    after; (4) a shared loan first, then a shared reference. Hypothesis-free; the four cases are exclusive. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC

theorem liftOpt_eq_ofOpt (α : Option Lifetime) : (do let a ← α; pure (LftVar.free a)) = LftVar.ofOpt α := by
  cases α <;> rfl

/-- BC's place rules at `immut` without Deref-SharedBorrow, BC's premises verbatim, with the narrowing's steps. -/
inductive LoanPathP (Γ : LftCtx) : Ty → List Proj → PathElems → Ty → List SStepG → Prop
  | base {τ : Ty} : LoanPathP Γ τ [] [] τ []
  | field {τs : List Ty} {i : Nat} {P : List Proj} {Pi : PathElems} {τ' : Ty} {ss : List SStepG}
      (hi : i < τs.length) : LoanPathP Γ τs[i] P Pi τ' ss →
      LoanPathP Γ (.tuple τs) (.tupleField i :: P) (.field i :: Pi) τ' (.tup i :: ss)
  | cons {Tn : String} {n : Nat} {τs υs : List Ty} {f : Nat} {P : List Proj} {Pi : PathElems} {τ' : Ty}
      {ss : List SStepG} (hf : f < υs.length) : LoanPathP Γ υs[f] P Pi τ' ss →
      LoanPathP Γ (.cons Tn n τs υs) (.consField Tn n f :: P) (.field f :: Pi) τ' (.con n f :: ss)
  | box {τ : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {ss : List SStepG} :
      LoanPathP Γ τ P Pi τ' ss → LoanPathP Γ (.box τ) (.deref :: P) (.deref :: Pi) τ' (.box :: ss)
  | mutLoan {α : Option Lifetime} {τ : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {ss : List SStepG} :
      LftDead Γ α → LoanPathP Γ τ P Pi τ' ss →
      LoanPathP Γ (.mutLoan (LftVar.ofOpt α) τ) P (.loan :: Pi) τ' (.loan :: ss)
  | shrLoan {α : Option Lifetime} {τ : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {ss : List SStepG} :
      LoanPathP Γ τ P Pi τ' ss → LoanPathP Γ (.shrLoan (LftVar.ofOpt α) τ) P (.loan :: Pi) τ' (.shr :: ss)
  | resLoan {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty}
      {ss : List SStepG} : LftLiveOpt Γ α → LoanPathP Γ τ_c P Pi τ' ss →
      LoanPathP Γ (.resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f) P (.loan :: Pi) τ' (.own :: ss)
  | mutBorrow {α : Lifetime} {τ_p τ_c : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {ss : List SStepG} :
      LoanPathP Γ τ_c P Pi τ' ss →
      LoanPathP Γ (.mutBorrow (some (LftVar.free α)) τ_p τ_c) (.deref :: P) (.deref :: Pi) τ' (.ref :: .key :: ss)

/-- A `LoanPathP` is BC's place derivation at `immut`. -/
theorem LoanPathP.placeProj {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {Pi : PathElems} {ss : List SStepG}
    (h : LoanPathP Γ τ P Pi τ' ss) : Ty.PlaceProj Γ τ P .immut τ' Pi := by
  induction h with
  | base => exact .base rfl rfl
  | field hi _ ih => exact .fieldTuple rfl rfl rfl hi ih
  | cons hf _ ih => exact .fieldCons rfl rfl rfl hf ih
  | box _ ih => exact .derefBox rfl rfl rfl ih
  | mutLoan hd _ ih => exact .enterMutLoan (by rw [liftOpt_eq_ofOpt]) rfl hd ih
  | shrLoan _ ih => exact .enterShrLoan (by rw [liftOpt_eq_ofOpt]) rfl (by decide) ih
  | @resLoan α β τ_p τ_c τ_f _ _ _ _ hα _ ih =>
    exact .enterResLoan (α := α) (β := β) (τ_p := τ_p) (τ_f := τ_f) (by simp only [liftOpt_eq_ofOpt]) rfl hα
      (.inl (by simp)) ih
  | mutBorrow _ ih => exact .derefMutBorrow rfl rfl rfl ih (.inl (by simp))

/-- `_count`: a `LoanPathP` consumes one projection per non-loan path element. -/
theorem LoanPathP.length_eq {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {Pi : PathElems} {ss : List SStepG}
    (h : LoanPathP Γ τ P Pi τ' ss) : P.length = projCount Pi := by
  induction h <;> simp_all [projCount]

/-! ### The kind of a path: its first node among shared loans and shared references -/

/-! ### The cut: a derivation at `immut` cut at its first shared loan or shared reference -/

/-- Below a shared loan: a `LoanPathP` to the scrutinee, or a `LoanPathP` to a shared reference, its `deref`, and
    BC's derivation at `immut` below it. -/
theorem placeProj_immut_loanSplit {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {Pi : PathElems}
    (h : Ty.PlaceProj Γ τ P .immut τ' Pi) :
    (∃ ss, LoanPathP Γ τ P Pi τ' ss) ∨
    (∃ (P₂ P₃ : List Proj) (Pi₂ Pi₃ : PathElems) (α : Lifetime) (τ_r : Ty) (ss : List SStepG),
      P = P₂ ++ Proj.deref :: P₃ ∧ Pi = Pi₂ ++ PathElem.deref :: Pi₃ ∧
      LoanPathP Γ τ P₂ Pi₂ (.shrBorrow (some (LftVar.free α)) τ_r) ss ∧ Ty.PlaceProj Γ τ_r P₃ .immut τ' Pi₃) := by
  generalize hk : Capa.immut = k at h
  induction h using Ty.PlaceProj.rec with
  | base hp he => subst hp he; exact .inl ⟨_, .base⟩
  | derefBox he hp hp' _ ih =>
    subst he hp hp'
    rcases ih hk with ⟨ss, h⟩ | ⟨P₂, P₃, Pi₂, Pi₃, α, τ_r, ss, rfl, rfl, h, h'⟩
    · exact .inl ⟨_, .box h⟩
    · exact .inr ⟨_, P₃, _, Pi₃, α, τ_r, _, rfl, rfl, .box h, h'⟩
  | derefMutBorrow he hp hp' _ _ ih =>
    subst he hp hp'
    rcases ih hk with ⟨ss, h⟩ | ⟨P₂, P₃, Pi₂, Pi₃, α, τ_r, ss, rfl, rfl, h, h'⟩
    · exact .inl ⟨_, .mutBorrow h⟩
    · exact .inr ⟨_, P₃, _, Pi₃, α, τ_r, _, rfl, rfl, .mutBorrow h, h'⟩
  | derefShrBorrow he hp hp' h' _ _ =>
    subst he hp hp' hk
    exact .inr ⟨[], _, [], _, _, _, [], rfl, rfl, .base, h'⟩
  | enterMutLoan he hp hd _ ih =>
    rw [liftOpt_eq_ofOpt] at he
    subst he hp
    rcases ih hk with ⟨ss, h⟩ | ⟨P₂, P₃, Pi₂, Pi₃, α, τ_r, ss, rfl, rfl, h, h'⟩
    · exact .inl ⟨_, .mutLoan hd h⟩
    · exact .inr ⟨P₂, P₃, _, Pi₃, α, τ_r, _, rfl, rfl, .mutLoan hd h, h'⟩
  | enterShrLoan he hp _ _ ih =>
    rw [liftOpt_eq_ofOpt] at he
    subst he hp
    rcases ih hk with ⟨ss, h⟩ | ⟨P₂, P₃, Pi₂, Pi₃, α, τ_r, ss, rfl, rfl, h, h'⟩
    · exact .inl ⟨_, .shrLoan h⟩
    · exact .inr ⟨P₂, P₃, _, Pi₃, α, τ_r, _, rfl, rfl, .shrLoan h, h'⟩
  | enterResLoan he hp hα _ _ ih =>
    simp only [liftOpt_eq_ofOpt] at he
    subst he hp
    rcases ih hk with ⟨ss, h⟩ | ⟨P₂, P₃, Pi₂, Pi₃, α, τ_r, ss, rfl, rfl, h, h'⟩
    · exact .inl ⟨_, .resLoan hα h⟩
    · exact .inr ⟨P₂, P₃, _, Pi₃, α, τ_r, _, rfl, rfl, .resLoan hα h, h'⟩
  | fieldTuple he hp hp' hi _ ih =>
    subst he hp hp'
    rcases ih hk with ⟨ss, h⟩ | ⟨P₂, P₃, Pi₂, Pi₃, α, τ_r, ss, rfl, rfl, h, h'⟩
    · exact .inl ⟨_, .field hi h⟩
    · exact .inr ⟨_, P₃, _, Pi₃, α, τ_r, _, rfl, rfl, .field hi h, h'⟩
  | fieldCons he hp hp' hf _ ih =>
    subst he hp hp'
    rcases ih hk with ⟨ss, h⟩ | ⟨P₂, P₃, Pi₂, Pi₃, α, τ_r, ss, rfl, rfl, h, h'⟩
    · exact .inl ⟨_, .cons hf h⟩
    · exact .inr ⟨_, P₃, _, Pi₃, α, τ_r, _, rfl, rfl, .cons hf h, h'⟩

/-- The SPLIT at the level of types. -/
theorem placeProj_immut_split_ty {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {Pi : PathElems}
    (h : Ty.PlaceProj Γ τ P .immut τ' Pi) :
    NoShrAlong τ Pi ∨
    (∃ (P₁ P₂ : List Proj) (Pi₁ Pi₂ : PathElems) (α : Lifetime) (τ_r : Ty),
      P = P₁ ++ Proj.deref :: P₂ ∧ Pi = Pi₁ ++ PathElem.deref :: Pi₂ ∧
      Ty.PlaceProj Γ τ P₁ .mut (.shrBorrow (some (LftVar.free α)) τ_r) Pi₁ ∧ Ty.PlaceProj Γ τ_r P₂ .immut τ' Pi₂) ∨
    (∃ (P₁ P₂ : List Proj) (Pi₁ Pi₂ : PathElems) (a : Option LftVar) (τ_l : Ty) (ss : List SStepG),
      P = P₁ ++ P₂ ∧ Pi = Pi₁ ++ PathElem.loan :: Pi₂ ∧
      Ty.PlaceProj Γ τ P₁ .mut (.shrLoan a τ_l) Pi₁ ∧ LoanPathP Γ τ_l P₂ Pi₂ τ' ss) ∨
    (∃ (P₁ P₂ P₃ : List Proj) (Pi₁ Pi₂ Pi₃ : PathElems) (a : Option LftVar) (τ_l : Ty) (α : Lifetime) (τ_r : Ty)
        (ss : List SStepG),
      P = P₁ ++ P₂ ++ Proj.deref :: P₃ ∧ Pi = Pi₁ ++ PathElem.loan :: (Pi₂ ++ PathElem.deref :: Pi₃) ∧
      Ty.PlaceProj Γ τ P₁ .mut (.shrLoan a τ_l) Pi₁ ∧
      LoanPathP Γ τ_l P₂ Pi₂ (.shrBorrow (some (LftVar.free α)) τ_r) ss ∧ Ty.PlaceProj Γ τ_r P₃ .immut τ' Pi₃) := by
  generalize hk : Capa.immut = k at h
  induction h using Ty.PlaceProj.rec with
  | @base τ _ _ _ hp he => subst hp he; left; cases τ <;> trivial
  | derefBox he hp hp' _ ih =>
    subst he hp hp'
    rcases ih hk with h | ⟨P₁, P₂, Pi₁, Pi₂, α, τ_r, rfl, rfl, h₁, h₂⟩ |
      ⟨P₁, P₂, Pi₁, Pi₂, a, τ_l, ss, rfl, rfl, h₁, h₂⟩ | ⟨P₁, P₂, P₃, Pi₁, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, h₁, h₂, h₃⟩
    · exact .inl h
    · exact .inr (.inl ⟨_, P₂, _, Pi₂, α, τ_r, rfl, rfl, .derefBox rfl rfl rfl h₁, h₂⟩)
    · exact .inr (.inr (.inl ⟨_, P₂, _, Pi₂, a, τ_l, ss, rfl, rfl, .derefBox rfl rfl rfl h₁, h₂⟩))
    · exact .inr (.inr (.inr ⟨_, P₂, P₃, _, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, .derefBox rfl rfl rfl h₁, h₂, h₃⟩))
  | derefMutBorrow he hp hp' _ _ ih =>
    subst he hp hp'
    rcases ih hk with h | ⟨P₁, P₂, Pi₁, Pi₂, α, τ_r, rfl, rfl, h₁, h₂⟩ |
      ⟨P₁, P₂, Pi₁, Pi₂, a, τ_l, ss, rfl, rfl, h₁, h₂⟩ | ⟨P₁, P₂, P₃, Pi₁, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, h₁, h₂, h₃⟩
    · exact .inl h
    · exact .inr (.inl ⟨_, P₂, _, Pi₂, α, τ_r, rfl, rfl, (.derefMutBorrow rfl rfl rfl h₁ (.inl (by simp))), h₂⟩)
    · exact .inr (.inr (.inl ⟨_, P₂, _, Pi₂, a, τ_l, ss, rfl, rfl, (.derefMutBorrow rfl rfl rfl h₁ (.inl (by simp))), h₂⟩))
    · exact .inr (.inr (.inr ⟨_, P₂, P₃, _, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, (.derefMutBorrow rfl rfl rfl h₁ (.inl (by simp))), h₂, h₃⟩))
  | derefShrBorrow he hp hp' h' _ _ =>
    subst he hp hp' hk
    exact .inr (.inl ⟨[], _, [], _, _, _, rfl, rfl, .base rfl rfl, h'⟩)
  | enterMutLoan he hp hd _ ih =>
    subst he hp
    rcases ih hk with h | ⟨P₁, P₂, Pi₁, Pi₂, α, τ_r, rfl, rfl, h₁, h₂⟩ |
      ⟨P₁, P₂, Pi₁, Pi₂, a, τ_l, ss, rfl, rfl, h₁, h₂⟩ | ⟨P₁, P₂, P₃, Pi₁, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, h₁, h₂, h₃⟩
    · exact .inl h
    · exact .inr (.inl ⟨P₁, P₂, _, Pi₂, α, τ_r, rfl, rfl, .enterMutLoan rfl rfl hd h₁, h₂⟩)
    · exact .inr (.inr (.inl ⟨P₁, P₂, _, Pi₂, a, τ_l, ss, rfl, rfl, .enterMutLoan rfl rfl hd h₁, h₂⟩))
    · exact .inr (.inr (.inr ⟨P₁, P₂, P₃, _, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, .enterMutLoan rfl rfl hd h₁, h₂, h₃⟩))
  | enterShrLoan he hp _ h' _ =>
    subst he hp hk
    rcases placeProj_immut_loanSplit h' with ⟨ss, h⟩ | ⟨P₂, P₃, Pi₂, Pi₃, α, τ_r, ss, rfl, rfl, h, h''⟩
    · exact .inr (.inr (.inl ⟨[], _, [], _, _, _, ss, rfl, rfl, .base rfl rfl, h⟩))
    · exact .inr (.inr (.inr ⟨[], P₂, P₃, [], Pi₂, Pi₃, _, _, α, τ_r, ss, rfl, rfl, .base rfl rfl, h, h''⟩))
  | enterResLoan he hp hα _ _ ih =>
    subst he hp
    rcases ih hk with h | ⟨P₁, P₂, Pi₁, Pi₂, α, τ_r, rfl, rfl, h₁, h₂⟩ |
      ⟨P₁, P₂, Pi₁, Pi₂, a, τ_l, ss, rfl, rfl, h₁, h₂⟩ | ⟨P₁, P₂, P₃, Pi₁, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, h₁, h₂, h₃⟩
    · exact .inl h
    · exact .inr (.inl ⟨P₁, P₂, _, Pi₂, α, τ_r, rfl, rfl, (.enterResLoan rfl rfl hα (.inl (by simp)) h₁), h₂⟩)
    · exact .inr (.inr (.inl ⟨P₁, P₂, _, Pi₂, a, τ_l, ss, rfl, rfl, (.enterResLoan rfl rfl hα (.inl (by simp)) h₁), h₂⟩))
    · exact .inr (.inr (.inr ⟨P₁, P₂, P₃, _, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, (.enterResLoan rfl rfl hα (.inl (by simp)) h₁), h₂, h₃⟩))
  | fieldTuple he hp hp' hi _ ih =>
    subst he hp hp'
    rcases ih hk with h | ⟨P₁, P₂, Pi₁, Pi₂, α, τ_r, rfl, rfl, h₁, h₂⟩ |
      ⟨P₁, P₂, Pi₁, Pi₂, a, τ_l, ss, rfl, rfl, h₁, h₂⟩ | ⟨P₁, P₂, P₃, Pi₁, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, h₁, h₂, h₃⟩
    · exact .inl fun _ => h
    · exact .inr (.inl ⟨_, P₂, _, Pi₂, α, τ_r, rfl, rfl, .fieldTuple rfl rfl rfl hi h₁, h₂⟩)
    · exact .inr (.inr (.inl ⟨_, P₂, _, Pi₂, a, τ_l, ss, rfl, rfl, .fieldTuple rfl rfl rfl hi h₁, h₂⟩))
    · exact .inr (.inr (.inr ⟨_, P₂, P₃, _, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, .fieldTuple rfl rfl rfl hi h₁, h₂, h₃⟩))
  | fieldCons he hp hp' hf _ ih =>
    subst he hp hp'
    rcases ih hk with h | ⟨P₁, P₂, Pi₁, Pi₂, α, τ_r, rfl, rfl, h₁, h₂⟩ |
      ⟨P₁, P₂, Pi₁, Pi₂, a, τ_l, ss, rfl, rfl, h₁, h₂⟩ | ⟨P₁, P₂, P₃, Pi₁, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, h₁, h₂, h₃⟩
    · exact .inl fun _ => h
    · exact .inr (.inl ⟨_, P₂, _, Pi₂, α, τ_r, rfl, rfl, .fieldCons rfl rfl rfl hf h₁, h₂⟩)
    · exact .inr (.inr (.inl ⟨_, P₂, _, Pi₂, a, τ_l, ss, rfl, rfl, .fieldCons rfl rfl rfl hf h₁, h₂⟩))
    · exact .inr (.inr (.inr ⟨_, P₂, P₃, _, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, .fieldCons rfl rfl rfl hf h₁, h₂, h₃⟩))

/-! ### The four cases at the level of environments -/

/-- Case 3 (`MatchOwnOk⁺`): the built `MatchOwnOk` with `LoanPathP` — the place up to the first shared loan of its
    path focused at `mut`; after the loan, BC's place rules at `immut` without Deref-SharedBorrow. -/
def MatchOwnOkP (ok : LftCtx → Env → Place → Capa → Ty → Path → Prop) (Γ : LftCtx) (Ω : Env) (p : Place)
    (π : Path) (τ : Ty) : Prop :=
  ∃ (π₁ : Path) (a : Option LftVar) (τ_l : Ty) (ss : List SStepG),
    π = ⟨π₁.pos, π₁.projs ++ PathElem.loan :: Env.shrTail Ω π⟩ ∧
    ok Γ Ω ⟨p.var, p.projs.take (p.projs.length - projCount (Env.shrTail Ω π))⟩ .mut (.shrLoan a τ_l) π₁ ∧
    LoanPathP Γ τ_l (p.projs.drop (p.projs.length - projCount (Env.shrTail Ω π))) (Env.shrTail Ω π) τ ss

/-- Case 4: the place up to the first shared loan focused at `mut`, a `LoanPathP` to a shared reference, its
    `deref`, and an inner projection below it. -/
def MatchLoanRefOk (ok : LftCtx → Env → Place → Capa → Ty → Path → Prop) (Γ : LftCtx) (Ω : Env) (p : Place)
    (π : Path) (τ : Ty) : Prop :=
  ∃ (P₁ P₂ P₃ : List Proj) (π₁ : Path) (Pi₂ Pi₃ : PathElems) (a : Option LftVar) (τ_l : Ty) (α : Lifetime)
    (τ_r : Ty) (ss : List SStepG) (ns : List NStep),
    p.projs = P₁ ++ P₂ ++ Proj.deref :: P₃ ∧ π = ⟨π₁.pos, π₁.projs ++ PathElem.loan :: (Pi₂ ++ PathElem.deref :: Pi₃)⟩ ∧
    ok Γ Ω ⟨p.var, P₁⟩ .mut (.shrLoan a τ_l) π₁ ∧
    LoanPathP Γ τ_l P₂ Pi₂ (.shrBorrow (some (LftVar.free α)) τ_r) ss ∧ InnerPath Γ τ_r P₃ Pi₃ τ ns

/-- `_tail`: after a prefix at `mut` to a shared loan, `shrTail` is what follows the loan. -/
theorem shrTail_of_mut {Γ : LftCtx} {Ω : Env} {i : Nat} {τ₀ τ_l : Ty} {a : Option LftVar} {P₁ : List Proj}
    {Pi₁ Q : PathElems} (hl : Ω.lookup i = some τ₀) (h : Ty.PlaceProj Γ τ₀ P₁ .mut (.shrLoan a τ_l) Pi₁) :
    Env.shrTail Ω ⟨i, Pi₁ ++ PathElem.loan :: Q⟩ = Q := by
  simp [Env.shrTail, hl, afterShr_of_mut (Q := Q) h]

/-- The SPLIT: every `immut` place derivation is in one of the four cases. -/
theorem placeProj_immut_cases (D : DeclCtx) {Γ : LftCtx} {Ω : Env} {p : Place} {τ : Ty} {π : Path}
    (hp : Env.PlaceProj Γ Ω p .immut τ π) :
    Env.NoShrAt Ω π ∨ MatchShrOk Env.PlaceProj D Γ Ω p π τ ∨ MatchOwnOkP Env.PlaceProj Γ Ω p π τ ∨
      MatchLoanRefOk Env.PlaceProj Γ Ω p π τ := by
  obtain @⟨x, P, i, τ₀, Pi, e₁, e₂, hx, hl, h⟩ := hp
  subst e₁ e₂
  rcases placeProj_immut_split_ty h with h | ⟨P₁, P₂, Pi₁, Pi₂, α, τ_r, rfl, rfl, h₁, h₂⟩ |
    ⟨P₁, P₂, Pi₁, Pi₂, a, τ_l, ss, rfl, rfl, h₁, h₂⟩ | ⟨P₁, P₂, P₃, Pi₁, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, rfl, rfl, h₁, h₂, h₃⟩
  · refine .inl fun τ' hl' => ?_
    rw [hl] at hl'
    cases hl'
    exact h
  · exact .inr (.inl (matchShrOk_of_placeProj (π₁ := ⟨i, Pi₁⟩) rfl rfl (.base rfl rfl hx hl h₁) h₂))
  · refine .inr (.inr (.inl ⟨⟨i, Pi₁⟩, a, τ_l, ss, ?_⟩))
    have ht := shrTail_of_mut (Q := Pi₂) hl h₁
    have hc : projCount Pi₂ = P₂.length := h₂.length_eq.symm
    have hk : (P₁ ++ P₂).length - P₂.length = P₁.length := by simp
    simp only [ht, hc, hk, List.take_left', List.drop_left']
    exact ⟨trivial, .base rfl rfl hx hl h₁, h₂⟩
  · obtain ⟨ns, h₃⟩ := innerPath_of_placeProj h₃
    exact .inr (.inr (.inr ⟨P₁, P₂, P₃, ⟨i, Pi₁⟩, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, ns, rfl, rfl,
      .base rfl rfl hx hl h₁, h₂, h₃⟩))

end BorrowCheck.BL.RulesI
