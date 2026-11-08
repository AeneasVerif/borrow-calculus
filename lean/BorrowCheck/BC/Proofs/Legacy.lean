/-
  BorrowCheck.BC.Proofs.Legacy — legacy eliminators for the place judgements and
  compatibility.

  The definition layer states `Read`, `Write`, `Access`, `EnvRead`, `EnvWrite`,
  `EnvAccess` and `Compat` as in the reference (no useless equality premises,
  the field rules index the list directly, …). The proofs were written against
  an earlier presentation of these rules. The theorems below are eliminators in
  that earlier presentation (one minor premise per rule, with the former
  premises), proved from the current definitions and registered as the default
  `induction` / `cases` eliminators (`@[induction_eliminator]`,
  `@[cases_eliminator]`), so that the case analyses of the proofs keep their
  shape. They only change how the proofs *eliminate* the judgements: the
  judgements themselves are the ones of the definition layer. Premises that the
  current rules have and the former ones lacked are passed last (after the
  induction hypotheses). The `…Old` lemmas build a judgement from the former
  premises.
-/
module

public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.StrongReorganization

@[expose] public section

namespace BorrowCheck.BC

/-! ### `Read` -/

theorem Read.fieldTupleOld {v τ τ' : Value} {τs : List Value} {i : Nat}
    {projs Pi : PathElems} (he : v = .tuple τs) (hl : τs[i]? = some τ)
    (hp : projs = .field i :: Pi) (hr : Read τ Pi τ') : Read v projs τ' := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldTuple he hp hi hr

theorem Read.fieldConsOld {v τ' υ_f : Value} {T : String} {n : Nat}
    {τs υs : List Value} {f : Nat} {projs Pi : PathElems}
    (he : v = .cons T n τs υs) (hl : υs[f]? = some υ_f)
    (hp : projs = .field f :: Pi) (hr : Read υ_f Pi τ') : Read v projs τ' := by
  obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldCons he hp hf hr

theorem Read.baseOld {τ τ' : Value} {projs : PathElems} (hp : projs = [])
    (he : τ' = τ) : Read τ projs τ' := by
  subst he
  exact .base hp

/-- `Read`, eliminated with its former rules. -/
@[induction_eliminator]
theorem Read.legacyRec {motive : (v : Value) → (π : PathElems) → (v' : Value) →
      Read v π v' → Prop}
    (base : ∀ {τ τ' : Value} {projs : PathElems} (hp : projs = []) (he : τ' = τ),
      motive τ projs τ' (.baseOld hp he))
    (derefBox : ∀ {v τ' τ : Value} {projs Pi : PathElems} (he : v = .box τ)
      (hp : projs = .deref :: Pi) (hr : Read τ Pi τ'),
      motive τ Pi τ' hr → motive v projs τ' (.derefBox he hp hr))
    (derefMutBorrow : ∀ {v τ' : Value} {α : Option Lifetime} {τ_p τ_c : Value}
      {projs Pi : PathElems} (he : v = .mutBorrow α τ_p τ_c)
      (hp : projs = .deref :: Pi) (hr : Read τ_c Pi τ'),
      motive τ_c Pi τ' hr → motive v projs τ' (.derefMutBorrow he hp hr))
    (mutLoan : ∀ {v τ' τ : Value} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .mutLoan α τ) (hp : projs = .loan :: Pi) (hr : Read τ Pi τ'),
      motive τ Pi τ' hr → motive v projs τ' (.mutLoan he hp hr))
    (derefShrBorrow : ∀ {v τ' τ : Value} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrBorrow α τ) (hp : projs = .deref :: Pi) (hr : Read τ Pi τ'),
      motive τ Pi τ' hr → motive v projs τ' (.derefShrBorrow he hp hr))
    (shrLoan : ∀ {v τ' τ : Value} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrLoan α τ) (hp : projs = .loan :: Pi) (hr : Read τ Pi τ'),
      motive τ Pi τ' hr → motive v projs τ' (.shrLoan he hp hr))
    (resLoan : ∀ {v τ' τ_p τ_c τ_f : Value} {α β : Option Lifetime}
      {projs Pi : PathElems} (he : v = .resLoan α τ_p τ_c β τ_f)
      (hp : projs = .loan :: Pi) (hr : Read τ_c Pi τ'),
      motive τ_c Pi τ' hr → motive v projs τ' (.resLoan he hp hr))
    (fieldTuple : ∀ {v τ τ' : Value} {τs : List Value} {i : Nat} {projs Pi : PathElems}
      (he : v = .tuple τs) (hl : τs[i]? = some τ) (hp : projs = .field i :: Pi)
      (hr : Read τ Pi τ'),
      motive τ Pi τ' hr → motive v projs τ' (.fieldTupleOld he hl hp hr))
    (fieldCons : ∀ {v τ' υ_f : Value} {T : String} {n : Nat} {τs υs : List Value}
      {f : Nat} {projs Pi : PathElems} (he : v = .cons T n τs υs)
      (hl : υs[f]? = some υ_f) (hp : projs = .field f :: Pi) (hr : Read υ_f Pi τ'),
      motive υ_f Pi τ' hr → motive v projs τ' (.fieldConsOld he hl hp hr))
    {v : Value} {π : PathElems} {v' : Value} (h : Read v π v') : motive v π v' h := by
  induction h using Read.rec with
  | base hp => exact base hp rfl
  | derefBox he hp hr ih => exact derefBox he hp hr ih
  | derefMutBorrow he hp hr ih => exact derefMutBorrow he hp hr ih
  | derefShrBorrow he hp hr ih => exact derefShrBorrow he hp hr ih
  | mutLoan he hp hr ih => exact mutLoan he hp hr ih
  | shrLoan he hp hr ih => exact shrLoan he hp hr ih
  | resLoan he hp hr ih => exact resLoan he hp hr ih
  | fieldTuple he hp hf hr ih => exact fieldTuple he (List.getElem?_eq_getElem hf) hp hr ih
  | fieldCons he hp hf hr ih => exact fieldCons he (List.getElem?_eq_getElem hf) hp hr ih

/-- `Read`, analysed by cases with its former rules. -/
@[cases_eliminator]
theorem Read.legacyCases {motive : (v : Value) → (π : PathElems) → (v' : Value) →
      Read v π v' → Prop}
    (base : ∀ {τ τ' : Value} {projs : PathElems} (hp : projs = []) (he : τ' = τ),
      motive τ projs τ' (.baseOld hp he))
    (derefBox : ∀ {v τ' τ : Value} {projs Pi : PathElems} (he : v = .box τ)
      (hp : projs = .deref :: Pi) (hr : Read τ Pi τ'),
      motive v projs τ' (.derefBox he hp hr))
    (derefMutBorrow : ∀ {v τ' : Value} {α : Option Lifetime} {τ_p τ_c : Value}
      {projs Pi : PathElems} (he : v = .mutBorrow α τ_p τ_c)
      (hp : projs = .deref :: Pi) (hr : Read τ_c Pi τ'),
      motive v projs τ' (.derefMutBorrow he hp hr))
    (mutLoan : ∀ {v τ' τ : Value} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .mutLoan α τ) (hp : projs = .loan :: Pi) (hr : Read τ Pi τ'),
      motive v projs τ' (.mutLoan he hp hr))
    (derefShrBorrow : ∀ {v τ' τ : Value} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrBorrow α τ) (hp : projs = .deref :: Pi) (hr : Read τ Pi τ'),
      motive v projs τ' (.derefShrBorrow he hp hr))
    (shrLoan : ∀ {v τ' τ : Value} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrLoan α τ) (hp : projs = .loan :: Pi) (hr : Read τ Pi τ'),
      motive v projs τ' (.shrLoan he hp hr))
    (resLoan : ∀ {v τ' τ_p τ_c τ_f : Value} {α β : Option Lifetime}
      {projs Pi : PathElems} (he : v = .resLoan α τ_p τ_c β τ_f)
      (hp : projs = .loan :: Pi) (hr : Read τ_c Pi τ'),
      motive v projs τ' (.resLoan he hp hr))
    (fieldTuple : ∀ {v τ τ' : Value} {τs : List Value} {i : Nat} {projs Pi : PathElems}
      (he : v = .tuple τs) (hl : τs[i]? = some τ) (hp : projs = .field i :: Pi)
      (hr : Read τ Pi τ'),
      motive v projs τ' (.fieldTupleOld he hl hp hr))
    (fieldCons : ∀ {v τ' υ_f : Value} {T : String} {n : Nat} {τs υs : List Value}
      {f : Nat} {projs Pi : PathElems} (he : v = .cons T n τs υs)
      (hl : υs[f]? = some υ_f) (hp : projs = .field f :: Pi) (hr : Read υ_f Pi τ'),
      motive v projs τ' (.fieldConsOld he hl hp hr))
    {v : Value} {π : PathElems} {v' : Value} (h : Read v π v') : motive v π v' h := by
  cases h using Read.casesOn with
  | base hp => exact base hp rfl
  | derefBox he hp hr => exact derefBox he hp hr
  | derefMutBorrow he hp hr => exact derefMutBorrow he hp hr
  | derefShrBorrow he hp hr => exact derefShrBorrow he hp hr
  | mutLoan he hp hr => exact mutLoan he hp hr
  | shrLoan he hp hr => exact shrLoan he hp hr
  | resLoan he hp hr => exact resLoan he hp hr
  | fieldTuple he hp hf hr => exact fieldTuple he (List.getElem?_eq_getElem hf) hp hr
  | fieldCons he hp hf hr => exact fieldCons he (List.getElem?_eq_getElem hf) hp hr

/-! ### `Write` -/

theorem Write.baseOld {τ τ_n out : Value} {projs : PathElems} (hp : projs = [])
    (ho : out = τ_n) : Write τ projs τ_n out := by
  subst ho
  exact .base hp

theorem Write.fieldTupleOld {v τ_n out τ τ' : Value} {τs : List Value} {i : Nat}
    {projs Pi : PathElems} (he : v = .tuple τs) (hl : τs[i]? = some τ)
    (hp : projs = .field i :: Pi) (ho : out = .tuple (τs.set i τ'))
    (hw : Write τ Pi τ_n τ') : Write v projs τ_n out := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldTuple he hp ho hi hw

theorem Write.fieldConsOld {v τ_n out υ_f υ' : Value} {T : String} {n : Nat}
    {τs υs : List Value} {f : Nat} {projs Pi : PathElems}
    (he : v = .cons T n τs υs) (hl : υs[f]? = some υ_f) (hp : projs = .field f :: Pi)
    (ho : out = .cons T n τs (υs.set f υ')) (hw : Write υ_f Pi τ_n υ') :
    Write v projs τ_n out := by
  obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldCons he hp ho hf hw

/-- `Write`, eliminated with its former rules. -/
@[induction_eliminator]
theorem Write.legacyRec {motive : (v : Value) → (π : PathElems) → (τ_n out : Value) →
      Write v π τ_n out → Prop}
    (base : ∀ {τ τ_n out : Value} {projs : PathElems} (hp : projs = [])
      (ho : out = τ_n), motive τ projs τ_n out (.baseOld hp ho))
    (derefBox : ∀ {v τ_n out τ τ' : Value} {projs Pi : PathElems} (he : v = .box τ)
      (hp : projs = .deref :: Pi) (ho : out = .box τ') (hw : Write τ Pi τ_n τ'),
      motive τ Pi τ_n τ' hw → motive v projs τ_n out (.derefBox he hp ho hw))
    (derefMutBorrow : ∀ {v τ_n out : Value} {α : Option Lifetime} {τ_p τ_c τ'_c : Value}
      {projs Pi : PathElems} (he : v = .mutBorrow α τ_p τ_c) (hp : projs = .deref :: Pi)
      (ho : out = .mutBorrow α τ_p τ'_c) (hw : Write τ_c Pi τ_n τ'_c),
      motive τ_c Pi τ_n τ'_c hw → motive v projs τ_n out (.derefMutBorrow he hp ho hw))
    (mutLoan : ∀ {v τ_n out τ τ' : Value} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .mutLoan α τ) (hp : projs = .loan :: Pi) (ho : out = .mutLoan α τ')
      (hw : Write τ Pi τ_n τ'),
      motive τ Pi τ_n τ' hw → motive v projs τ_n out (.mutLoan he hp ho hw))
    (derefShrBorrow : ∀ {v τ_n out τ τ' : Value} {α : Option Lifetime}
      {projs Pi : PathElems} (he : v = .shrBorrow α τ) (hp : projs = .deref :: Pi)
      (ho : out = .shrBorrow α τ') (hw : Write τ Pi τ_n τ'),
      motive τ Pi τ_n τ' hw → motive v projs τ_n out (.derefShrBorrow he hp ho hw))
    (shrLoan : ∀ {v τ_n out τ τ' : Value} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrLoan α τ) (hp : projs = .loan :: Pi) (ho : out = .shrLoan α τ')
      (hw : Write τ Pi τ_n τ'),
      motive τ Pi τ_n τ' hw → motive v projs τ_n out (.shrLoan he hp ho hw))
    (resLoan : ∀ {v τ_n out τ_p τ_c τ'_c τ_f : Value} {α β : Option Lifetime}
      {projs Pi : PathElems} (he : v = .resLoan α τ_p τ_c β τ_f)
      (hp : projs = .loan :: Pi) (ho : out = .resLoan α τ_p τ'_c β τ_f)
      (hw : Write τ_c Pi τ_n τ'_c),
      motive τ_c Pi τ_n τ'_c hw → motive v projs τ_n out (.resLoan he hp ho hw))
    (fieldTuple : ∀ {v τ_n out τ τ' : Value} {τs : List Value} {i : Nat}
      {projs Pi : PathElems} (he : v = .tuple τs) (hl : τs[i]? = some τ)
      (hp : projs = .field i :: Pi) (ho : out = .tuple (τs.set i τ'))
      (hw : Write τ Pi τ_n τ'),
      motive τ Pi τ_n τ' hw → motive v projs τ_n out (.fieldTupleOld he hl hp ho hw))
    (fieldCons : ∀ {v τ_n out υ_f υ' : Value} {T : String} {n : Nat}
      {τs υs : List Value} {f : Nat} {projs Pi : PathElems}
      (he : v = .cons T n τs υs) (hl : υs[f]? = some υ_f) (hp : projs = .field f :: Pi)
      (ho : out = .cons T n τs (υs.set f υ')) (hw : Write υ_f Pi τ_n υ'),
      motive υ_f Pi τ_n υ' hw → motive v projs τ_n out (.fieldConsOld he hl hp ho hw))
    {v : Value} {π : PathElems} {τ_n out : Value} (h : Write v π τ_n out) :
    motive v π τ_n out h := by
  induction h using Write.rec with
  | base hp => exact base hp rfl
  | derefBox he hp ho hw ih => exact derefBox he hp ho hw ih
  | derefMutBorrow he hp ho hw ih => exact derefMutBorrow he hp ho hw ih
  | derefShrBorrow he hp ho hw ih => exact derefShrBorrow he hp ho hw ih
  | mutLoan he hp ho hw ih => exact mutLoan he hp ho hw ih
  | shrLoan he hp ho hw ih => exact shrLoan he hp ho hw ih
  | resLoan he hp ho hw ih => exact resLoan he hp ho hw ih
  | fieldTuple he hp ho hf hw ih =>
      exact fieldTuple he (List.getElem?_eq_getElem hf) hp ho hw ih
  | fieldCons he hp ho hf hw ih =>
      exact fieldCons he (List.getElem?_eq_getElem hf) hp ho hw ih

/-- `Write`, analysed by cases with its former rules. -/
@[cases_eliminator]
theorem Write.legacyCases {motive : (v : Value) → (π : PathElems) → (τ_n out : Value) →
      Write v π τ_n out → Prop}
    (base : ∀ {τ τ_n out : Value} {projs : PathElems} (hp : projs = [])
      (ho : out = τ_n), motive τ projs τ_n out (.baseOld hp ho))
    (derefBox : ∀ {v τ_n out τ τ' : Value} {projs Pi : PathElems} (he : v = .box τ)
      (hp : projs = .deref :: Pi) (ho : out = .box τ') (hw : Write τ Pi τ_n τ'),
      motive v projs τ_n out (.derefBox he hp ho hw))
    (derefMutBorrow : ∀ {v τ_n out : Value} {α : Option Lifetime} {τ_p τ_c τ'_c : Value}
      {projs Pi : PathElems} (he : v = .mutBorrow α τ_p τ_c) (hp : projs = .deref :: Pi)
      (ho : out = .mutBorrow α τ_p τ'_c) (hw : Write τ_c Pi τ_n τ'_c),
      motive v projs τ_n out (.derefMutBorrow he hp ho hw))
    (mutLoan : ∀ {v τ_n out τ τ' : Value} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .mutLoan α τ) (hp : projs = .loan :: Pi) (ho : out = .mutLoan α τ')
      (hw : Write τ Pi τ_n τ'),
      motive v projs τ_n out (.mutLoan he hp ho hw))
    (derefShrBorrow : ∀ {v τ_n out τ τ' : Value} {α : Option Lifetime}
      {projs Pi : PathElems} (he : v = .shrBorrow α τ) (hp : projs = .deref :: Pi)
      (ho : out = .shrBorrow α τ') (hw : Write τ Pi τ_n τ'),
      motive v projs τ_n out (.derefShrBorrow he hp ho hw))
    (shrLoan : ∀ {v τ_n out τ τ' : Value} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrLoan α τ) (hp : projs = .loan :: Pi) (ho : out = .shrLoan α τ')
      (hw : Write τ Pi τ_n τ'),
      motive v projs τ_n out (.shrLoan he hp ho hw))
    (resLoan : ∀ {v τ_n out τ_p τ_c τ'_c τ_f : Value} {α β : Option Lifetime}
      {projs Pi : PathElems} (he : v = .resLoan α τ_p τ_c β τ_f)
      (hp : projs = .loan :: Pi) (ho : out = .resLoan α τ_p τ'_c β τ_f)
      (hw : Write τ_c Pi τ_n τ'_c),
      motive v projs τ_n out (.resLoan he hp ho hw))
    (fieldTuple : ∀ {v τ_n out τ τ' : Value} {τs : List Value} {i : Nat}
      {projs Pi : PathElems} (he : v = .tuple τs) (hl : τs[i]? = some τ)
      (hp : projs = .field i :: Pi) (ho : out = .tuple (τs.set i τ'))
      (hw : Write τ Pi τ_n τ'),
      motive v projs τ_n out (.fieldTupleOld he hl hp ho hw))
    (fieldCons : ∀ {v τ_n out υ_f υ' : Value} {T : String} {n : Nat}
      {τs υs : List Value} {f : Nat} {projs Pi : PathElems}
      (he : v = .cons T n τs υs) (hl : υs[f]? = some υ_f) (hp : projs = .field f :: Pi)
      (ho : out = .cons T n τs (υs.set f υ')) (hw : Write υ_f Pi τ_n υ'),
      motive v projs τ_n out (.fieldConsOld he hl hp ho hw))
    {v : Value} {π : PathElems} {τ_n out : Value} (h : Write v π τ_n out) :
    motive v π τ_n out h := by
  cases h using Write.casesOn with
  | base hp => exact base hp rfl
  | derefBox he hp ho hw => exact derefBox he hp ho hw
  | derefMutBorrow he hp ho hw => exact derefMutBorrow he hp ho hw
  | derefShrBorrow he hp ho hw => exact derefShrBorrow he hp ho hw
  | mutLoan he hp ho hw => exact mutLoan he hp ho hw
  | shrLoan he hp ho hw => exact shrLoan he hp ho hw
  | resLoan he hp ho hw => exact resLoan he hp ho hw
  | fieldTuple he hp ho hf hw => exact fieldTuple he (List.getElem?_eq_getElem hf) hp ho hw
  | fieldCons he hp ho hf hw => exact fieldCons he (List.getElem?_eq_getElem hf) hp ho hw

/-! ### `EnvRead`, `EnvWrite` -/

theorem EnvRead.baseOld {Ω : Env} {π : Path} {τ' τ : Value}
    (hl : Ω.lookup π.pos = some τ) (hr : Read τ π.projs τ') : EnvRead Ω π τ' :=
  .base rfl hl hr

/-- `EnvRead`, analysed by cases with its former rule. -/
@[cases_eliminator]
theorem EnvRead.legacyCases {Ω : Env} {π : Path} {τ' : Value}
    {motive : EnvRead Ω π τ' → Prop}
    (base : ∀ {τ : Value} (hl : Ω.lookup π.pos = some τ) (hr : Read τ π.projs τ'),
      motive (.baseOld hl hr))
    (h : EnvRead Ω π τ') : motive h := by
  match h with
  | .base hπ hl hr =>
      subst hπ
      exact base hl hr

theorem EnvWrite.baseOld {Ω Ω' : Env} {π : Path} {τ_n τ τ' : Value}
    (hl : Ω.lookup π.pos = some τ) (hw : Write τ π.projs τ_n τ')
    (he : Ω' = Ω.update π.pos τ') : EnvWrite Ω π τ_n Ω' :=
  .base rfl he hl hw

/-- `EnvWrite`, analysed by cases with its former rule. -/
@[cases_eliminator]
theorem EnvWrite.legacyCases {Ω : Env} {π : Path} {τ_n : Value} {Ω' : Env}
    {motive : EnvWrite Ω π τ_n Ω' → Prop}
    (base : ∀ {τ τ' : Value} (hl : Ω.lookup π.pos = some τ)
      (hw : Write τ π.projs τ_n τ') (he : Ω' = Ω.update π.pos τ'),
      motive (.baseOld hl hw he))
    (h : EnvWrite Ω π τ_n Ω') : motive h := by
  match h with
  | .base hπ he hl hw =>
      subst hπ
      exact base hl hw he

/-! ### `Access`, `EnvAccess` -/

theorem Access.baseOld {Γ : LftCtx} {τ τ' : Value} {ps : List Proj} {ps' : PathElems}
    {k : Capa} (hp : ps = []) (he : τ' = τ) (hp' : ps' = []) : Access Γ τ ps k τ' ps' := by
  subst he
  exact .base hp hp'

private theorem Access.capa_mem_iff {k : Capa} :
    k ∈ ({Capa.mut, .immut, .noShrDeref} : Finset Capa) ↔
      k = .mut ∨ k = .immut ∨ k = .noShrDeref := by
  simp

theorem Access.derefMutBorrowOld {Γ : LftCtx} {v τ' : Value} {α : Lifetime}
    {τ_p τ_c : Value} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .mutBorrow (some α) τ_p τ_c) (hp : ps = Proj.deref :: P)
    (hp' : ps' = PathElem.deref :: Pi)
    (hk : k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
      ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
    (ha : Access Γ τ_c P k τ' Pi) : Access Γ v ps k τ' ps' := by
  refine .derefMutBorrow he hp hp' ha ?_
  rcases hk with hk | hk | hk | hk
  · exact Or.inl (Access.capa_mem_iff.mpr (Or.inl hk))
  · exact Or.inl (Access.capa_mem_iff.mpr (Or.inr (Or.inl hk)))
  · exact Or.inl (Access.capa_mem_iff.mpr (Or.inr (Or.inr hk)))
  · exact Or.inr hk

theorem Access.derefSharedBorrowOld {Γ : LftCtx} {v τ' τ : Value} {α : Lifetime}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .shrBorrow (some α) τ) (hp : ps = Proj.deref :: P)
    (hp' : ps' = PathElem.deref :: Pi)
    (hk : k = .immut ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
    (ha : Access Γ τ P k τ' Pi) : Access Γ v ps k τ' ps' :=
  .derefSharedBorrow he hp hp' ha hk

theorem Access.enterMutableLoanOld {Γ : LftCtx} {v τ' τ : Value} {α : Option Lifetime}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa} (he : v = .mutLoan α τ)
    (hd : LftDead Γ α) (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi)
    (ha : Access Γ τ P k τ' Pi) : Access Γ v ps k τ' ps' := by
  subst hp
  exact .enterMutableLoan he hp' hd ha

theorem Access.enterSharedLoanOld {Γ : LftCtx} {v τ' τ : Value} {ρ : Option Lifetime}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa} (he : v = .shrLoan ρ τ)
    (hk : k ≠ .mut) (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi)
    (ha : Access Γ τ P k τ' Pi) : Access Γ v ps k τ' ps' := by
  subst hp
  exact .enterSharedLoan he hp' hk ha

theorem Access.enterReservedLoanOld {Γ : LftCtx} {v τ' τ_p τ_c τ_f : Value}
    {α β : Option Lifetime} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .resLoan α τ_p τ_c β τ_f) (hl : LftLiveNonempty Γ α)
    (hk : k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
      ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α)
    (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi) (ha : Access Γ τ_c P k τ' Pi) :
    Access Γ v ps k τ' ps' := by
  subst hp
  refine .enterReservedLoan he hp' hl ?_ ha
  rcases hk with hk | hk | hk | hk
  · exact Or.inl (Access.capa_mem_iff.mpr (Or.inl hk))
  · exact Or.inl (Access.capa_mem_iff.mpr (Or.inr (Or.inl hk)))
  · exact Or.inl (Access.capa_mem_iff.mpr (Or.inr (Or.inr hk)))
  · exact Or.inr hk

theorem Access.fieldTupleOld {Γ : LftCtx} {v τ τ' : Value} {τs : List Value} {i : Nat}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa} (he : v = .tuple τs)
    (hl : τs[i]? = some τ) (hp : ps = Proj.field i :: P)
    (hp' : ps' = PathElem.field i :: Pi) (ha : Access Γ τ P k τ' Pi) :
    Access Γ v ps k τ' ps' := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldTuple he hp hp' hi ha

theorem Access.fieldConsOld {Γ : LftCtx} {v τ' τ_f : Value} {T : String} {n : Nat}
    {τs τs_f : List Value} {f : Nat} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .cons T n τs τs_f) (hl : τs_f[f]? = some τ_f)
    (hp : ps = Proj.consField T n f :: P) (hp' : ps' = PathElem.field f :: Pi)
    (ha : Access Γ τ_f P k τ' Pi) : Access Γ v ps k τ' ps' := by
  obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldCons he hp hp' hf ha

private theorem Access.capa_old {k : Capa} {Q : Prop}
    (hk : k ∈ ({Capa.mut, .immut, .noShrDeref} : Finset Capa) ∨ Q) :
    k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨ Q := by
  rcases hk with hk | hk
  · rcases Access.capa_mem_iff.mp hk with hk | hk | hk
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
  · exact Or.inr (Or.inr (Or.inr hk))

/-- `Access`, eliminated with its former rules. -/
@[induction_eliminator]
theorem Access.legacyRec {Γ : LftCtx}
    {motive : (v : Value) → (ps : List Proj) → (k : Capa) → (τ' : Value) →
      (ps' : PathElems) → Access Γ v ps k τ' ps' → Prop}
    (base : ∀ {τ τ' : Value} {ps : List Proj} {ps' : PathElems} {k : Capa}
      (hp : ps = []) (he : τ' = τ) (hp' : ps' = []),
      motive τ ps k τ' ps' (.baseOld hp he hp'))
    (derefBox : ∀ {v τ' τ : Value} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .box τ) (hp : ps = Proj.deref :: P) (hp' : ps' = PathElem.deref :: Pi)
      (ha : Access Γ τ P k τ' Pi),
      motive τ P k τ' Pi ha → motive v ps k τ' ps' (.derefBox he hp hp' ha))
    (derefMutBorrow : ∀ {v τ' : Value} {α : Lifetime} {τ_p τ_c : Value}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .mutBorrow (some α) τ_p τ_c) (hp : ps = Proj.deref :: P)
      (hp' : ps' = PathElem.deref :: Pi)
      (hk : k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
        ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
      (ha : Access Γ τ_c P k τ' Pi),
      motive τ_c P k τ' Pi ha →
        motive v ps k τ' ps' (.derefMutBorrowOld he hp hp' hk ha))
    (derefSharedBorrow : ∀ {v τ' τ : Value} {α : Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .shrBorrow (some α) τ) (hp : ps = Proj.deref :: P)
      (hp' : ps' = PathElem.deref :: Pi)
      (hk : k = .immut ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
      (ha : Access Γ τ P k τ' Pi),
      motive τ P k τ' Pi ha →
        motive v ps k τ' ps' (.derefSharedBorrowOld he hp hp' hk ha))
    (enterMutableLoan : ∀ {v τ' τ : Value} {α : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .mutLoan α τ) (hd : LftDead Γ α) (hp : ps = P)
      (hp' : ps' = PathElem.loan :: Pi) (ha : Access Γ τ P k τ' Pi),
      motive τ P k τ' Pi ha →
        motive v ps k τ' ps' (.enterMutableLoanOld he hd hp hp' ha))
    (enterSharedLoan : ∀ {v τ' τ : Value} {ρ : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .shrLoan ρ τ) (hk : k ≠ .mut) (hp : ps = P)
      (hp' : ps' = PathElem.loan :: Pi) (ha : Access Γ τ P k τ' Pi),
      motive τ P k τ' Pi ha →
        motive v ps k τ' ps' (.enterSharedLoanOld he hk hp hp' ha))
    (enterReservedLoan : ∀ {v τ' τ_p τ_c τ_f : Value} {α β : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .resLoan α τ_p τ_c β τ_f) (hl : LftLiveNonempty Γ α)
      (hk : k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
        ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α)
      (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi) (ha : Access Γ τ_c P k τ' Pi),
      motive τ_c P k τ' Pi ha →
        motive v ps k τ' ps' (.enterReservedLoanOld he hl hk hp hp' ha))
    (fieldTuple : ∀ {v τ τ' : Value} {τs : List Value} {i : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .tuple τs) (hl : τs[i]? = some τ) (hp : ps = Proj.field i :: P)
      (hp' : ps' = PathElem.field i :: Pi) (ha : Access Γ τ P k τ' Pi),
      motive τ P k τ' Pi ha → motive v ps k τ' ps' (.fieldTupleOld he hl hp hp' ha))
    (fieldCons : ∀ {v τ' τ_f : Value} {T : String} {n : Nat}
      {τs τs_f : List Value} {f : Nat} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .cons T n τs τs_f) (hl : τs_f[f]? = some τ_f)
      (hp : ps = Proj.consField T n f :: P) (hp' : ps' = PathElem.field f :: Pi)
      (ha : Access Γ τ_f P k τ' Pi),
      motive τ_f P k τ' Pi ha → motive v ps k τ' ps' (.fieldConsOld he hl hp hp' ha))
    {v : Value} {ps : List Proj} {k : Capa} {τ' : Value} {ps' : PathElems}
    (h : Access Γ v ps k τ' ps') : motive v ps k τ' ps' h := by
  induction h using Access.rec with
  | base hp hp' => exact base hp rfl hp'
  | derefBox he hp hp' ha ih => exact derefBox he hp hp' ha ih
  | derefMutBorrow he hp hp' ha hk ih =>
      exact derefMutBorrow he hp hp' (Access.capa_old hk) ha ih
  | derefSharedBorrow he hp hp' ha hk ih => exact derefSharedBorrow he hp hp' hk ha ih
  | enterMutableLoan he hp' hd ha ih => exact enterMutableLoan he hd rfl hp' ha ih
  | enterSharedLoan he hp' hk ha ih => exact enterSharedLoan he hk rfl hp' ha ih
  | enterReservedLoan he hp' hl hk ha ih =>
      exact enterReservedLoan he hl (Access.capa_old hk) rfl hp' ha ih
  | fieldTuple he hp hp' hi ha ih =>
      exact fieldTuple he (List.getElem?_eq_getElem hi) hp hp' ha ih
  | fieldCons he hp hp' hf ha ih =>
      exact fieldCons he (List.getElem?_eq_getElem hf) hp hp' ha ih

/-- `Access`, analysed by cases with its former rules. -/
@[cases_eliminator]
theorem Access.legacyCases {Γ : LftCtx}
    {motive : (v : Value) → (ps : List Proj) → (k : Capa) → (τ' : Value) →
      (ps' : PathElems) → Access Γ v ps k τ' ps' → Prop}
    (base : ∀ {τ τ' : Value} {ps : List Proj} {ps' : PathElems} {k : Capa}
      (hp : ps = []) (he : τ' = τ) (hp' : ps' = []),
      motive τ ps k τ' ps' (.baseOld hp he hp'))
    (derefBox : ∀ {v τ' τ : Value} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .box τ) (hp : ps = Proj.deref :: P) (hp' : ps' = PathElem.deref :: Pi)
      (ha : Access Γ τ P k τ' Pi), motive v ps k τ' ps' (.derefBox he hp hp' ha))
    (derefMutBorrow : ∀ {v τ' : Value} {α : Lifetime} {τ_p τ_c : Value}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .mutBorrow (some α) τ_p τ_c) (hp : ps = Proj.deref :: P)
      (hp' : ps' = PathElem.deref :: Pi)
      (hk : k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
        ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
      (ha : Access Γ τ_c P k τ' Pi),
      motive v ps k τ' ps' (.derefMutBorrowOld he hp hp' hk ha))
    (derefSharedBorrow : ∀ {v τ' τ : Value} {α : Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .shrBorrow (some α) τ) (hp : ps = Proj.deref :: P)
      (hp' : ps' = PathElem.deref :: Pi)
      (hk : k = .immut ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
      (ha : Access Γ τ P k τ' Pi),
      motive v ps k τ' ps' (.derefSharedBorrowOld he hp hp' hk ha))
    (enterMutableLoan : ∀ {v τ' τ : Value} {α : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .mutLoan α τ) (hd : LftDead Γ α) (hp : ps = P)
      (hp' : ps' = PathElem.loan :: Pi) (ha : Access Γ τ P k τ' Pi),
      motive v ps k τ' ps' (.enterMutableLoanOld he hd hp hp' ha))
    (enterSharedLoan : ∀ {v τ' τ : Value} {ρ : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .shrLoan ρ τ) (hk : k ≠ .mut) (hp : ps = P)
      (hp' : ps' = PathElem.loan :: Pi) (ha : Access Γ τ P k τ' Pi),
      motive v ps k τ' ps' (.enterSharedLoanOld he hk hp hp' ha))
    (enterReservedLoan : ∀ {v τ' τ_p τ_c τ_f : Value} {α β : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .resLoan α τ_p τ_c β τ_f) (hl : LftLiveNonempty Γ α)
      (hk : k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
        ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α)
      (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi) (ha : Access Γ τ_c P k τ' Pi),
      motive v ps k τ' ps' (.enterReservedLoanOld he hl hk hp hp' ha))
    (fieldTuple : ∀ {v τ τ' : Value} {τs : List Value} {i : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .tuple τs) (hl : τs[i]? = some τ) (hp : ps = Proj.field i :: P)
      (hp' : ps' = PathElem.field i :: Pi) (ha : Access Γ τ P k τ' Pi),
      motive v ps k τ' ps' (.fieldTupleOld he hl hp hp' ha))
    (fieldCons : ∀ {v τ' τ_f : Value} {T : String} {n : Nat}
      {τs τs_f : List Value} {f : Nat} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .cons T n τs τs_f) (hl : τs_f[f]? = some τ_f)
      (hp : ps = Proj.consField T n f :: P) (hp' : ps' = PathElem.field f :: Pi)
      (ha : Access Γ τ_f P k τ' Pi),
      motive v ps k τ' ps' (.fieldConsOld he hl hp hp' ha))
    {v : Value} {ps : List Proj} {k : Capa} {τ' : Value} {ps' : PathElems}
    (h : Access Γ v ps k τ' ps') : motive v ps k τ' ps' h := by
  cases h using Access.casesOn with
  | base hp hp' => exact base hp rfl hp'
  | derefBox he hp hp' ha => exact derefBox he hp hp' ha
  | derefMutBorrow he hp hp' ha hk => exact derefMutBorrow he hp hp' (Access.capa_old hk) ha
  | derefSharedBorrow he hp hp' ha hk => exact derefSharedBorrow he hp hp' hk ha
  | enterMutableLoan he hp' hd ha => exact enterMutableLoan he hd rfl hp' ha
  | enterSharedLoan he hp' hk ha => exact enterSharedLoan he hk rfl hp' ha
  | enterReservedLoan he hp' hl hk ha =>
      exact enterReservedLoan he hl (Access.capa_old hk) rfl hp' ha
  | fieldTuple he hp hp' hi ha => exact fieldTuple he (List.getElem?_eq_getElem hi) hp hp' ha
  | fieldCons he hp hp' hf ha => exact fieldCons he (List.getElem?_eq_getElem hf) hp hp' ha

theorem EnvAccess.baseOld {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ' : Value}
    {π : Path} {i : Nat} {τ : Value} {Pi : PathElems}
    (hf : Ω.findVarPos p.var = some i) (hl : Ω.lookup i = some τ)
    (ha : Access Γ τ p.elems k τ' Pi) (hπ : π = ⟨i, Pi⟩) : EnvAccess Γ Ω p k τ' π :=
  .base rfl hπ hf hl ha

/-- `EnvAccess`, analysed by cases with its former rule. -/
@[cases_eliminator]
theorem EnvAccess.legacyCases {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ' : Value}
    {π : Path} {motive : EnvAccess Γ Ω p k τ' π → Prop}
    (base : ∀ {i : Nat} {τ : Value} {Pi : PathElems}
      (hf : Ω.findVarPos p.var = some i) (hl : Ω.lookup i = some τ)
      (ha : Access Γ τ p.elems k τ' Pi) (hπ : π = ⟨i, Pi⟩),
      motive (.baseOld hf hl ha hπ))
    (h : EnvAccess Γ Ω p k τ' π) : motive h := by
  match h with
  | .base hp hπ hf hl ha =>
      subst hp
      exact base hf hl ha hπ

/-! ### `LftLe` -/

theorem LftLe.reflOld {Γ : LftCtx} {α β : Option Lifetime} (h : α = β) : LftLe Γ α β := by
  subst h
  exact .refl

/-- `LftLe`, eliminated by induction with its former rules (`Lft-Refl` with an
    equality premise). -/
@[induction_eliminator]
theorem LftLe.legacyRec {Γ : LftCtx}
    {motive : (α β : Option Lifetime) → LftLe Γ α β → Prop}
    (refl : ∀ {α β : Option Lifetime} (heq : α = β), motive α β (heq ▸ .refl))
    (assum : ∀ {α β : Lifetime} (hc : (⟨α, β⟩ : LftConstraint) ∈ Γ.constraints),
      motive (some α) (some β) (.assum hc))
    (trans : ∀ {α β γ : Option Lifetime} (h₁ : LftLe Γ α β) (h₂ : LftLe Γ β γ),
      motive α β h₁ → motive β γ h₂ → motive α γ (.trans h₁ h₂))
    (deadLe : ∀ {α β : Option Lifetime} (hd : LftDead Γ α),
      motive α β (.deadLe hd))
    {α β : Option Lifetime} (h : LftLe Γ α β) : motive α β h := by
  induction h using LftLe.rec with
  | refl => exact refl rfl
  | assum hc => exact assum hc
  | trans h₁ h₂ ih₁ ih₂ => exact trans h₁ h₂ ih₁ ih₂
  | deadLe hd => exact deadLe hd

/-! ### `Compat` -/

theorem Compat.reflOld {D : DeclCtx} {v₀ τ : Value} (h : v₀ = τ) : Compat D v₀ τ := by
  subst h
  exact .refl

theorem Compat.consAdtOld {D : DeclCtx} {v₀ v₁ : Value} {T : String} {T_d : TypeDecl}
    {n : Nat} {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value}
    (he₀ : v₀ = .cons T n τs υs) (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
    (hT : D.HasTypeDecl T T_d) (hα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length) (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length) (hf : T_d.fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length) (hυs : ∀ k (hk : k < υs.length), Compat D υs[k] τf[k])
    (harity : τs'.length = T_d.typeVars.length) : Compat D v₀ v₁ := by
  subst hf
  refine .consAdt he₀ he₁ hT hα hlenτ harity hτs hn rfl ?_ ?_
  · rw [TypeDecl.length_fieldTypes] at hlenυ
    exact hlenυ
  · intro k hk
    have := hυs k hk
    simpa [TypeDecl.fieldTypes, Constructor.types] using this

/-- `Compat`, eliminated with its former rules. `Compat-Cons-Adt` now also
    states the arity of the type arguments, passed last. -/
@[induction_eliminator]
theorem Compat.legacyRec {D : DeclCtx} {motive : (v₀ v₁ : Value) → Compat D v₀ v₁ → Prop}
    (refl : ∀ {v₀ τ : Value} (h : v₀ = τ), motive v₀ τ (.reflOld h))
    (symm : ∀ {τ τ' : Value} (h : Compat D τ' τ), motive τ' τ h → motive τ τ' (.symm h))
    (trans : ∀ {τ τ' τ'' : Value} (h₁ : Compat D τ τ'') (h₂ : Compat D τ'' τ'),
      motive τ τ'' h₁ → motive τ'' τ' h₂ → motive τ τ' (.trans h₁ h₂))
    (tuple : ∀ {v₀ v₁ : Value} {τs τs' : List Value} (he₀ : v₀ = .tuple τs)
      (he₁ : v₁ = .tuple τs') (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), Compat D τs[i] τs'[i]),
      (∀ i (hi : i < τs.length), motive τs[i] τs'[i] (h i hi)) →
      motive v₀ v₁ (.tuple he₀ he₁ hlen h))
    (literalValue : ∀ {v₀ v₁ : Value} {lit : Literal.Val} (he₀ : v₀ = .lit (.val lit))
      (he₁ : v₁ = lit.toType), motive v₀ v₁ (.literalValue he₀ he₁))
    (mutBorrow : ∀ {v₀ v₁ : Value} {α β : Option Lifetime} {τ₁ τ'₁ τ₂ τ'₂ : Value}
      (he₀ : v₀ = .mutBorrow α τ₁ τ₂) (he₁ : v₁ = .mutBorrow β τ'₁ τ'₂)
      (h₁ : Compat D τ₁ τ'₁) (h₂ : Compat D τ₂ τ'₂),
      motive τ₁ τ'₁ h₁ → motive τ₂ τ'₂ h₂ → motive v₀ v₁ (.mutBorrow he₀ he₁ h₁ h₂))
    (shrBorrow : ∀ {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value}
      (he₀ : v₀ = .shrBorrow α τ) (he₁ : v₁ = .shrBorrow β τ') (h : Compat D τ τ'),
      motive τ τ' h → motive v₀ v₁ (.shrBorrow he₀ he₁ h))
    (box : ∀ {v₀ v₁ τ τ' : Value} (he₀ : v₀ = .box τ) (he₁ : v₁ = .box τ')
      (h : Compat D τ τ'), motive τ τ' h → motive v₀ v₁ (.box he₀ he₁ h))
    (mutLoan : ∀ {v₀ τ' : Value} {α : Option Lifetime} {τ : Value}
      (he₀ : v₀ = .mutLoan α τ) (h : Compat D τ τ'),
      motive τ τ' h → motive v₀ τ' (.mutLoan he₀ h))
    (shrLoan : ∀ {v₀ τ' : Value} {α : Option Lifetime} {τ : Value}
      (he₀ : v₀ = .shrLoan α τ) (h : Compat D τ τ'),
      motive τ τ' h → motive v₀ τ' (.shrLoan he₀ h))
    (resBorrow : ∀ {v₀ τ : Value} {α β : Option Lifetime} {τ_p τ_f : Value}
      (he₀ : v₀ = .resBorrow α τ_p β τ_f) (h : Compat D (.mutBorrow β τ_f τ_p) τ),
      motive (.mutBorrow β τ_f τ_p) τ h → motive v₀ τ (.resBorrow he₀ h))
    (resLoan : ∀ {v₀ τ : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
      (he₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (h₁ : Compat D τ_p τ_c)
      (h₂ : Compat D τ_c τ_f) (h₃ : Compat D τ_c τ),
      motive τ_p τ_c h₁ → motive τ_c τ_f h₂ → motive τ_c τ h₃ →
        motive v₀ τ (.resLoan he₀ h₁ h₂ h₃))
    (bot : ∀ {v₀ τ' : Value} {τ : Value} (he₀ : v₀ = .bot τ) (h : Compat D τ τ'),
      motive τ τ' h → motive v₀ τ' (.bot he₀ h))
    (adt : ∀ {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
      {τs τs' : List Value} (he₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs)
      (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs') (hlenα : αs.length = αs'.length)
      (hlen : τs.length = τs'.length) (h : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]),
      (∀ j (hj : j < τs.length), motive τs[j] τs'[j] (h j hj)) →
      motive v₀ v₁ (.adt he₀ he₁ hlenα hlen h))
    (consAdt : ∀ {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value}
      (he₀ : v₀ = .cons T n τs υs) (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
      (hT : D.HasTypeDecl T T_d) (hα : αs'.length = T_d.lifetimes.length)
      (hlenτ : τs.length = τs'.length)
      (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
      (hn : n < T_d.constructors.length) (hf : T_d.fieldTypes n αs' τs' = τf)
      (hlenυ : υs.length = τf.length)
      (hυs : ∀ k (hk : k < υs.length), Compat D υs[k] τf[k]),
      (∀ j (hj : j < τs.length), motive τs[j] τs'[j] (hτs j hj)) →
      (∀ k (hk : k < υs.length), motive υs[k] τf[k] (hυs k hk)) →
      ∀ (harity : τs'.length = T_d.typeVars.length),
      motive v₀ v₁ (.consAdtOld he₀ he₁ hT hα hlenτ hτs hn hf hlenυ hυs harity))
    (fnPtr : ∀ {v₀ v₁ : Value} {n n' : Nat} {C C' : List LftVarConstraint}
      {τs τs' : List Value} {τ τ' : Value} {γs γs' : List Lifetime}
      (he₀ : v₀ = .fnPtr n C τs τ) (he₁ : v₁ = .fnPtr n' C' τs' τ')
      (hγ : γs.length = n) (hγ' : γs'.length = n') (hlen : τs.length = τs'.length)
      (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C))
      (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (γs'.map some) C'))
      (hτs : ∀ k (hk : k < τs.length),
        Compat D (τs[k].openBody (γs.map some)) (τs'[k].openBody (γs'.map some)))
      (hτ : Compat D (τ.openBody (γs.map some)) (τ'.openBody (γs'.map some))),
      (∀ k (hk : k < τs.length), motive (τs[k].openBody (γs.map some))
        (τs'[k].openBody (γs'.map some)) (hτs k hk)) →
      motive (τ.openBody (γs.map some)) (τ'.openBody (γs'.map some)) hτ →
      motive v₀ v₁ (.fnPtr he₀ he₁ hγ hγ' hlen hC hC' hτs hτ))
    (symbolic : ∀ {v₀ τ : Value} {s : SymbolId} {τ_lit : Literal.Ty}
      (he₀ : v₀ = .symbolic s τ_lit) (h : Compat D (.lit τ_lit) τ),
      motive (.lit τ_lit) τ h → motive v₀ τ (.symbolic he₀ h))
    (ifThenElse : ∀ {v₀ τ' τ₀ τ₁ : Value} {s : SymbolId}
      (he₀ : v₀ = .ifThenElse s τ₀ τ₁) (h₀ : Compat D τ₀ τ') (h₁ : Compat D τ₁ τ'),
      motive τ₀ τ' h₀ → motive τ₁ τ' h₁ → motive v₀ τ' (.ifThenElse he₀ h₀ h₁))
    {v₀ v₁ : Value} (h : Compat D v₀ v₁) : motive v₀ v₁ h := by
  induction h using Compat.rec with
  | refl => exact refl rfl
  | symm h ih => exact symm h ih
  | trans h₁ h₂ ih₁ ih₂ => exact trans h₁ h₂ ih₁ ih₂
  | tuple he₀ he₁ hlen h ih => exact tuple he₀ he₁ hlen h ih
  | literalValue he₀ he₁ => exact literalValue he₀ he₁
  | mutBorrow he₀ he₁ h₁ h₂ ih₁ ih₂ => exact mutBorrow he₀ he₁ h₁ h₂ ih₁ ih₂
  | shrBorrow he₀ he₁ h ih => exact shrBorrow he₀ he₁ h ih
  | resBorrow he₀ h ih => exact resBorrow he₀ h ih
  | box he₀ he₁ h ih => exact box he₀ he₁ h ih
  | mutLoan he₀ h ih => exact mutLoan he₀ h ih
  | shrLoan he₀ h ih => exact shrLoan he₀ h ih
  | resLoan he₀ h₁ h₂ h₃ ih₁ ih₂ ih₃ => exact resLoan he₀ h₁ h₂ h₃ ih₁ ih₂ ih₃
  | bot he₀ h ih => exact bot he₀ h ih
  | adt he₀ he₁ hlenα hlen h ih => exact adt he₀ he₁ hlenα hlen h ih
  | @consAdt v₀ v₁ T T_d n αs' τs τs' υs σ he₀ he₁ hT hα hlenτ harity hτs hn hσ hlenυ hυs
      ihτs ihυs =>
      subst hσ
      have hlenυ' : υs.length = (T_d.fieldTypes n αs' τs').length := by
        rw [TypeDecl.length_fieldTypes]
        exact hlenυ
      have hυs' : ∀ k (hk : k < υs.length), Compat D υs[k] (T_d.fieldTypes n αs' τs')[k] := by
        intro k hk
        simpa [TypeDecl.fieldTypes, Constructor.types] using hυs k hk
      have ihυs' : ∀ k (hk : k < υs.length),
          motive υs[k] (T_d.fieldTypes n αs' τs')[k] (hυs' k hk) := by
        intro k hk
        have := ihυs k hk
        simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map]
        exact this
      exact consAdt he₀ he₁ hT hα hlenτ hτs hn rfl hlenυ' hυs' ihτs ihυs' harity
  | fnPtr he₀ he₁ hγ hγ' hlen hC hC' hτs hτ ihτs ihτ =>
      exact fnPtr he₀ he₁ hγ hγ' hlen hC hC' hτs hτ ihτs ihτ
  | symbolic he₀ h ih => exact symbolic he₀ h ih
  | ifThenElse he₀ h₀ h₁ ih₀ ih₁ => exact ifThenElse he₀ h₀ h₁ ih₀ ih₁

/-- `Compat`, analysed by cases with its former rules. `Compat-Cons-Adt` now
    also states the arity of the type arguments, passed last. -/
@[cases_eliminator]
theorem Compat.legacyCases {D : DeclCtx} {motive : (v₀ v₁ : Value) → Compat D v₀ v₁ → Prop}
    (refl : ∀ {v₀ τ : Value} (h : v₀ = τ), motive v₀ τ (.reflOld h))
    (symm : ∀ {τ τ' : Value} (h : Compat D τ' τ), motive τ τ' (.symm h))
    (trans : ∀ {τ τ' τ'' : Value} (h₁ : Compat D τ τ'') (h₂ : Compat D τ'' τ'),
      motive τ τ' (.trans h₁ h₂))
    (tuple : ∀ {v₀ v₁ : Value} {τs τs' : List Value} (he₀ : v₀ = .tuple τs)
      (he₁ : v₁ = .tuple τs') (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), Compat D τs[i] τs'[i]),
      motive v₀ v₁ (.tuple he₀ he₁ hlen h))
    (literalValue : ∀ {v₀ v₁ : Value} {lit : Literal.Val} (he₀ : v₀ = .lit (.val lit))
      (he₁ : v₁ = lit.toType), motive v₀ v₁ (.literalValue he₀ he₁))
    (mutBorrow : ∀ {v₀ v₁ : Value} {α β : Option Lifetime} {τ₁ τ'₁ τ₂ τ'₂ : Value}
      (he₀ : v₀ = .mutBorrow α τ₁ τ₂) (he₁ : v₁ = .mutBorrow β τ'₁ τ'₂)
      (h₁ : Compat D τ₁ τ'₁) (h₂ : Compat D τ₂ τ'₂),
      motive v₀ v₁ (.mutBorrow he₀ he₁ h₁ h₂))
    (shrBorrow : ∀ {v₀ v₁ : Value} {α β : Option Lifetime} {τ τ' : Value}
      (he₀ : v₀ = .shrBorrow α τ) (he₁ : v₁ = .shrBorrow β τ') (h : Compat D τ τ'),
      motive v₀ v₁ (.shrBorrow he₀ he₁ h))
    (box : ∀ {v₀ v₁ τ τ' : Value} (he₀ : v₀ = .box τ) (he₁ : v₁ = .box τ')
      (h : Compat D τ τ'), motive v₀ v₁ (.box he₀ he₁ h))
    (mutLoan : ∀ {v₀ τ' : Value} {α : Option Lifetime} {τ : Value}
      (he₀ : v₀ = .mutLoan α τ) (h : Compat D τ τ'), motive v₀ τ' (.mutLoan he₀ h))
    (shrLoan : ∀ {v₀ τ' : Value} {α : Option Lifetime} {τ : Value}
      (he₀ : v₀ = .shrLoan α τ) (h : Compat D τ τ'), motive v₀ τ' (.shrLoan he₀ h))
    (resBorrow : ∀ {v₀ τ : Value} {α β : Option Lifetime} {τ_p τ_f : Value}
      (he₀ : v₀ = .resBorrow α τ_p β τ_f) (h : Compat D (.mutBorrow β τ_f τ_p) τ),
      motive v₀ τ (.resBorrow he₀ h))
    (resLoan : ∀ {v₀ τ : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
      (he₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (h₁ : Compat D τ_p τ_c)
      (h₂ : Compat D τ_c τ_f) (h₃ : Compat D τ_c τ),
      motive v₀ τ (.resLoan he₀ h₁ h₂ h₃))
    (bot : ∀ {v₀ τ' : Value} {τ : Value} (he₀ : v₀ = .bot τ) (h : Compat D τ τ'),
      motive v₀ τ' (.bot he₀ h))
    (adt : ∀ {v₀ v₁ : Value} {T : String} {αs αs' : List (Option Lifetime)}
      {τs τs' : List Value} (he₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs)
      (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs') (hlenα : αs.length = αs'.length)
      (hlen : τs.length = τs'.length) (h : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]),
      motive v₀ v₁ (.adt he₀ he₁ hlenα hlen h))
    (consAdt : ∀ {v₀ v₁ : Value} {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Value}
      (he₀ : v₀ = .cons T n τs υs) (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
      (hT : D.HasTypeDecl T T_d) (hα : αs'.length = T_d.lifetimes.length)
      (hlenτ : τs.length = τs'.length)
      (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
      (hn : n < T_d.constructors.length) (hf : T_d.fieldTypes n αs' τs' = τf)
      (hlenυ : υs.length = τf.length)
      (hυs : ∀ k (hk : k < υs.length), Compat D υs[k] τf[k])
      (harity : τs'.length = T_d.typeVars.length),
      motive v₀ v₁ (.consAdtOld he₀ he₁ hT hα hlenτ hτs hn hf hlenυ hυs harity))
    (fnPtr : ∀ {v₀ v₁ : Value} {n n' : Nat} {C C' : List LftVarConstraint}
      {τs τs' : List Value} {τ τ' : Value} {γs γs' : List Lifetime}
      (he₀ : v₀ = .fnPtr n C τs τ) (he₁ : v₁ = .fnPtr n' C' τs' τ')
      (hγ : γs.length = n) (hγ' : γs'.length = n') (hlen : τs.length = τs'.length)
      (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C))
      (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (γs'.map some) C'))
      (hτs : ∀ k (hk : k < τs.length),
        Compat D (τs[k].openBody (γs.map some)) (τs'[k].openBody (γs'.map some)))
      (hτ : Compat D (τ.openBody (γs.map some)) (τ'.openBody (γs'.map some))),
      motive v₀ v₁ (.fnPtr he₀ he₁ hγ hγ' hlen hC hC' hτs hτ))
    (symbolic : ∀ {v₀ τ : Value} {s : SymbolId} {τ_lit : Literal.Ty}
      (he₀ : v₀ = .symbolic s τ_lit) (h : Compat D (.lit τ_lit) τ),
      motive v₀ τ (.symbolic he₀ h))
    (ifThenElse : ∀ {v₀ τ' τ₀ τ₁ : Value} {s : SymbolId}
      (he₀ : v₀ = .ifThenElse s τ₀ τ₁) (h₀ : Compat D τ₀ τ') (h₁ : Compat D τ₁ τ'),
      motive v₀ τ' (.ifThenElse he₀ h₀ h₁))
    {v₀ v₁ : Value} (h : Compat D v₀ v₁) : motive v₀ v₁ h := by
  cases h using Compat.casesOn with
  | refl => exact refl rfl
  | symm h => exact symm h
  | trans h₁ h₂ => exact trans h₁ h₂
  | tuple he₀ he₁ hlen h => exact tuple he₀ he₁ hlen h
  | literalValue he₀ he₁ => exact literalValue he₀ he₁
  | mutBorrow he₀ he₁ h₁ h₂ => exact mutBorrow he₀ he₁ h₁ h₂
  | shrBorrow he₀ he₁ h => exact shrBorrow he₀ he₁ h
  | resBorrow he₀ h => exact resBorrow he₀ h
  | box he₀ he₁ h => exact box he₀ he₁ h
  | mutLoan he₀ h => exact mutLoan he₀ h
  | shrLoan he₀ h => exact shrLoan he₀ h
  | resLoan he₀ h₁ h₂ h₃ => exact resLoan he₀ h₁ h₂ h₃
  | bot he₀ h => exact bot he₀ h
  | adt he₀ he₁ hlenα hlen h => exact adt he₀ he₁ hlenα hlen h
  | @consAdt v₀ v₁ T T_d n αs' τs τs' υs σ he₀ he₁ hT hα hlenτ harity hτs hn hσ hlenυ hυs =>
      subst hσ
      have hlenυ' : υs.length = (T_d.fieldTypes n αs' τs').length := by
        rw [TypeDecl.length_fieldTypes]
        exact hlenυ
      have hυs' : ∀ k (hk : k < υs.length), Compat D υs[k] (T_d.fieldTypes n αs' τs')[k] := by
        intro k hk
        simpa [TypeDecl.fieldTypes, Constructor.types] using hυs k hk
      exact consAdt he₀ he₁ hT hα hlenτ hτs hn rfl hlenυ' hυs' harity
  | fnPtr he₀ he₁ hγ hγ' hlen hC hC' hτs hτ => exact fnPtr he₀ he₁ hγ hγ' hlen hC hC' hτs hτ
  | symbolic he₀ h => exact symbolic he₀ h
  | ifThenElse he₀ h₀ h₁ => exact ifThenElse he₀ h₀ h₁

/-! ### `Value.WellFormed` -/

theorem Value.WellFormed.tupleOld {D : DeclCtx} {Δ : TyVarCtx} {v : Value} {τs : List Value}
    (he : v = .tuple τs) (h : ∀ τ ∈ τs, WellFormed D Δ τ) : WellFormed D Δ v :=
  .tuple he (fun _ hi => h _ (List.getElem_mem hi))

theorem Value.WellFormed.adtOld {D : DeclCtx} {Δ : TyVarCtx} {v : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value} {T_d : TypeDecl}
    (he : v = .adt T (αs.map LftVar.ofOpt) τs) (hT : D.HasTypeDecl T T_d)
    (hα : T_d.lifetimes.length = αs.length) (hτ : T_d.typeVars.length = τs.length)
    (h : ∀ τ ∈ τs, WellFormed D Δ τ) : WellFormed D Δ v :=
  .adt he hT hα hτ (fun _ hj => h _ (List.getElem_mem hj))

theorem Value.WellFormed.consOld {D : DeclCtx} {Δ : TyVarCtx} {v : Value} {T : String}
    {n : Nat} {τs υs : List Value} {T_d : TypeDecl}
    (he : v = .cons T n τs υs) (hτs : ∀ τ ∈ τs, WellFormed D Δ τ)
    (hT : D.HasTypeDecl T T_d) (hτ : T_d.typeVars.length = τs.length)
    (hn : n < T_d.constructors.length) (hlen : (T_d.ctor n).fields.length = υs.length)
    (hcomp : ∀ k (hk : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length)
      (hk' : k < υs.length), Compat D (T_d.fieldTypes n T_d.emptyLftArgs τs)[k] υs[k])
    (hυs : ∀ υ ∈ υs, WellFormed D Δ υ) : WellFormed D Δ v := by
  refine .cons he (fun j hj => hτs _ (List.getElem_mem hj)) hT hτ hn hlen rfl
    (fun k hk => ?_) (fun k hk => hυs _ (List.getElem_mem hk))
  have hk' : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by
    rw [TypeDecl.length_fieldTypes]; omega
  have := hcomp k hk' hk
  simpa [TypeDecl.fieldTypes, Constructor.types] using this

theorem Value.WellFormed.fnPtrOld {D : DeclCtx} {Δ : TyVarCtx} {v : Value} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value} {βs : List Lifetime}
    (he : v = .fnPtr n C τs τ) (hβ : βs.length = n)
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (hτs : ∀ τ_k ∈ τs, WellFormed D Δ (τ_k.openBody (βs.map some)))
    (hτ : WellFormed D Δ (τ.openBody (βs.map some))) : WellFormed D Δ v :=
  .fnPtr he hβ hC (fun _ hk => hτs _ (List.getElem_mem hk)) hτ

/-- `Value.WellFormed`, eliminated with its former rules (lists quantified by
    membership). -/
@[induction_eliminator]
theorem Value.WellFormed.legacyRec {D : DeclCtx} {Δ : TyVarCtx}
    {motive : (v : Value) → WellFormed D Δ v → Prop}
    (lit : ∀ {v : Value} {τ_lit : Literal.Ty} (he : v = .lit τ_lit), motive v (.lit he))
    (var : ∀ {v : Value} {a : String} (he : v = .var a) (ha : a ∈ Δ.names),
      motive v (.var he ha))
    (tuple : ∀ {v : Value} {τs : List Value} (he : v = .tuple τs)
      (h : ∀ τ ∈ τs, WellFormed D Δ τ),
      (∀ τ (hτ : τ ∈ τs), motive τ (h τ hτ)) → motive v (.tupleOld he h))
    (adt : ∀ {v : Value} {T : String} {αs : List (Option Lifetime)} {τs : List Value}
      {T_d : TypeDecl} (he : v = .adt T (αs.map LftVar.ofOpt) τs) (hT : D.HasTypeDecl T T_d)
      (hα : T_d.lifetimes.length = αs.length) (hτ : T_d.typeVars.length = τs.length)
      (h : ∀ τ ∈ τs, WellFormed D Δ τ),
      (∀ τ (hτ : τ ∈ τs), motive τ (h τ hτ)) → motive v (.adtOld he hT hα hτ h))
    (cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value} {T_d : TypeDecl}
      (he : v = .cons T n τs υs) (hτs : ∀ τ ∈ τs, WellFormed D Δ τ)
      (hT : D.HasTypeDecl T T_d) (hτ : T_d.typeVars.length = τs.length)
      (hn : n < T_d.constructors.length) (hlen : (T_d.ctor n).fields.length = υs.length)
      (hcomp : ∀ k (hk : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length)
        (hk' : k < υs.length), Compat D (T_d.fieldTypes n T_d.emptyLftArgs τs)[k] υs[k])
      (hυs : ∀ υ ∈ υs, WellFormed D Δ υ),
      (∀ τ (hτ' : τ ∈ τs), motive τ (hτs τ hτ')) →
      (∀ υ (hυ : υ ∈ υs), motive υ (hυs υ hυ)) →
      motive v (.consOld he hτs hT hτ hn hlen hcomp hυs))
    (box : ∀ {v τ : Value} (he : v = .box τ) (h : WellFormed D Δ τ),
      motive τ h → motive v (.box he h))
    (mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value}
      (he : v = .mutBorrow α τ_p τ_c) (hc : Compat D τ_p τ_c) (hp : WellFormed D Δ τ_p)
      (hcur : WellFormed D Δ τ_c),
      motive τ_p hp → motive τ_c hcur → motive v (.mutBorrow he hc hp hcur))
    (shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .shrBorrow α τ) (h : WellFormed D Δ τ),
      motive τ h → motive v (.shrBorrow he h))
    (mutLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .mutLoan α τ) (h : WellFormed D Δ τ),
      motive τ h → motive v (.mutLoan he h))
    (shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .shrLoan α τ) (h : WellFormed D Δ τ),
      motive τ h → motive v (.shrLoan he h))
    (resBorrow : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value}
      (he : v = .resBorrow α τ_p β τ_f) (hc : Compat D τ_p τ_f) (hp : WellFormed D Δ τ_p)
      (hf : WellFormed D Δ τ_f),
      motive τ_p hp → motive τ_f hf → motive v (.resBorrow he hc hp hf))
    (resLoan : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
      (he : v = .resLoan α τ_p τ_c β τ_f) (hc₁ : Compat D τ_p τ_c) (hc₂ : Compat D τ_p τ_f)
      (hp : WellFormed D Δ τ_p) (hcur : WellFormed D Δ τ_c) (hf : WellFormed D Δ τ_f),
      motive τ_p hp → motive τ_c hcur → motive τ_f hf →
        motive v (.resLoan he hc₁ hc₂ hp hcur hf))
    (bot : ∀ {v τ : Value} (he : v = .bot τ) (h : WellFormed D Δ τ),
      motive τ h → motive v (.bot he h))
    (symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty}
      (he : v = .symbolic s τ_lit), motive v (.symbolic he))
    (ifThenElse : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value}
      (he : v = .ifThenElse s τ₀ τ₁) (hc : Compat D τ₀ τ₁) (h₀ : WellFormed D Δ τ₀)
      (h₁ : WellFormed D Δ τ₁),
      motive τ₀ h₀ → motive τ₁ h₁ → motive v (.ifThenElse he hc h₀ h₁))
    (fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value} {βs : List Lifetime} (he : v = .fnPtr n C τs τ) (hβ : βs.length = n)
      (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
      (hτs : ∀ τ_k ∈ τs, WellFormed D Δ (τ_k.openBody (βs.map some)))
      (hτ : WellFormed D Δ (τ.openBody (βs.map some))),
      (∀ τ_k (hk : τ_k ∈ τs), motive (τ_k.openBody (βs.map some)) (hτs τ_k hk)) →
      motive (τ.openBody (βs.map some)) hτ →
      motive v (.fnPtrOld he hβ hC hτs hτ))
    {v : Value} (h : WellFormed D Δ v) : motive v h := by
  induction h using Value.WellFormed.rec with
  | lit he => exact lit he
  | var he ha => exact var he ha
  | @tuple v τs he h ih =>
      have h' : ∀ τ ∈ τs, WellFormed D Δ τ := by
        intro τ hτ
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
        exact h i hi
      refine tuple he h' fun τ hτ => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i hi
  | @adt v T αs τs T_d he hT hα hτ h ih =>
      have h' : ∀ τ ∈ τs, WellFormed D Δ τ := by
        intro τ hτ
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
        exact h i hi
      refine adt he hT hα hτ h' fun τ hτ => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i hi
  | @cons v T n τs υs T_d σ he hτs hT hτ hn hlen hσ hcomp hυs ihτs ihυs =>
      subst hσ
      have hτs' : ∀ τ ∈ τs, WellFormed D Δ τ := by
        intro τ hτ'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ'
        exact hτs i hi
      have hυs' : ∀ υ ∈ υs, WellFormed D Δ υ := by
        intro υ hυ
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
        exact hυs i hi
      have hcomp' : ∀ k (hk : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length)
          (hk' : k < υs.length),
          Compat D (T_d.fieldTypes n T_d.emptyLftArgs τs)[k] υs[k] := by
        intro k hk hk'
        simpa [TypeDecl.fieldTypes, Constructor.types] using hcomp k hk'
      refine cons he hτs' hT hτ hn hlen hcomp' hυs' (fun τ hτ' => ?_) (fun υ hυ => ?_)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ'
        exact ihτs i hi
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
        exact ihυs i hi
  | box he h ih => exact box he h ih
  | mutBorrow he hc hp hcur ihp ihc => exact mutBorrow he hc hp hcur ihp ihc
  | shrBorrow he h ih => exact shrBorrow he h ih
  | resBorrow he hc hp hf ihp ihf => exact resBorrow he hc hp hf ihp ihf
  | mutLoan he h ih => exact mutLoan he h ih
  | shrLoan he h ih => exact shrLoan he h ih
  | resLoan he hc₁ hc₂ hp hcur hf ihp ihc ihf =>
      exact resLoan he hc₁ hc₂ hp hcur hf ihp ihc ihf
  | bot he h ih => exact bot he h ih
  | symbolic he => exact symbolic he
  | ifThenElse he hc h₀ h₁ ih₀ ih₁ => exact ifThenElse he hc h₀ h₁ ih₀ ih₁
  | @fnPtr v n C τs τ βs he hβ hC hτs hτ ihs ih =>
      have hτs' : ∀ τ_k ∈ τs, WellFormed D Δ (τ_k.openBody (βs.map some)) := by
        intro τ_k hk
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
        exact hτs i hi
      refine fnPtr he hβ hC hτs' hτ (fun τ_k hk => ?_) ih
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      exact ihs i hi

/-- `Value.WellFormed`, analysed by cases with its former rules. -/
@[cases_eliminator]
theorem Value.WellFormed.legacyCases {D : DeclCtx} {Δ : TyVarCtx}
    {motive : (v : Value) → WellFormed D Δ v → Prop}
    (lit : ∀ {v : Value} {τ_lit : Literal.Ty} (he : v = .lit τ_lit), motive v (.lit he))
    (var : ∀ {v : Value} {a : String} (he : v = .var a) (ha : a ∈ Δ.names),
      motive v (.var he ha))
    (tuple : ∀ {v : Value} {τs : List Value} (he : v = .tuple τs)
      (h : ∀ τ ∈ τs, WellFormed D Δ τ), motive v (.tupleOld he h))
    (adt : ∀ {v : Value} {T : String} {αs : List (Option Lifetime)} {τs : List Value}
      {T_d : TypeDecl} (he : v = .adt T (αs.map LftVar.ofOpt) τs) (hT : D.HasTypeDecl T T_d)
      (hα : T_d.lifetimes.length = αs.length) (hτ : T_d.typeVars.length = τs.length)
      (h : ∀ τ ∈ τs, WellFormed D Δ τ), motive v (.adtOld he hT hα hτ h))
    (cons : ∀ {v : Value} {T : String} {n : Nat} {τs υs : List Value} {T_d : TypeDecl}
      (he : v = .cons T n τs υs) (hτs : ∀ τ ∈ τs, WellFormed D Δ τ)
      (hT : D.HasTypeDecl T T_d) (hτ : T_d.typeVars.length = τs.length)
      (hn : n < T_d.constructors.length) (hlen : (T_d.ctor n).fields.length = υs.length)
      (hcomp : ∀ k (hk : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length)
        (hk' : k < υs.length), Compat D (T_d.fieldTypes n T_d.emptyLftArgs τs)[k] υs[k])
      (hυs : ∀ υ ∈ υs, WellFormed D Δ υ),
      motive v (.consOld he hτs hT hτ hn hlen hcomp hυs))
    (box : ∀ {v τ : Value} (he : v = .box τ) (h : WellFormed D Δ τ), motive v (.box he h))
    (mutBorrow : ∀ {v : Value} {α : Option Lifetime} {τ_p τ_c : Value}
      (he : v = .mutBorrow α τ_p τ_c) (hc : Compat D τ_p τ_c) (hp : WellFormed D Δ τ_p)
      (hcur : WellFormed D Δ τ_c), motive v (.mutBorrow he hc hp hcur))
    (shrBorrow : ∀ {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .shrBorrow α τ) (h : WellFormed D Δ τ), motive v (.shrBorrow he h))
    (mutLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .mutLoan α τ) (h : WellFormed D Δ τ), motive v (.mutLoan he h))
    (shrLoan : ∀ {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .shrLoan α τ) (h : WellFormed D Δ τ), motive v (.shrLoan he h))
    (resBorrow : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value}
      (he : v = .resBorrow α τ_p β τ_f) (hc : Compat D τ_p τ_f) (hp : WellFormed D Δ τ_p)
      (hf : WellFormed D Δ τ_f), motive v (.resBorrow he hc hp hf))
    (resLoan : ∀ {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
      (he : v = .resLoan α τ_p τ_c β τ_f) (hc₁ : Compat D τ_p τ_c) (hc₂ : Compat D τ_p τ_f)
      (hp : WellFormed D Δ τ_p) (hcur : WellFormed D Δ τ_c) (hf : WellFormed D Δ τ_f),
      motive v (.resLoan he hc₁ hc₂ hp hcur hf))
    (bot : ∀ {v τ : Value} (he : v = .bot τ) (h : WellFormed D Δ τ), motive v (.bot he h))
    (symbolic : ∀ {v : Value} {s : SymbolId} {τ_lit : Literal.Ty}
      (he : v = .symbolic s τ_lit), motive v (.symbolic he))
    (ifThenElse : ∀ {v : Value} {s : SymbolId} {τ₀ τ₁ : Value}
      (he : v = .ifThenElse s τ₀ τ₁) (hc : Compat D τ₀ τ₁) (h₀ : WellFormed D Δ τ₀)
      (h₁ : WellFormed D Δ τ₁), motive v (.ifThenElse he hc h₀ h₁))
    (fnPtr : ∀ {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value} {βs : List Lifetime} (he : v = .fnPtr n C τs τ) (hβ : βs.length = n)
      (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
      (hτs : ∀ τ_k ∈ τs, WellFormed D Δ (τ_k.openBody (βs.map some)))
      (hτ : WellFormed D Δ (τ.openBody (βs.map some))),
      motive v (.fnPtrOld he hβ hC hτs hτ))
    {v : Value} (h : WellFormed D Δ v) : motive v h := by
  induction h using Value.WellFormed.legacyRec with
  | lit he => exact lit he
  | var he ha => exact var he ha
  | tuple he h => exact tuple he h
  | adt he hT hα hτ h => exact adt he hT hα hτ h
  | cons he hτs hT hτ hn hlen hcomp hυs => exact cons he hτs hT hτ hn hlen hcomp hυs
  | box he h => exact box he h
  | mutBorrow he hc hp hcur => exact mutBorrow he hc hp hcur
  | shrBorrow he h => exact shrBorrow he h
  | mutLoan he h => exact mutLoan he h
  | shrLoan he h => exact shrLoan he h
  | resBorrow he hc hp hf => exact resBorrow he hc hp hf
  | resLoan he hc₁ hc₂ hp hcur hf => exact resLoan he hc₁ hc₂ hp hcur hf
  | bot he h => exact bot he h
  | symbolic he => exact symbolic he
  | ifThenElse he hc h₀ h₁ => exact ifThenElse he hc h₀ h₁
  | fnPtr he hβ hC hτs hτ => exact fnPtr he hβ hC hτs hτ

/-- `well_formed(𝒟, Δ, Ω)`, as the former `List.Forall`. -/
theorem Env.WellFormed_iff_forall {D : DeclCtx} {Δ : TyVarCtx} {Ω : Env} :
    Ω.WellFormed D Δ ↔ Ω.bindings.Forall (fun p => p.2.WellFormed D Δ) := by
  rw [List.forall_iff_forall_mem]
  exact ⟨fun h p hp => h p.1 p.2 hp, fun h x τ hp => h (x, τ) hp⟩

end BorrowCheck.BC

end
