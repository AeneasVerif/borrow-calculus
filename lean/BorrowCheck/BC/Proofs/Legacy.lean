/-
  BorrowCheck.BC.Proofs.Legacy — legacy eliminators for the place judgements and
  compatibility.

  The definition layer states `Read`, `Write`, `Ty.PlaceProj`, `Env.Read`, `Env.Write`,
  `Env.PlaceProj` and `Compat` as in the reference (no useless equality premises,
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
public import BorrowCheck.BC.Proofs.Declarations
public import BorrowCheck.Tactics.RestrictRec

@[expose] public section

namespace BorrowCheck.BC

/-! ### `Ty.Read` -/

theorem Ty.Read.fieldTupleOld {v τ τ' : Ty} {τs : List Ty} {i : Nat}
    {projs Pi : PathElems} (he : v = .tuple τs) (hl : τs[i]? = some τ)
    (hp : projs = .field i :: Pi) (hr : Ty.Read τ Pi τ') : Ty.Read v projs τ' := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldTuple he hp hi hr

theorem Ty.Read.fieldConsOld {v τ' υ_f : Ty} {T : String} {n : Nat}
    {τs υs : List Ty} {f : Nat} {projs Pi : PathElems}
    (he : v = .cons T n τs υs) (hl : υs[f]? = some υ_f)
    (hp : projs = .field f :: Pi) (hr : Ty.Read υ_f Pi τ') : Ty.Read v projs τ' := by
  obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldCons he hp hf hr

theorem Ty.Read.emptyOld {τ τ' : Ty} {projs : PathElems} (hp : projs = [])
    (he : τ' = τ) : Ty.Read τ projs τ' := by
  subst he
  exact .empty hp

/-- `Ty.Read`, eliminated with its former rules. -/
@[induction_eliminator]
theorem Ty.Read.legacyRec {motive : (v : Ty) → (π : PathElems) → (v' : Ty) →
      Ty.Read v π v' → Prop}
    (empty : ∀ {τ τ' : Ty} {projs : PathElems} (hp : projs = []) (he : τ' = τ),
      motive τ projs τ' (.emptyOld hp he))
    (derefBox : ∀ {v τ' τ : Ty} {projs Pi : PathElems} (he : v = .box τ)
      (hp : projs = .deref :: Pi) (hr : Ty.Read τ Pi τ'),
      motive τ Pi τ' hr → motive v projs τ' (.derefBox he hp hr))
    (mutBorrow : ∀ {v τ' : Ty} {α : Option Lifetime} {τ_p τ_c : Ty}
      {projs Pi : PathElems} (he : v = .mutBorrow α τ_p τ_c)
      (hp : projs = .deref :: Pi) (hr : Ty.Read τ_c Pi τ'),
      motive τ_c Pi τ' hr → motive v projs τ' (.mutBorrow he hp hr))
    (mutLoan : ∀ {v τ' τ : Ty} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .mutLoan α τ) (hp : projs = .loan :: Pi) (hr : Ty.Read τ Pi τ'),
      motive τ Pi τ' hr → motive v projs τ' (.mutLoan he hp hr))
    (shrBorrow : ∀ {v τ' τ : Ty} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrBorrow α τ) (hp : projs = .deref :: Pi) (hr : Ty.Read τ Pi τ'),
      motive τ Pi τ' hr → motive v projs τ' (.shrBorrow he hp hr))
    (shrLoan : ∀ {v τ' τ : Ty} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrLoan α τ) (hp : projs = .loan :: Pi) (hr : Ty.Read τ Pi τ'),
      motive τ Pi τ' hr → motive v projs τ' (.shrLoan he hp hr))
    (resLoan : ∀ {v τ' τ_p τ_c τ_f : Ty} {α β : Option Lifetime}
      {projs Pi : PathElems} (he : v = .resLoan α τ_p τ_c β τ_f)
      (hp : projs = .loan :: Pi) (hr : Ty.Read τ_c Pi τ'),
      motive τ_c Pi τ' hr → motive v projs τ' (.resLoan he hp hr))
    (fieldTuple : ∀ {v τ τ' : Ty} {τs : List Ty} {i : Nat} {projs Pi : PathElems}
      (he : v = .tuple τs) (hl : τs[i]? = some τ) (hp : projs = .field i :: Pi)
      (hr : Ty.Read τ Pi τ'),
      motive τ Pi τ' hr → motive v projs τ' (.fieldTupleOld he hl hp hr))
    (fieldCons : ∀ {v τ' υ_f : Ty} {T : String} {n : Nat} {τs υs : List Ty}
      {f : Nat} {projs Pi : PathElems} (he : v = .cons T n τs υs)
      (hl : υs[f]? = some υ_f) (hp : projs = .field f :: Pi) (hr : Ty.Read υ_f Pi τ'),
      motive υ_f Pi τ' hr → motive v projs τ' (.fieldConsOld he hl hp hr))
    {v : Ty} {π : PathElems} {v' : Ty} (h : Ty.Read v π v') : motive v π v' h := by
  induction h using Ty.Read.rec with
  | empty hp => exact empty hp rfl
  | derefBox he hp hr ih => exact derefBox he hp hr ih
  | mutBorrow he hp hr ih => exact mutBorrow he hp hr ih
  | shrBorrow he hp hr ih => exact shrBorrow he hp hr ih
  | mutLoan he hp hr ih => exact mutLoan he hp hr ih
  | shrLoan he hp hr ih => exact shrLoan he hp hr ih
  | resLoan he hp hr ih => exact resLoan he hp hr ih
  | fieldTuple he hp hf hr ih => exact fieldTuple he (List.getElem?_eq_getElem hf) hp hr ih
  | fieldCons he hp hf hr ih => exact fieldCons he (List.getElem?_eq_getElem hf) hp hr ih

/-- `Ty.Read`, analysed by cases with its former rules. -/
@[cases_eliminator]
theorem Ty.Read.legacyCases {motive : (v : Ty) → (π : PathElems) → (v' : Ty) →
      Ty.Read v π v' → Prop}
    (empty : ∀ {τ τ' : Ty} {projs : PathElems} (hp : projs = []) (he : τ' = τ),
      motive τ projs τ' (.emptyOld hp he))
    (derefBox : ∀ {v τ' τ : Ty} {projs Pi : PathElems} (he : v = .box τ)
      (hp : projs = .deref :: Pi) (hr : Ty.Read τ Pi τ'),
      motive v projs τ' (.derefBox he hp hr))
    (mutBorrow : ∀ {v τ' : Ty} {α : Option Lifetime} {τ_p τ_c : Ty}
      {projs Pi : PathElems} (he : v = .mutBorrow α τ_p τ_c)
      (hp : projs = .deref :: Pi) (hr : Ty.Read τ_c Pi τ'),
      motive v projs τ' (.mutBorrow he hp hr))
    (mutLoan : ∀ {v τ' τ : Ty} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .mutLoan α τ) (hp : projs = .loan :: Pi) (hr : Ty.Read τ Pi τ'),
      motive v projs τ' (.mutLoan he hp hr))
    (shrBorrow : ∀ {v τ' τ : Ty} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrBorrow α τ) (hp : projs = .deref :: Pi) (hr : Ty.Read τ Pi τ'),
      motive v projs τ' (.shrBorrow he hp hr))
    (shrLoan : ∀ {v τ' τ : Ty} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrLoan α τ) (hp : projs = .loan :: Pi) (hr : Ty.Read τ Pi τ'),
      motive v projs τ' (.shrLoan he hp hr))
    (resLoan : ∀ {v τ' τ_p τ_c τ_f : Ty} {α β : Option Lifetime}
      {projs Pi : PathElems} (he : v = .resLoan α τ_p τ_c β τ_f)
      (hp : projs = .loan :: Pi) (hr : Ty.Read τ_c Pi τ'),
      motive v projs τ' (.resLoan he hp hr))
    (fieldTuple : ∀ {v τ τ' : Ty} {τs : List Ty} {i : Nat} {projs Pi : PathElems}
      (he : v = .tuple τs) (hl : τs[i]? = some τ) (hp : projs = .field i :: Pi)
      (hr : Ty.Read τ Pi τ'),
      motive v projs τ' (.fieldTupleOld he hl hp hr))
    (fieldCons : ∀ {v τ' υ_f : Ty} {T : String} {n : Nat} {τs υs : List Ty}
      {f : Nat} {projs Pi : PathElems} (he : v = .cons T n τs υs)
      (hl : υs[f]? = some υ_f) (hp : projs = .field f :: Pi) (hr : Ty.Read υ_f Pi τ'),
      motive v projs τ' (.fieldConsOld he hl hp hr))
    {v : Ty} {π : PathElems} {v' : Ty} (h : Ty.Read v π v') : motive v π v' h := by
  cases h using Ty.Read.casesOn with
  | empty hp => exact empty hp rfl
  | derefBox he hp hr => exact derefBox he hp hr
  | mutBorrow he hp hr => exact mutBorrow he hp hr
  | shrBorrow he hp hr => exact shrBorrow he hp hr
  | mutLoan he hp hr => exact mutLoan he hp hr
  | shrLoan he hp hr => exact shrLoan he hp hr
  | resLoan he hp hr => exact resLoan he hp hr
  | fieldTuple he hp hf hr => exact fieldTuple he (List.getElem?_eq_getElem hf) hp hr
  | fieldCons he hp hf hr => exact fieldCons he (List.getElem?_eq_getElem hf) hp hr

/-! ### `Ty.Write` -/

theorem Ty.Write.emptyOld {τ τ_n out : Ty} {projs : PathElems} (hp : projs = [])
    (ho : out = τ_n) : Ty.Write τ projs τ_n out := by
  subst ho
  exact .empty hp

theorem Ty.Write.fieldTupleOld {v τ_n out τ τ' : Ty} {τs : List Ty} {i : Nat}
    {projs Pi : PathElems} (he : v = .tuple τs) (hl : τs[i]? = some τ)
    (hp : projs = .field i :: Pi) (ho : out = .tuple (τs.set i τ'))
    (hw : Ty.Write τ Pi τ_n τ') : Ty.Write v projs τ_n out := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldTuple he hp ho hi hw

theorem Ty.Write.fieldConsOld {v τ_n out υ_f υ' : Ty} {T : String} {n : Nat}
    {τs υs : List Ty} {f : Nat} {projs Pi : PathElems}
    (he : v = .cons T n τs υs) (hl : υs[f]? = some υ_f) (hp : projs = .field f :: Pi)
    (ho : out = .cons T n τs (υs.set f υ')) (hw : Ty.Write υ_f Pi τ_n υ') :
    Ty.Write v projs τ_n out := by
  obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldCons he hp ho hf hw

/-- `Ty.Write`, eliminated with its former rules. -/
@[induction_eliminator]
theorem Ty.Write.legacyRec {motive : (v : Ty) → (π : PathElems) → (τ_n out : Ty) →
      Ty.Write v π τ_n out → Prop}
    (empty : ∀ {τ τ_n out : Ty} {projs : PathElems} (hp : projs = [])
      (ho : out = τ_n), motive τ projs τ_n out (.emptyOld hp ho))
    (derefBox : ∀ {v τ_n out τ τ' : Ty} {projs Pi : PathElems} (he : v = .box τ)
      (hp : projs = .deref :: Pi) (ho : out = .box τ') (hw : Ty.Write τ Pi τ_n τ'),
      motive τ Pi τ_n τ' hw → motive v projs τ_n out (.derefBox he hp ho hw))
    (mutBorrow : ∀ {v τ_n out : Ty} {α : Option Lifetime} {τ_p τ_c τ'_c : Ty}
      {projs Pi : PathElems} (he : v = .mutBorrow α τ_p τ_c) (hp : projs = .deref :: Pi)
      (ho : out = .mutBorrow α τ_p τ'_c) (hw : Ty.Write τ_c Pi τ_n τ'_c),
      motive τ_c Pi τ_n τ'_c hw → motive v projs τ_n out (.mutBorrow he hp ho hw))
    (mutLoan : ∀ {v τ_n out τ τ' : Ty} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .mutLoan α τ) (hp : projs = .loan :: Pi) (ho : out = .mutLoan α τ')
      (hw : Ty.Write τ Pi τ_n τ'),
      motive τ Pi τ_n τ' hw → motive v projs τ_n out (.mutLoan he hp ho hw))
    (shrBorrow : ∀ {v τ_n out τ τ' : Ty} {α : Option Lifetime}
      {projs Pi : PathElems} (he : v = .shrBorrow α τ) (hp : projs = .deref :: Pi)
      (ho : out = .shrBorrow α τ') (hw : Ty.Write τ Pi τ_n τ'),
      motive τ Pi τ_n τ' hw → motive v projs τ_n out (.shrBorrow he hp ho hw))
    (shrLoan : ∀ {v τ_n out τ τ' : Ty} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrLoan α τ) (hp : projs = .loan :: Pi) (ho : out = .shrLoan α τ')
      (hw : Ty.Write τ Pi τ_n τ'),
      motive τ Pi τ_n τ' hw → motive v projs τ_n out (.shrLoan he hp ho hw))
    (resLoan : ∀ {v τ_n out τ_p τ_c τ'_c τ_f : Ty} {α β : Option Lifetime}
      {projs Pi : PathElems} (he : v = .resLoan α τ_p τ_c β τ_f)
      (hp : projs = .loan :: Pi) (ho : out = .resLoan α τ_p τ'_c β τ_f)
      (hw : Ty.Write τ_c Pi τ_n τ'_c),
      motive τ_c Pi τ_n τ'_c hw → motive v projs τ_n out (.resLoan he hp ho hw))
    (fieldTuple : ∀ {v τ_n out τ τ' : Ty} {τs : List Ty} {i : Nat}
      {projs Pi : PathElems} (he : v = .tuple τs) (hl : τs[i]? = some τ)
      (hp : projs = .field i :: Pi) (ho : out = .tuple (τs.set i τ'))
      (hw : Ty.Write τ Pi τ_n τ'),
      motive τ Pi τ_n τ' hw → motive v projs τ_n out (.fieldTupleOld he hl hp ho hw))
    (fieldCons : ∀ {v τ_n out υ_f υ' : Ty} {T : String} {n : Nat}
      {τs υs : List Ty} {f : Nat} {projs Pi : PathElems}
      (he : v = .cons T n τs υs) (hl : υs[f]? = some υ_f) (hp : projs = .field f :: Pi)
      (ho : out = .cons T n τs (υs.set f υ')) (hw : Ty.Write υ_f Pi τ_n υ'),
      motive υ_f Pi τ_n υ' hw → motive v projs τ_n out (.fieldConsOld he hl hp ho hw))
    {v : Ty} {π : PathElems} {τ_n out : Ty} (h : Ty.Write v π τ_n out) :
    motive v π τ_n out h := by
  induction h using Ty.Write.rec with
  | empty hp => exact empty hp rfl
  | derefBox he hp ho hw ih => exact derefBox he hp ho hw ih
  | mutBorrow he hp ho hw ih => exact mutBorrow he hp ho hw ih
  | shrBorrow he hp ho hw ih => exact shrBorrow he hp ho hw ih
  | mutLoan he hp ho hw ih => exact mutLoan he hp ho hw ih
  | shrLoan he hp ho hw ih => exact shrLoan he hp ho hw ih
  | resLoan he hp ho hw ih => exact resLoan he hp ho hw ih
  | fieldTuple he hp ho hf hw ih =>
      exact fieldTuple he (List.getElem?_eq_getElem hf) hp ho hw ih
  | fieldCons he hp ho hf hw ih =>
      exact fieldCons he (List.getElem?_eq_getElem hf) hp ho hw ih

/-- `Ty.Write`, analysed by cases with its former rules. -/
@[cases_eliminator]
theorem Ty.Write.legacyCases {motive : (v : Ty) → (π : PathElems) → (τ_n out : Ty) →
      Ty.Write v π τ_n out → Prop}
    (empty : ∀ {τ τ_n out : Ty} {projs : PathElems} (hp : projs = [])
      (ho : out = τ_n), motive τ projs τ_n out (.emptyOld hp ho))
    (derefBox : ∀ {v τ_n out τ τ' : Ty} {projs Pi : PathElems} (he : v = .box τ)
      (hp : projs = .deref :: Pi) (ho : out = .box τ') (hw : Ty.Write τ Pi τ_n τ'),
      motive v projs τ_n out (.derefBox he hp ho hw))
    (mutBorrow : ∀ {v τ_n out : Ty} {α : Option Lifetime} {τ_p τ_c τ'_c : Ty}
      {projs Pi : PathElems} (he : v = .mutBorrow α τ_p τ_c) (hp : projs = .deref :: Pi)
      (ho : out = .mutBorrow α τ_p τ'_c) (hw : Ty.Write τ_c Pi τ_n τ'_c),
      motive v projs τ_n out (.mutBorrow he hp ho hw))
    (mutLoan : ∀ {v τ_n out τ τ' : Ty} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .mutLoan α τ) (hp : projs = .loan :: Pi) (ho : out = .mutLoan α τ')
      (hw : Ty.Write τ Pi τ_n τ'),
      motive v projs τ_n out (.mutLoan he hp ho hw))
    (shrBorrow : ∀ {v τ_n out τ τ' : Ty} {α : Option Lifetime}
      {projs Pi : PathElems} (he : v = .shrBorrow α τ) (hp : projs = .deref :: Pi)
      (ho : out = .shrBorrow α τ') (hw : Ty.Write τ Pi τ_n τ'),
      motive v projs τ_n out (.shrBorrow he hp ho hw))
    (shrLoan : ∀ {v τ_n out τ τ' : Ty} {α : Option Lifetime} {projs Pi : PathElems}
      (he : v = .shrLoan α τ) (hp : projs = .loan :: Pi) (ho : out = .shrLoan α τ')
      (hw : Ty.Write τ Pi τ_n τ'),
      motive v projs τ_n out (.shrLoan he hp ho hw))
    (resLoan : ∀ {v τ_n out τ_p τ_c τ'_c τ_f : Ty} {α β : Option Lifetime}
      {projs Pi : PathElems} (he : v = .resLoan α τ_p τ_c β τ_f)
      (hp : projs = .loan :: Pi) (ho : out = .resLoan α τ_p τ'_c β τ_f)
      (hw : Ty.Write τ_c Pi τ_n τ'_c),
      motive v projs τ_n out (.resLoan he hp ho hw))
    (fieldTuple : ∀ {v τ_n out τ τ' : Ty} {τs : List Ty} {i : Nat}
      {projs Pi : PathElems} (he : v = .tuple τs) (hl : τs[i]? = some τ)
      (hp : projs = .field i :: Pi) (ho : out = .tuple (τs.set i τ'))
      (hw : Ty.Write τ Pi τ_n τ'),
      motive v projs τ_n out (.fieldTupleOld he hl hp ho hw))
    (fieldCons : ∀ {v τ_n out υ_f υ' : Ty} {T : String} {n : Nat}
      {τs υs : List Ty} {f : Nat} {projs Pi : PathElems}
      (he : v = .cons T n τs υs) (hl : υs[f]? = some υ_f) (hp : projs = .field f :: Pi)
      (ho : out = .cons T n τs (υs.set f υ')) (hw : Ty.Write υ_f Pi τ_n υ'),
      motive v projs τ_n out (.fieldConsOld he hl hp ho hw))
    {v : Ty} {π : PathElems} {τ_n out : Ty} (h : Ty.Write v π τ_n out) :
    motive v π τ_n out h := by
  cases h using Ty.Write.casesOn with
  | empty hp => exact empty hp rfl
  | derefBox he hp ho hw => exact derefBox he hp ho hw
  | mutBorrow he hp ho hw => exact mutBorrow he hp ho hw
  | shrBorrow he hp ho hw => exact shrBorrow he hp ho hw
  | mutLoan he hp ho hw => exact mutLoan he hp ho hw
  | shrLoan he hp ho hw => exact shrLoan he hp ho hw
  | resLoan he hp ho hw => exact resLoan he hp ho hw
  | fieldTuple he hp ho hf hw => exact fieldTuple he (List.getElem?_eq_getElem hf) hp ho hw
  | fieldCons he hp ho hf hw => exact fieldCons he (List.getElem?_eq_getElem hf) hp ho hw

/-! ### `Env.Read`, `Env.Write` -/

theorem Env.Read.baseOld {Ω : Env} {π : Path} {τ' τ : Ty}
    (hl : Ω.lookup π.pos = some τ) (hr : Ty.Read τ π.projs τ') : Env.Read Ω π τ' :=
  .base rfl hl hr

/-- `Env.Read`, analysed by cases with its former rule. -/
@[cases_eliminator]
theorem Env.Read.legacyCases {Ω : Env} {π : Path} {τ' : Ty}
    {motive : Env.Read Ω π τ' → Prop}
    (base : ∀ {τ : Ty} (hl : Ω.lookup π.pos = some τ) (hr : Ty.Read τ π.projs τ'),
      motive (.baseOld hl hr))
    (h : Env.Read Ω π τ') : motive h := by
  match h with
  | .base hπ hl hr =>
      subst hπ
      exact base hl hr

theorem Env.Write.baseOld {Ω Ω' : Env} {π : Path} {τ_n τ τ' : Ty}
    (hl : Ω.lookup π.pos = some τ) (hw : Ty.Write τ π.projs τ_n τ')
    (he : Ω' = Ω.update π.pos τ') : Env.Write Ω π τ_n Ω' :=
  .base rfl he hl hw

/-- `Env.Write`, analysed by cases with its former rule. -/
@[cases_eliminator]
theorem Env.Write.legacyCases {Ω : Env} {π : Path} {τ_n : Ty} {Ω' : Env}
    {motive : Env.Write Ω π τ_n Ω' → Prop}
    (base : ∀ {τ τ' : Ty} (hl : Ω.lookup π.pos = some τ)
      (hw : Ty.Write τ π.projs τ_n τ') (he : Ω' = Ω.update π.pos τ'),
      motive (.baseOld hl hw he))
    (h : Env.Write Ω π τ_n Ω') : motive h := by
  match h with
  | .base hπ he hl hw =>
      subst hπ
      exact base hl hw he

/-! ### `Ty.PlaceProj`, `Env.PlaceProj` -/

theorem Ty.PlaceProj.baseOld {Γ : LftCtx} {τ τ' : Ty} {ps : List Proj} {ps' : PathElems}
    {k : Capa} (hp : ps = []) (he : τ' = τ) (hp' : ps' = []) : Ty.PlaceProj Γ τ ps k τ' ps' := by
  subst he
  exact .base hp hp'

private theorem Ty.PlaceProj.capa_mem_iff {k : Capa} :
    k ∈ ({Capa.mut, .immut, .noDerefShr} : Finset Capa) ↔
      k = .mut ∨ k = .immut ∨ k = .noDerefShr := by
  simp

theorem Ty.PlaceProj.derefMutBorrowOld {Γ : LftCtx} {v τ' : Ty} {α : Lifetime}
    {τ_p τ_c : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .mutBorrow (some α) τ_p τ_c) (hp : ps = Proj.deref :: P)
    (hp' : ps' = PathElem.deref :: Pi)
    (hk : k = .mut ∨ k = .immut ∨ k = .noDerefShr ∨
      ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
    (ha : Ty.PlaceProj Γ τ_c P k τ' Pi) : Ty.PlaceProj Γ v ps k τ' ps' := by
  refine .derefMutBorrow he hp hp' ha ?_
  rcases hk with hk | hk | hk | hk
  · exact Or.inl (Ty.PlaceProj.capa_mem_iff.mpr (Or.inl hk))
  · exact Or.inl (Ty.PlaceProj.capa_mem_iff.mpr (Or.inr (Or.inl hk)))
  · exact Or.inl (Ty.PlaceProj.capa_mem_iff.mpr (Or.inr (Or.inr hk)))
  · exact Or.inr hk

theorem Ty.PlaceProj.derefShrBorrowOld {Γ : LftCtx} {v τ' τ : Ty} {α : Lifetime}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .shrBorrow (some α) τ) (hp : ps = Proj.deref :: P)
    (hp' : ps' = PathElem.deref :: Pi)
    (hk : k = .immut ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
    (ha : Ty.PlaceProj Γ τ P k τ' Pi) : Ty.PlaceProj Γ v ps k τ' ps' :=
  .derefShrBorrow he hp hp' ha hk

theorem Ty.PlaceProj.enterMutLoanOld {Γ : LftCtx} {v τ' τ : Ty} {α : Option Lifetime}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa} (he : v = .mutLoan α τ)
    (hd : LftDead Γ α) (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi)
    (ha : Ty.PlaceProj Γ τ P k τ' Pi) : Ty.PlaceProj Γ v ps k τ' ps' := by
  subst hp
  exact .enterMutLoan he hp' hd ha

theorem Ty.PlaceProj.enterShrLoanOld {Γ : LftCtx} {v τ' τ : Ty} {ρ : Option Lifetime}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa} (he : v = .shrLoan ρ τ)
    (hk : k ≠ .mut) (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi)
    (ha : Ty.PlaceProj Γ τ P k τ' Pi) : Ty.PlaceProj Γ v ps k τ' ps' := by
  subst hp
  exact .enterShrLoan he hp' hk ha

theorem Ty.PlaceProj.enterResLoanOld {Γ : LftCtx} {v τ' τ_p τ_c τ_f : Ty}
    {α β : Option Lifetime} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .resLoan α τ_p τ_c β τ_f) (hl : LftLiveOpt Γ α)
    (hk : k = .mut ∨ k = .immut ∨ k = .noDerefShr ∨
      ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α)
    (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi) (ha : Ty.PlaceProj Γ τ_c P k τ' Pi) :
    Ty.PlaceProj Γ v ps k τ' ps' := by
  subst hp
  refine .enterResLoan he hp' hl ?_ ha
  rcases hk with hk | hk | hk | hk
  · exact Or.inl (Ty.PlaceProj.capa_mem_iff.mpr (Or.inl hk))
  · exact Or.inl (Ty.PlaceProj.capa_mem_iff.mpr (Or.inr (Or.inl hk)))
  · exact Or.inl (Ty.PlaceProj.capa_mem_iff.mpr (Or.inr (Or.inr hk)))
  · exact Or.inr hk

theorem Ty.PlaceProj.fieldTupleOld {Γ : LftCtx} {v τ τ' : Ty} {τs : List Ty} {i : Nat}
    {ps P : List Proj} {ps' Pi : PathElems} {k : Capa} (he : v = .tuple τs)
    (hl : τs[i]? = some τ) (hp : ps = Proj.tupleField i :: P)
    (hp' : ps' = PathElem.field i :: Pi) (ha : Ty.PlaceProj Γ τ P k τ' Pi) :
    Ty.PlaceProj Γ v ps k τ' ps' := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldTuple he hp hp' hi ha

theorem Ty.PlaceProj.fieldConsOld {Γ : LftCtx} {v τ' τ_f : Ty} {T : String} {n : Nat}
    {τs τs_f : List Ty} {f : Nat} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
    (he : v = .cons T n τs τs_f) (hl : τs_f[f]? = some τ_f)
    (hp : ps = Proj.consField T n f :: P) (hp' : ps' = PathElem.field f :: Pi)
    (ha : Ty.PlaceProj Γ τ_f P k τ' Pi) : Ty.PlaceProj Γ v ps k τ' ps' := by
  obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hl
  exact .fieldCons he hp hp' hf ha

private theorem Ty.PlaceProj.capa_old {k : Capa} {Q : Prop}
    (hk : k ∈ ({Capa.mut, .immut, .noDerefShr} : Finset Capa) ∨ Q) :
    k = .mut ∨ k = .immut ∨ k = .noDerefShr ∨ Q := by
  rcases hk with hk | hk
  · rcases Ty.PlaceProj.capa_mem_iff.mp hk with hk | hk | hk
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
  · exact Or.inr (Or.inr (Or.inr hk))

/-- `Ty.PlaceProj`, eliminated with its former rules. -/
@[induction_eliminator]
theorem Ty.PlaceProj.legacyRec {Γ : LftCtx}
    {motive : (v : Ty) → (ps : List Proj) → (k : Capa) → (τ' : Ty) →
      (ps' : PathElems) → Ty.PlaceProj Γ v ps k τ' ps' → Prop}
    (base : ∀ {τ τ' : Ty} {ps : List Proj} {ps' : PathElems} {k : Capa}
      (hp : ps = []) (he : τ' = τ) (hp' : ps' = []),
      motive τ ps k τ' ps' (.baseOld hp he hp'))
    (derefBox : ∀ {v τ' τ : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .box τ) (hp : ps = Proj.deref :: P) (hp' : ps' = PathElem.deref :: Pi)
      (ha : Ty.PlaceProj Γ τ P k τ' Pi),
      motive τ P k τ' Pi ha → motive v ps k τ' ps' (.derefBox he hp hp' ha))
    (derefMutBorrow : ∀ {v τ' : Ty} {α : Lifetime} {τ_p τ_c : Ty}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .mutBorrow (some α) τ_p τ_c) (hp : ps = Proj.deref :: P)
      (hp' : ps' = PathElem.deref :: Pi)
      (hk : k = .mut ∨ k = .immut ∨ k = .noDerefShr ∨
        ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
      (ha : Ty.PlaceProj Γ τ_c P k τ' Pi),
      motive τ_c P k τ' Pi ha →
        motive v ps k τ' ps' (.derefMutBorrowOld he hp hp' hk ha))
    (derefShrBorrow : ∀ {v τ' τ : Ty} {α : Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .shrBorrow (some α) τ) (hp : ps = Proj.deref :: P)
      (hp' : ps' = PathElem.deref :: Pi)
      (hk : k = .immut ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
      (ha : Ty.PlaceProj Γ τ P k τ' Pi),
      motive τ P k τ' Pi ha →
        motive v ps k τ' ps' (.derefShrBorrowOld he hp hp' hk ha))
    (enterMutLoan : ∀ {v τ' τ : Ty} {α : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .mutLoan α τ) (hd : LftDead Γ α) (hp : ps = P)
      (hp' : ps' = PathElem.loan :: Pi) (ha : Ty.PlaceProj Γ τ P k τ' Pi),
      motive τ P k τ' Pi ha →
        motive v ps k τ' ps' (.enterMutLoanOld he hd hp hp' ha))
    (enterShrLoan : ∀ {v τ' τ : Ty} {ρ : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .shrLoan ρ τ) (hk : k ≠ .mut) (hp : ps = P)
      (hp' : ps' = PathElem.loan :: Pi) (ha : Ty.PlaceProj Γ τ P k τ' Pi),
      motive τ P k τ' Pi ha →
        motive v ps k τ' ps' (.enterShrLoanOld he hk hp hp' ha))
    (enterResLoan : ∀ {v τ' τ_p τ_c τ_f : Ty} {α β : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .resLoan α τ_p τ_c β τ_f) (hl : LftLiveOpt Γ α)
      (hk : k = .mut ∨ k = .immut ∨ k = .noDerefShr ∨
        ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α)
      (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi) (ha : Ty.PlaceProj Γ τ_c P k τ' Pi),
      motive τ_c P k τ' Pi ha →
        motive v ps k τ' ps' (.enterResLoanOld he hl hk hp hp' ha))
    (fieldTuple : ∀ {v τ τ' : Ty} {τs : List Ty} {i : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .tuple τs) (hl : τs[i]? = some τ) (hp : ps = Proj.tupleField i :: P)
      (hp' : ps' = PathElem.field i :: Pi) (ha : Ty.PlaceProj Γ τ P k τ' Pi),
      motive τ P k τ' Pi ha → motive v ps k τ' ps' (.fieldTupleOld he hl hp hp' ha))
    (fieldCons : ∀ {v τ' τ_f : Ty} {T : String} {n : Nat}
      {τs τs_f : List Ty} {f : Nat} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .cons T n τs τs_f) (hl : τs_f[f]? = some τ_f)
      (hp : ps = Proj.consField T n f :: P) (hp' : ps' = PathElem.field f :: Pi)
      (ha : Ty.PlaceProj Γ τ_f P k τ' Pi),
      motive τ_f P k τ' Pi ha → motive v ps k τ' ps' (.fieldConsOld he hl hp hp' ha))
    {v : Ty} {ps : List Proj} {k : Capa} {τ' : Ty} {ps' : PathElems}
    (h : Ty.PlaceProj Γ v ps k τ' ps') : motive v ps k τ' ps' h := by
  induction h using Ty.PlaceProj.rec with
  | base hp hp' => exact base hp rfl hp'
  | derefBox he hp hp' ha ih => exact derefBox he hp hp' ha ih
  | derefMutBorrow he hp hp' ha hk ih =>
      exact derefMutBorrow he hp hp' (Ty.PlaceProj.capa_old hk) ha ih
  | derefShrBorrow he hp hp' ha hk ih => exact derefShrBorrow he hp hp' hk ha ih
  | enterMutLoan he hp' hd ha ih => exact enterMutLoan he hd rfl hp' ha ih
  | enterShrLoan he hp' hk ha ih => exact enterShrLoan he hk rfl hp' ha ih
  | enterResLoan he hp' hl hk ha ih =>
      exact enterResLoan he hl (Ty.PlaceProj.capa_old hk) rfl hp' ha ih
  | fieldTuple he hp hp' hi ha ih =>
      exact fieldTuple he (List.getElem?_eq_getElem hi) hp hp' ha ih
  | fieldCons he hp hp' hf ha ih =>
      exact fieldCons he (List.getElem?_eq_getElem hf) hp hp' ha ih

/-- `Ty.PlaceProj`, analysed by cases with its former rules. -/
@[cases_eliminator]
theorem Ty.PlaceProj.legacyCases {Γ : LftCtx}
    {motive : (v : Ty) → (ps : List Proj) → (k : Capa) → (τ' : Ty) →
      (ps' : PathElems) → Ty.PlaceProj Γ v ps k τ' ps' → Prop}
    (base : ∀ {τ τ' : Ty} {ps : List Proj} {ps' : PathElems} {k : Capa}
      (hp : ps = []) (he : τ' = τ) (hp' : ps' = []),
      motive τ ps k τ' ps' (.baseOld hp he hp'))
    (derefBox : ∀ {v τ' τ : Ty} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .box τ) (hp : ps = Proj.deref :: P) (hp' : ps' = PathElem.deref :: Pi)
      (ha : Ty.PlaceProj Γ τ P k τ' Pi), motive v ps k τ' ps' (.derefBox he hp hp' ha))
    (derefMutBorrow : ∀ {v τ' : Ty} {α : Lifetime} {τ_p τ_c : Ty}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .mutBorrow (some α) τ_p τ_c) (hp : ps = Proj.deref :: P)
      (hp' : ps' = PathElem.deref :: Pi)
      (hk : k = .mut ∨ k = .immut ∨ k = .noDerefShr ∨
        ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
      (ha : Ty.PlaceProj Γ τ_c P k τ' Pi),
      motive v ps k τ' ps' (.derefMutBorrowOld he hp hp' hk ha))
    (derefShrBorrow : ∀ {v τ' τ : Ty} {α : Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .shrBorrow (some α) τ) (hp : ps = Proj.deref :: P)
      (hp' : ps' = PathElem.deref :: Pi)
      (hk : k = .immut ∨ ∃ β, k = .deref β ∧ LftLe Γ (some β) (some α))
      (ha : Ty.PlaceProj Γ τ P k τ' Pi),
      motive v ps k τ' ps' (.derefShrBorrowOld he hp hp' hk ha))
    (enterMutLoan : ∀ {v τ' τ : Ty} {α : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .mutLoan α τ) (hd : LftDead Γ α) (hp : ps = P)
      (hp' : ps' = PathElem.loan :: Pi) (ha : Ty.PlaceProj Γ τ P k τ' Pi),
      motive v ps k τ' ps' (.enterMutLoanOld he hd hp hp' ha))
    (enterShrLoan : ∀ {v τ' τ : Ty} {ρ : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .shrLoan ρ τ) (hk : k ≠ .mut) (hp : ps = P)
      (hp' : ps' = PathElem.loan :: Pi) (ha : Ty.PlaceProj Γ τ P k τ' Pi),
      motive v ps k τ' ps' (.enterShrLoanOld he hk hp hp' ha))
    (enterResLoan : ∀ {v τ' τ_p τ_c τ_f : Ty} {α β : Option Lifetime}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .resLoan α τ_p τ_c β τ_f) (hl : LftLiveOpt Γ α)
      (hk : k = .mut ∨ k = .immut ∨ k = .noDerefShr ∨
        ∃ γ, k = .deref γ ∧ LftLe Γ (some γ) α)
      (hp : ps = P) (hp' : ps' = PathElem.loan :: Pi) (ha : Ty.PlaceProj Γ τ_c P k τ' Pi),
      motive v ps k τ' ps' (.enterResLoanOld he hl hk hp hp' ha))
    (fieldTuple : ∀ {v τ τ' : Ty} {τs : List Ty} {i : Nat}
      {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .tuple τs) (hl : τs[i]? = some τ) (hp : ps = Proj.tupleField i :: P)
      (hp' : ps' = PathElem.field i :: Pi) (ha : Ty.PlaceProj Γ τ P k τ' Pi),
      motive v ps k τ' ps' (.fieldTupleOld he hl hp hp' ha))
    (fieldCons : ∀ {v τ' τ_f : Ty} {T : String} {n : Nat}
      {τs τs_f : List Ty} {f : Nat} {ps P : List Proj} {ps' Pi : PathElems} {k : Capa}
      (he : v = .cons T n τs τs_f) (hl : τs_f[f]? = some τ_f)
      (hp : ps = Proj.consField T n f :: P) (hp' : ps' = PathElem.field f :: Pi)
      (ha : Ty.PlaceProj Γ τ_f P k τ' Pi),
      motive v ps k τ' ps' (.fieldConsOld he hl hp hp' ha))
    {v : Ty} {ps : List Proj} {k : Capa} {τ' : Ty} {ps' : PathElems}
    (h : Ty.PlaceProj Γ v ps k τ' ps') : motive v ps k τ' ps' h := by
  cases h using Ty.PlaceProj.casesOn with
  | base hp hp' => exact base hp rfl hp'
  | derefBox he hp hp' ha => exact derefBox he hp hp' ha
  | derefMutBorrow he hp hp' ha hk => exact derefMutBorrow he hp hp' (Ty.PlaceProj.capa_old hk) ha
  | derefShrBorrow he hp hp' ha hk => exact derefShrBorrow he hp hp' hk ha
  | enterMutLoan he hp' hd ha => exact enterMutLoan he hd rfl hp' ha
  | enterShrLoan he hp' hk ha => exact enterShrLoan he hk rfl hp' ha
  | enterResLoan he hp' hl hk ha =>
      exact enterResLoan he hl (Ty.PlaceProj.capa_old hk) rfl hp' ha
  | fieldTuple he hp hp' hi ha => exact fieldTuple he (List.getElem?_eq_getElem hi) hp hp' ha
  | fieldCons he hp hp' hf ha => exact fieldCons he (List.getElem?_eq_getElem hf) hp hp' ha

theorem Env.PlaceProj.baseOld {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ' : Ty}
    {π : Path} {i : Nat} {τ : Ty} {Pi : PathElems}
    (hf : Ω.pos p.var = some i) (hl : Ω.lookup i = some τ)
    (ha : Ty.PlaceProj Γ τ p.projs k τ' Pi) (hπ : π = ⟨i, Pi⟩) : Env.PlaceProj Γ Ω p k τ' π :=
  .base rfl hπ hf hl ha

/-- `Env.PlaceProj`, analysed by cases with its former rule. -/
@[cases_eliminator]
theorem Env.PlaceProj.legacyCases {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ' : Ty}
    {π : Path} {motive : Env.PlaceProj Γ Ω p k τ' π → Prop}
    (base : ∀ {i : Nat} {τ : Ty} {Pi : PathElems}
      (hf : Ω.pos p.var = some i) (hl : Ω.lookup i = some τ)
      (ha : Ty.PlaceProj Γ τ p.projs k τ' Pi) (hπ : π = ⟨i, Pi⟩),
      motive (.baseOld hf hl ha hπ))
    (h : Env.PlaceProj Γ Ω p k τ' π) : motive h := by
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

theorem Compat.reflOld {D : DeclCtx} {v₀ τ : Ty} (h : v₀ = τ) : Compat D v₀ τ := by
  subst h
  exact .refl

theorem Compat.consAdtOld {D : DeclCtx} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
    {n : Nat} {αs' : List (Option Lifetime)} {τs τs' υs τf : List Ty}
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

/-- The minor premise of `Compat-Variants-Adt` in `Compat.legacyRec`. -/
def Compat.LegacyMinor.variantsAdt {D : DeclCtx}
    (motive : (v₀ v₁ : Ty) → Compat D v₀ v₁ → Prop) : Prop :=
  ∀ {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
    {αs' : List (Option Lifetime)} {τs τs' : List Ty} {V : List (Option (List Ty))}
    {σ : Subst} (he₀ : v₀ = .variants T τs V) (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
    (hT : D.HasTypeDecl T T_d) (hα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length) (harity : τs'.length = T_d.typeVars.length)
    (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hV : V.length = T_d.constructors.length)
    (hne : ∃ n, Variants.lookup V n ≠ none) (hσ : σ = T_d.substParams αs' τs')
    (hlenυ : ∀ n υs, Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length)
    (hυs : ∀ n υs, Variants.lookup V n = some υs →
      ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
        Compat D υs[k] (Ty.subst σ (T_d.ctor n).fields[k])),
    (∀ j (hj : j < τs.length), motive τs[j] τs'[j] (hτs j hj)) →
    (∀ n υs (h : Variants.lookup V n = some υs) k (hk : k < υs.length)
      (hk' : k < (T_d.ctor n).fields.length),
      motive υs[k] (Ty.subst σ (T_d.ctor n).fields[k]) (hυs n υs h k hk hk')) →
    motive v₀ v₁ (.variantsAdt he₀ he₁ hT hα hlenτ harity hτs hV hne hσ hlenυ hυs)

/-- The case `Compat-Variants-Adt` of `Compat.legacyCases`. -/
def Compat.LegacyCase.variantsAdt {D : DeclCtx}
    (motive : (v₀ v₁ : Ty) → Compat D v₀ v₁ → Prop) : Prop :=
  ∀ {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl}
    {αs' : List (Option Lifetime)} {τs τs' : List Ty} {V : List (Option (List Ty))}
    {σ : Subst} (he₀ : v₀ = .variants T τs V) (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
    (hT : D.HasTypeDecl T T_d) (hα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length) (harity : τs'.length = T_d.typeVars.length)
    (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hV : V.length = T_d.constructors.length)
    (hne : ∃ n, Variants.lookup V n ≠ none) (hσ : σ = T_d.substParams αs' τs')
    (hlenυ : ∀ n υs, Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length)
    (hυs : ∀ n υs, Variants.lookup V n = some υs →
      ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
        Compat D υs[k] (Ty.subst σ (T_d.ctor n).fields[k])),
    motive v₀ v₁ (.variantsAdt he₀ he₁ hT hα hlenτ harity hτs hV hne hσ hlenυ hυs)

/-- `Compat`, eliminated with its former rules. `Compat-Cons-Adt` now also
    states the arity of the type arguments, passed last. -/
theorem Compat.legacyRecRaw {D : DeclCtx} {motive : (v₀ v₁ : Ty) → Compat D v₀ v₁ → Prop}
    (refl : ∀ {v₀ τ : Ty} (h : v₀ = τ), motive v₀ τ (.reflOld h))
    (symm : ∀ {τ τ' : Ty} (h : Compat D τ' τ), motive τ' τ h → motive τ τ' (.symm h))
    (trans : ∀ {τ τ' τ'' : Ty} (h₁ : Compat D τ τ'') (h₂ : Compat D τ'' τ'),
      motive τ τ'' h₁ → motive τ'' τ' h₂ → motive τ τ' (.trans h₁ h₂))
    (tuple : ∀ {v₀ v₁ : Ty} {τs τs' : List Ty} (he₀ : v₀ = .tuple τs)
      (he₁ : v₁ = .tuple τs') (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), Compat D τs[i] τs'[i]),
      (∀ i (hi : i < τs.length), motive τs[i] τs'[i] (h i hi)) →
      motive v₀ v₁ (.tuple he₀ he₁ hlen h))
    (literalValue : ∀ {v₀ v₁ : Ty} {lit : Literal.Val} (he₀ : v₀ = .lit (.val lit))
      (he₁ : v₁ = lit.toType), motive v₀ v₁ (.literalValue he₀ he₁))
    (mutBorrow : ∀ {v₀ v₁ : Ty} {α β : Option Lifetime} {τ₁ τ'₁ τ₂ τ'₂ : Ty}
      (he₀ : v₀ = .mutBorrow α τ₁ τ₂) (he₁ : v₁ = .mutBorrow β τ'₁ τ'₂)
      (h₁ : Compat D τ₁ τ'₁) (h₂ : Compat D τ₂ τ'₂),
      motive τ₁ τ'₁ h₁ → motive τ₂ τ'₂ h₂ → motive v₀ v₁ (.mutBorrow he₀ he₁ h₁ h₂))
    (shrBorrow : ∀ {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty}
      (he₀ : v₀ = .shrBorrow α τ) (he₁ : v₁ = .shrBorrow β τ') (h : Compat D τ τ'),
      motive τ τ' h → motive v₀ v₁ (.shrBorrow he₀ he₁ h))
    (box : ∀ {v₀ v₁ τ τ' : Ty} (he₀ : v₀ = .box τ) (he₁ : v₁ = .box τ')
      (h : Compat D τ τ'), motive τ τ' h → motive v₀ v₁ (.box he₀ he₁ h))
    (mutLoan : ∀ {v₀ τ' : Ty} {α : Option Lifetime} {τ : Ty}
      (he₀ : v₀ = .mutLoan α τ) (h : Compat D τ τ'),
      motive τ τ' h → motive v₀ τ' (.mutLoan he₀ h))
    (shrLoan : ∀ {v₀ τ' : Ty} {α : Option Lifetime} {τ : Ty}
      (he₀ : v₀ = .shrLoan α τ) (h : Compat D τ τ'),
      motive τ τ' h → motive v₀ τ' (.shrLoan he₀ h))
    (resBorrow : ∀ {v₀ τ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}
      (he₀ : v₀ = .resBorrow α τ_p β τ_f) (h : Compat D (.mutBorrow β τ_f τ_p) τ),
      motive (.mutBorrow β τ_f τ_p) τ h → motive v₀ τ (.resBorrow he₀ h))
    (resLoan : ∀ {v₀ τ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
      (he₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (h₁ : Compat D τ_p τ_c)
      (h₂ : Compat D τ_c τ_f) (h₃ : Compat D τ_c τ),
      motive τ_p τ_c h₁ → motive τ_c τ_f h₂ → motive τ_c τ h₃ →
        motive v₀ τ (.resLoan he₀ h₁ h₂ h₃))
    (bot : ∀ {v₀ τ' : Ty} {τ : Ty} (he₀ : v₀ = .bot τ) (h : Compat D τ τ'),
      motive τ τ' h → motive v₀ τ' (.bot he₀ h))
    (adt : ∀ {v₀ v₁ : Ty} {T : String} {αs αs' : List (Option Lifetime)}
      {τs τs' : List Ty} (he₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs)
      (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs') (hlenα : αs.length = αs'.length)
      (hlen : τs.length = τs'.length) (h : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]),
      (∀ j (hj : j < τs.length), motive τs[j] τs'[j] (h j hj)) →
      motive v₀ v₁ (.adt he₀ he₁ hlenα hlen h))
    (consAdt : ∀ {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Ty}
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
    (fnPtr : ∀ {v₀ v₁ : Ty} {n n' : Nat} {C C' : List LftVarConstraint}
      {τs τs' : List Ty} {τ τ' : Ty} {γs γs' : List Lifetime}
      (he₀ : v₀ = .fnPtr n C τs τ) (he₁ : v₁ = .fnPtr n' C' τs' τ')
      (hγ : γs.length = n) (hγ' : γs'.length = n') (hlen : τs.length = τs'.length)
      (hC : LftVarConstraint.Closed (LftVarConstraint.open (γs.map some) 0 C))
      (hC' : LftVarConstraint.Closed (LftVarConstraint.open (γs'.map some) 0 C'))
      (hτs : ∀ k (hk : k < τs.length),
        Compat D (τs[k].open (γs.map some)) (τs'[k].open (γs'.map some)))
      (hτ : Compat D (τ.open (γs.map some)) (τ'.open (γs'.map some))),
      (∀ k (hk : k < τs.length), motive (τs[k].open (γs.map some))
        (τs'[k].open (γs'.map some)) (hτs k hk)) →
      motive (τ.open (γs.map some)) (τ'.open (γs'.map some)) hτ →
      motive v₀ v₁ (.fnPtr he₀ he₁ hγ hγ' hlen hC hC' hτs hτ))
    (symbolic : ∀ {v₀ τ : Ty} {s : SymbolicId} {τ_lit : Literal.Ty}
      (he₀ : v₀ = .symbolic s τ_lit) (h : Compat D (.lit τ_lit) τ),
      motive (.lit τ_lit) τ h → motive v₀ τ (.symbolic he₀ h))
    (ifThenElse : ∀ {v₀ τ' τ₀ τ₁ : Ty} {s : SymbolicId}
      (he₀ : v₀ = .ifThenElse s τ₀ τ₁) (h₀ : Compat D τ₀ τ') (h₁ : Compat D τ₁ τ'),
      motive τ₀ τ' h₀ → motive τ₁ τ' h₁ → motive v₀ τ' (.ifThenElse he₀ h₀ h₁))
    (variantsAdt : Compat.LegacyMinor.variantsAdt motive)
    {v₀ v₁ : Ty} (h : Compat D v₀ v₁) : motive v₀ v₁ h := by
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
  | variantsAdt he₀ he₁ hT hα hlenτ harity hτs hV hne hσ hlenυ hυs ihτs ihυs =>
      exact variantsAdt he₀ he₁ hT hα hlenτ harity hτs hV hne hσ hlenυ hυs ihτs ihυs

/- `Compat`, eliminated with its former rules (`Compat.legacyRecRaw`, with its
   minor premises spelled out). -/
derive_unfolded Compat.legacyRec from Compat.legacyRecRaw unfolding [Compat.LegacyMinor]

attribute [induction_eliminator] Compat.legacyRec

/-- `Compat`, analysed by cases with its former rules. `Compat-Cons-Adt` now
    also states the arity of the type arguments, passed last. -/
theorem Compat.legacyCasesRaw {D : DeclCtx} {motive : (v₀ v₁ : Ty) → Compat D v₀ v₁ → Prop}
    (refl : ∀ {v₀ τ : Ty} (h : v₀ = τ), motive v₀ τ (.reflOld h))
    (symm : ∀ {τ τ' : Ty} (h : Compat D τ' τ), motive τ τ' (.symm h))
    (trans : ∀ {τ τ' τ'' : Ty} (h₁ : Compat D τ τ'') (h₂ : Compat D τ'' τ'),
      motive τ τ' (.trans h₁ h₂))
    (tuple : ∀ {v₀ v₁ : Ty} {τs τs' : List Ty} (he₀ : v₀ = .tuple τs)
      (he₁ : v₁ = .tuple τs') (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), Compat D τs[i] τs'[i]),
      motive v₀ v₁ (.tuple he₀ he₁ hlen h))
    (literalValue : ∀ {v₀ v₁ : Ty} {lit : Literal.Val} (he₀ : v₀ = .lit (.val lit))
      (he₁ : v₁ = lit.toType), motive v₀ v₁ (.literalValue he₀ he₁))
    (mutBorrow : ∀ {v₀ v₁ : Ty} {α β : Option Lifetime} {τ₁ τ'₁ τ₂ τ'₂ : Ty}
      (he₀ : v₀ = .mutBorrow α τ₁ τ₂) (he₁ : v₁ = .mutBorrow β τ'₁ τ'₂)
      (h₁ : Compat D τ₁ τ'₁) (h₂ : Compat D τ₂ τ'₂),
      motive v₀ v₁ (.mutBorrow he₀ he₁ h₁ h₂))
    (shrBorrow : ∀ {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty}
      (he₀ : v₀ = .shrBorrow α τ) (he₁ : v₁ = .shrBorrow β τ') (h : Compat D τ τ'),
      motive v₀ v₁ (.shrBorrow he₀ he₁ h))
    (box : ∀ {v₀ v₁ τ τ' : Ty} (he₀ : v₀ = .box τ) (he₁ : v₁ = .box τ')
      (h : Compat D τ τ'), motive v₀ v₁ (.box he₀ he₁ h))
    (mutLoan : ∀ {v₀ τ' : Ty} {α : Option Lifetime} {τ : Ty}
      (he₀ : v₀ = .mutLoan α τ) (h : Compat D τ τ'), motive v₀ τ' (.mutLoan he₀ h))
    (shrLoan : ∀ {v₀ τ' : Ty} {α : Option Lifetime} {τ : Ty}
      (he₀ : v₀ = .shrLoan α τ) (h : Compat D τ τ'), motive v₀ τ' (.shrLoan he₀ h))
    (resBorrow : ∀ {v₀ τ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}
      (he₀ : v₀ = .resBorrow α τ_p β τ_f) (h : Compat D (.mutBorrow β τ_f τ_p) τ),
      motive v₀ τ (.resBorrow he₀ h))
    (resLoan : ∀ {v₀ τ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
      (he₀ : v₀ = .resLoan α τ_p τ_c β τ_f) (h₁ : Compat D τ_p τ_c)
      (h₂ : Compat D τ_c τ_f) (h₃ : Compat D τ_c τ),
      motive v₀ τ (.resLoan he₀ h₁ h₂ h₃))
    (bot : ∀ {v₀ τ' : Ty} {τ : Ty} (he₀ : v₀ = .bot τ) (h : Compat D τ τ'),
      motive v₀ τ' (.bot he₀ h))
    (adt : ∀ {v₀ v₁ : Ty} {T : String} {αs αs' : List (Option Lifetime)}
      {τs τs' : List Ty} (he₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs)
      (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs') (hlenα : αs.length = αs'.length)
      (hlen : τs.length = τs'.length) (h : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]),
      motive v₀ v₁ (.adt he₀ he₁ hlenα hlen h))
    (consAdt : ∀ {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : Nat}
      {αs' : List (Option Lifetime)} {τs τs' υs τf : List Ty}
      (he₀ : v₀ = .cons T n τs υs) (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
      (hT : D.HasTypeDecl T T_d) (hα : αs'.length = T_d.lifetimes.length)
      (hlenτ : τs.length = τs'.length)
      (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
      (hn : n < T_d.constructors.length) (hf : T_d.fieldTypes n αs' τs' = τf)
      (hlenυ : υs.length = τf.length)
      (hυs : ∀ k (hk : k < υs.length), Compat D υs[k] τf[k])
      (harity : τs'.length = T_d.typeVars.length),
      motive v₀ v₁ (.consAdtOld he₀ he₁ hT hα hlenτ hτs hn hf hlenυ hυs harity))
    (fnPtr : ∀ {v₀ v₁ : Ty} {n n' : Nat} {C C' : List LftVarConstraint}
      {τs τs' : List Ty} {τ τ' : Ty} {γs γs' : List Lifetime}
      (he₀ : v₀ = .fnPtr n C τs τ) (he₁ : v₁ = .fnPtr n' C' τs' τ')
      (hγ : γs.length = n) (hγ' : γs'.length = n') (hlen : τs.length = τs'.length)
      (hC : LftVarConstraint.Closed (LftVarConstraint.open (γs.map some) 0 C))
      (hC' : LftVarConstraint.Closed (LftVarConstraint.open (γs'.map some) 0 C'))
      (hτs : ∀ k (hk : k < τs.length),
        Compat D (τs[k].open (γs.map some)) (τs'[k].open (γs'.map some)))
      (hτ : Compat D (τ.open (γs.map some)) (τ'.open (γs'.map some))),
      motive v₀ v₁ (.fnPtr he₀ he₁ hγ hγ' hlen hC hC' hτs hτ))
    (symbolic : ∀ {v₀ τ : Ty} {s : SymbolicId} {τ_lit : Literal.Ty}
      (he₀ : v₀ = .symbolic s τ_lit) (h : Compat D (.lit τ_lit) τ),
      motive v₀ τ (.symbolic he₀ h))
    (ifThenElse : ∀ {v₀ τ' τ₀ τ₁ : Ty} {s : SymbolicId}
      (he₀ : v₀ = .ifThenElse s τ₀ τ₁) (h₀ : Compat D τ₀ τ') (h₁ : Compat D τ₁ τ'),
      motive v₀ τ' (.ifThenElse he₀ h₀ h₁))
    (variantsAdt : Compat.LegacyCase.variantsAdt motive)
    {v₀ v₁ : Ty} (h : Compat D v₀ v₁) : motive v₀ v₁ h := by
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
  | variantsAdt he₀ he₁ hT hα hlenτ harity hτs hV hne hσ hlenυ hυs =>
      exact variantsAdt he₀ he₁ hT hα hlenτ harity hτs hV hne hσ hlenυ hυs

/- `Compat`, analysed by cases with its former rules (`Compat.legacyCasesRaw`,
   with its cases spelled out). -/
derive_unfolded Compat.legacyCases from Compat.legacyCasesRaw unfolding [Compat.LegacyCase]

attribute [cases_eliminator] Compat.legacyCases

/-! ### `Ty.WellFormed` -/

theorem Ty.WellFormed.tupleOld {D : DeclCtx} {Δ : TyVarCtx} {v : Ty} {τs : List Ty}
    (he : v = .tuple τs) (h : ∀ τ ∈ τs, WellFormed D Δ τ) : WellFormed D Δ v :=
  .tuple he (fun _ hi => h _ (List.getElem_mem hi))

theorem Ty.WellFormed.adtOld {D : DeclCtx} {Δ : TyVarCtx} {v : Ty} {T : String}
    {αs : List (Option Lifetime)} {τs : List Ty} {T_d : TypeDecl}
    (he : v = .adt T (αs.map LftVar.ofOpt) τs) (hT : D.HasTypeDecl T T_d)
    (hα : T_d.lifetimes.length = αs.length) (hτ : T_d.typeVars.length = τs.length)
    (h : ∀ τ ∈ τs, WellFormed D Δ τ) : WellFormed D Δ v :=
  .adt he hT hα hτ (fun _ hj => h _ (List.getElem_mem hj))

theorem Ty.WellFormed.consOld {D : DeclCtx} {Δ : TyVarCtx} {v : Ty} {T : String}
    {n : Nat} {τs υs : List Ty} {T_d : TypeDecl}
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

theorem Ty.WellFormed.fnPtrOld {D : DeclCtx} {Δ : TyVarCtx} {v : Ty} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} {βs : List Lifetime}
    (he : v = .fnPtr n C τs τ) (hβ : βs.length = n)
    (hC : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C))
    (hτs : ∀ τ_k ∈ τs, WellFormed D Δ (τ_k.open (βs.map some)))
    (hτ : WellFormed D Δ (τ.open (βs.map some))) : WellFormed D Δ v :=
  .fnPtr he hβ hC (fun _ hk => hτs _ (List.getElem_mem hk)) hτ

/-- The minor premise of `WellFormed-Variants` in `Ty.WellFormed.legacyRec`. -/
def Ty.WellFormed.LegacyMinor.variants {D : DeclCtx} {Δ : TyVarCtx}
    (motive : (v : Ty) → Ty.WellFormed D Δ v → Prop) : Prop :=
  ∀ {v : Ty} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    {T_d : TypeDecl} {σ : Subst} (he : v = .variants T τs V)
    (hτs : ∀ j (hj : j < τs.length), WellFormed D Δ τs[j])
    (hT : D.HasTypeDecl T T_d) (hτ : T_d.typeVars.length = τs.length)
    (hV : T_d.constructors.length = V.length)
    (hne : ∃ n, Variants.lookup V n ≠ none)
    (hσ : σ = T_d.substParams T_d.emptyLftArgs τs)
    (hlen : ∀ n υs, Variants.lookup V n = some υs → (T_d.ctor n).fields.length = υs.length)
    (hcomp : ∀ n υs, Variants.lookup V n = some υs →
      ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
        Compat D (Ty.subst σ (T_d.ctor n).fields[k]) υs[k])
    (hυs : ∀ n υs, Variants.lookup V n = some υs →
      ∀ k (hk : k < υs.length), WellFormed D Δ υs[k]),
    (∀ j (hj : j < τs.length), motive τs[j] (hτs j hj)) →
    (∀ n υs (h : Variants.lookup V n = some υs) k (hk : k < υs.length),
      motive υs[k] (hυs n υs h k hk)) →
    motive v (.variants he hτs hT hτ hV hne hσ hlen hcomp hυs)

/-- The case `WellFormed-Variants` of `Ty.WellFormed.legacyCases`. -/
def Ty.WellFormed.LegacyCase.variants {D : DeclCtx} {Δ : TyVarCtx}
    (motive : (v : Ty) → Ty.WellFormed D Δ v → Prop) : Prop :=
  ∀ {v : Ty} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    {T_d : TypeDecl} {σ : Subst} (he : v = .variants T τs V)
    (hτs : ∀ j (hj : j < τs.length), WellFormed D Δ τs[j])
    (hT : D.HasTypeDecl T T_d) (hτ : T_d.typeVars.length = τs.length)
    (hV : T_d.constructors.length = V.length)
    (hne : ∃ n, Variants.lookup V n ≠ none)
    (hσ : σ = T_d.substParams T_d.emptyLftArgs τs)
    (hlen : ∀ n υs, Variants.lookup V n = some υs → (T_d.ctor n).fields.length = υs.length)
    (hcomp : ∀ n υs, Variants.lookup V n = some υs →
      ∀ k (hk : k < υs.length) (hk' : k < (T_d.ctor n).fields.length),
        Compat D (Ty.subst σ (T_d.ctor n).fields[k]) υs[k])
    (hυs : ∀ n υs, Variants.lookup V n = some υs →
      ∀ k (hk : k < υs.length), WellFormed D Δ υs[k]),
    motive v (.variants he hτs hT hτ hV hne hσ hlen hcomp hυs)

/-- `Ty.WellFormed`, eliminated with its former rules (lists quantified by
    membership). -/
theorem Ty.WellFormed.legacyRecRaw {D : DeclCtx} {Δ : TyVarCtx}
    {motive : (v : Ty) → WellFormed D Δ v → Prop}
    (lit : ∀ {v : Ty} {τ_lit : Literal.Ty} (he : v = .lit τ_lit), motive v (.lit he))
    (var : ∀ {v : Ty} {a : String} (he : v = .var a) (ha : a ∈ Δ.names),
      motive v (.var he ha))
    (tuple : ∀ {v : Ty} {τs : List Ty} (he : v = .tuple τs)
      (h : ∀ τ ∈ τs, WellFormed D Δ τ),
      (∀ τ (hτ : τ ∈ τs), motive τ (h τ hτ)) → motive v (.tupleOld he h))
    (adt : ∀ {v : Ty} {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
      {T_d : TypeDecl} (he : v = .adt T (αs.map LftVar.ofOpt) τs) (hT : D.HasTypeDecl T T_d)
      (hα : T_d.lifetimes.length = αs.length) (hτ : T_d.typeVars.length = τs.length)
      (h : ∀ τ ∈ τs, WellFormed D Δ τ),
      (∀ τ (hτ : τ ∈ τs), motive τ (h τ hτ)) → motive v (.adtOld he hT hα hτ h))
    (cons : ∀ {v : Ty} {T : String} {n : Nat} {τs υs : List Ty} {T_d : TypeDecl}
      (he : v = .cons T n τs υs) (hτs : ∀ τ ∈ τs, WellFormed D Δ τ)
      (hT : D.HasTypeDecl T T_d) (hτ : T_d.typeVars.length = τs.length)
      (hn : n < T_d.constructors.length) (hlen : (T_d.ctor n).fields.length = υs.length)
      (hcomp : ∀ k (hk : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length)
        (hk' : k < υs.length), Compat D (T_d.fieldTypes n T_d.emptyLftArgs τs)[k] υs[k])
      (hυs : ∀ υ ∈ υs, WellFormed D Δ υ),
      (∀ τ (hτ' : τ ∈ τs), motive τ (hτs τ hτ')) →
      (∀ υ (hυ : υ ∈ υs), motive υ (hυs υ hυ)) →
      motive v (.consOld he hτs hT hτ hn hlen hcomp hυs))
    (box : ∀ {v τ : Ty} (he : v = .box τ) (h : WellFormed D Δ τ),
      motive τ h → motive v (.box he h))
    (mutBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty}
      (he : v = .mutBorrow α τ_p τ_c) (hc : Compat D τ_p τ_c) (hp : WellFormed D Δ τ_p)
      (hcur : WellFormed D Δ τ_c),
      motive τ_p hp → motive τ_c hcur → motive v (.mutBorrow he hc hp hcur))
    (shrBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}
      (he : v = .shrBorrow α τ) (h : WellFormed D Δ τ),
      motive τ h → motive v (.shrBorrow he h))
    (mutLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}
      (he : v = .mutLoan α τ) (h : WellFormed D Δ τ),
      motive τ h → motive v (.mutLoan he h))
    (shrLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}
      (he : v = .shrLoan α τ) (h : WellFormed D Δ τ),
      motive τ h → motive v (.shrLoan he h))
    (resBorrow : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}
      (he : v = .resBorrow α τ_p β τ_f) (hc : Compat D τ_p τ_f) (hp : WellFormed D Δ τ_p)
      (hf : WellFormed D Δ τ_f),
      motive τ_p hp → motive τ_f hf → motive v (.resBorrow he hc hp hf))
    (resLoan : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
      (he : v = .resLoan α τ_p τ_c β τ_f) (hc₁ : Compat D τ_p τ_c) (hc₂ : Compat D τ_p τ_f)
      (hp : WellFormed D Δ τ_p) (hcur : WellFormed D Δ τ_c) (hf : WellFormed D Δ τ_f),
      motive τ_p hp → motive τ_c hcur → motive τ_f hf →
        motive v (.resLoan he hc₁ hc₂ hp hcur hf))
    (bot : ∀ {v τ : Ty} (he : v = .bot τ) (h : WellFormed D Δ τ),
      motive τ h → motive v (.bot he h))
    (symbolic : ∀ {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty}
      (he : v = .symbolic s τ_lit), motive v (.symbolic he))
    (ifThenElse : ∀ {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty}
      (he : v = .ifThenElse s τ₀ τ₁) (hc : Compat D τ₀ τ₁) (h₀ : WellFormed D Δ τ₀)
      (h₁ : WellFormed D Δ τ₁),
      motive τ₀ h₀ → motive τ₁ h₁ → motive v (.ifThenElse he hc h₀ h₁))
    (variants : Ty.WellFormed.LegacyMinor.variants motive)
    (fnPtr : ∀ {v : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty}
      {τ : Ty} {βs : List Lifetime} (he : v = .fnPtr n C τs τ) (hβ : βs.length = n)
      (hC : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C))
      (hτs : ∀ τ_k ∈ τs, WellFormed D Δ (τ_k.open (βs.map some)))
      (hτ : WellFormed D Δ (τ.open (βs.map some))),
      (∀ τ_k (hk : τ_k ∈ τs), motive (τ_k.open (βs.map some)) (hτs τ_k hk)) →
      motive (τ.open (βs.map some)) hτ →
      motive v (.fnPtrOld he hβ hC hτs hτ))
    {v : Ty} (h : WellFormed D Δ v) : motive v h := by
  induction h using Ty.WellFormed.rec with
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
  | variants he hτs hT hτ hV hne hσ hlen hcomp hυs ihτs ihυs =>
      exact variants he hτs hT hτ hV hne hσ hlen hcomp hυs ihτs ihυs
  | @fnPtr v n C τs τ βs he hβ hC hτs hτ ihs ih =>
      have hτs' : ∀ τ_k ∈ τs, WellFormed D Δ (τ_k.open (βs.map some)) := by
        intro τ_k hk
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
        exact hτs i hi
      refine fnPtr he hβ hC hτs' hτ (fun τ_k hk => ?_) ih
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      exact ihs i hi

/- `Ty.WellFormed`, eliminated with its former rules
   (`Ty.WellFormed.legacyRecRaw`, with its minor premises spelled out). -/
derive_unfolded Ty.WellFormed.legacyRec from Ty.WellFormed.legacyRecRaw
  unfolding [Ty.WellFormed.LegacyMinor]

attribute [induction_eliminator] Ty.WellFormed.legacyRec

/-- `Ty.WellFormed`, analysed by cases with its former rules. -/
theorem Ty.WellFormed.legacyCasesRaw {D : DeclCtx} {Δ : TyVarCtx}
    {motive : (v : Ty) → WellFormed D Δ v → Prop}
    (lit : ∀ {v : Ty} {τ_lit : Literal.Ty} (he : v = .lit τ_lit), motive v (.lit he))
    (var : ∀ {v : Ty} {a : String} (he : v = .var a) (ha : a ∈ Δ.names),
      motive v (.var he ha))
    (tuple : ∀ {v : Ty} {τs : List Ty} (he : v = .tuple τs)
      (h : ∀ τ ∈ τs, WellFormed D Δ τ), motive v (.tupleOld he h))
    (adt : ∀ {v : Ty} {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
      {T_d : TypeDecl} (he : v = .adt T (αs.map LftVar.ofOpt) τs) (hT : D.HasTypeDecl T T_d)
      (hα : T_d.lifetimes.length = αs.length) (hτ : T_d.typeVars.length = τs.length)
      (h : ∀ τ ∈ τs, WellFormed D Δ τ), motive v (.adtOld he hT hα hτ h))
    (cons : ∀ {v : Ty} {T : String} {n : Nat} {τs υs : List Ty} {T_d : TypeDecl}
      (he : v = .cons T n τs υs) (hτs : ∀ τ ∈ τs, WellFormed D Δ τ)
      (hT : D.HasTypeDecl T T_d) (hτ : T_d.typeVars.length = τs.length)
      (hn : n < T_d.constructors.length) (hlen : (T_d.ctor n).fields.length = υs.length)
      (hcomp : ∀ k (hk : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length)
        (hk' : k < υs.length), Compat D (T_d.fieldTypes n T_d.emptyLftArgs τs)[k] υs[k])
      (hυs : ∀ υ ∈ υs, WellFormed D Δ υ),
      motive v (.consOld he hτs hT hτ hn hlen hcomp hυs))
    (box : ∀ {v τ : Ty} (he : v = .box τ) (h : WellFormed D Δ τ), motive v (.box he h))
    (mutBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty}
      (he : v = .mutBorrow α τ_p τ_c) (hc : Compat D τ_p τ_c) (hp : WellFormed D Δ τ_p)
      (hcur : WellFormed D Δ τ_c), motive v (.mutBorrow he hc hp hcur))
    (shrBorrow : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}
      (he : v = .shrBorrow α τ) (h : WellFormed D Δ τ), motive v (.shrBorrow he h))
    (mutLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}
      (he : v = .mutLoan α τ) (h : WellFormed D Δ τ), motive v (.mutLoan he h))
    (shrLoan : ∀ {v : Ty} {α : Option Lifetime} {τ : Ty}
      (he : v = .shrLoan α τ) (h : WellFormed D Δ τ), motive v (.shrLoan he h))
    (resBorrow : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty}
      (he : v = .resBorrow α τ_p β τ_f) (hc : Compat D τ_p τ_f) (hp : WellFormed D Δ τ_p)
      (hf : WellFormed D Δ τ_f), motive v (.resBorrow he hc hp hf))
    (resLoan : ∀ {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty}
      (he : v = .resLoan α τ_p τ_c β τ_f) (hc₁ : Compat D τ_p τ_c) (hc₂ : Compat D τ_p τ_f)
      (hp : WellFormed D Δ τ_p) (hcur : WellFormed D Δ τ_c) (hf : WellFormed D Δ τ_f),
      motive v (.resLoan he hc₁ hc₂ hp hcur hf))
    (bot : ∀ {v τ : Ty} (he : v = .bot τ) (h : WellFormed D Δ τ), motive v (.bot he h))
    (symbolic : ∀ {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty}
      (he : v = .symbolic s τ_lit), motive v (.symbolic he))
    (ifThenElse : ∀ {v : Ty} {s : SymbolicId} {τ₀ τ₁ : Ty}
      (he : v = .ifThenElse s τ₀ τ₁) (hc : Compat D τ₀ τ₁) (h₀ : WellFormed D Δ τ₀)
      (h₁ : WellFormed D Δ τ₁), motive v (.ifThenElse he hc h₀ h₁))
    (variants : Ty.WellFormed.LegacyCase.variants motive)
    (fnPtr : ∀ {v : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty}
      {τ : Ty} {βs : List Lifetime} (he : v = .fnPtr n C τs τ) (hβ : βs.length = n)
      (hC : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C))
      (hτs : ∀ τ_k ∈ τs, WellFormed D Δ (τ_k.open (βs.map some)))
      (hτ : WellFormed D Δ (τ.open (βs.map some))),
      motive v (.fnPtrOld he hβ hC hτs hτ))
    {v : Ty} (h : WellFormed D Δ v) : motive v h := by
  induction h using Ty.WellFormed.legacyRec with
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
  | variants he hτs hT hτ hV hne hσ hlen hcomp hυs =>
      exact variants he hτs hT hτ hV hne hσ hlen hcomp hυs
  | fnPtr he hβ hC hτs hτ => exact fnPtr he hβ hC hτs hτ

/- `Ty.WellFormed`, analysed by cases with its former rules
   (`Ty.WellFormed.legacyCasesRaw`, with its cases spelled out). -/
derive_unfolded Ty.WellFormed.legacyCases from Ty.WellFormed.legacyCasesRaw
  unfolding [Ty.WellFormed.LegacyCase]

attribute [cases_eliminator] Ty.WellFormed.legacyCases

/-- `well_formed(𝒟, Δ, Ω)`, as the former `List.Forall`. -/
theorem Env.WellFormed_iff_forall {D : DeclCtx} {Δ : TyVarCtx} {Ω : Env} :
    Ω.WellFormed D Δ ↔ Ω.bindings.Forall (fun p => p.2.WellFormed D Δ) := by
  rw [List.forall_iff_forall_mem]
  exact ⟨fun h p hp => h p.1 p.2 hp, fun h x τ hp => h (x, τ) hp⟩

end BorrowCheck.BC

end
