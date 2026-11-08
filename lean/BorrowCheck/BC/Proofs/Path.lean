module

public import BorrowCheck.BC.Path
public import BorrowCheck.BC.Proofs.LftVar
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

/-!
# Properties of BC path access

Path concatenation, injectivity (determinism) of reads and writes, and the interaction of
writes with reads at disjoint / prefixed paths, for the BC `Read`/`Write`/`EnvRead`/`EnvWrite`
judgements.
-/

namespace BorrowCheck.BC

@[simp] theorem Path.append_pos (π : Path) (pe : PathElems) :
    (π ++ pe).pos = π.pos := rfl

@[simp] theorem Path.append_projs (π : Path) (pe : PathElems) :
    (π ++ pe).projs = π.projs ++ pe := rfl

/-! ### A. Prefix characterization -/

/-- A list prefix `π <+: π'` exhibits the suffix: `π' = π ++ π''`. -/
private theorem PathElems.isPrefix_exists_append {π π' : PathElems} (h : π <+: π') :
    ∃ π'', π' = π ++ π'' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht.symm⟩

/-! ### B. Read concatenation -/

private theorem Read.append {v₀ v₁ v₂ : Value} {π₀ π₁ : PathElems} (h₀ : Read v₀ π₀ v₁) (h₁ : Read v₁ π₁ v₂) :
    Read v₀ (π₀ ++ π₁) v₂ := by
  induction h₀ with
  | base hp he => subst hp; subst he; exact h₁
  | derefBox he0 hp _ ih => subst he0; subst hp; exact Read.derefBox rfl rfl (ih h₁)
  | derefMutBorrow he0 hp _ ih => subst he0; subst hp; exact Read.derefMutBorrow rfl rfl (ih h₁)
  | derefShrBorrow he0 hp _ ih => subst he0; subst hp; exact Read.derefShrBorrow rfl rfl (ih h₁)
  | mutLoan he0 hp _ ih => subst he0; subst hp; exact Read.mutLoan rfl rfl (ih h₁)
  | shrLoan he0 hp _ ih => subst he0; subst hp; exact Read.shrLoan rfl rfl (ih h₁)
  | resLoan he0 hp _ ih => subst he0; subst hp; exact Read.resLoan rfl rfl (ih h₁)
  | fieldTuple he0 hlookup hp _ ih =>
      subst he0
      subst hp
      exact Read.fieldTupleOld rfl hlookup rfl (ih h₁)
  | fieldCons he0 hlookup hp _ ih =>
      subst he0
      subst hp
      exact Read.fieldConsOld rfl hlookup rfl (ih h₁)

private theorem Read.split {v₀ v₂ : Value} {π₀ π₁ : PathElems} (h : Read v₀ (π₀ ++ π₁) v₂) :
    ∃ v₁, Read v₀ π₀ v₁ ∧ Read v₁ π₁ v₂ := by
  induction π₀ generalizing v₀ with
  | nil => exact ⟨v₀, Read.baseOld rfl rfl, h⟩
  | cons e P ih =>
      cases h with
      | base hp _ => simp at hp
      | derefBox he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.derefBox he0 rfl h1, h2⟩
      | derefMutBorrow he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.derefMutBorrow he0 rfl h1, h2⟩
      | derefShrBorrow he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.derefShrBorrow he0 rfl h1, h2⟩
      | mutLoan he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.mutLoan he0 rfl h1, h2⟩
      | shrLoan he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.shrLoan he0 rfl h1, h2⟩
      | resLoan he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.resLoan he0 rfl h1, h2⟩
      | fieldTuple he0 hlookup hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.fieldTupleOld he0 hlookup rfl h1, h2⟩
      | fieldCons he0 hlookup hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.fieldConsOld he0 hlookup rfl h1, h2⟩

private theorem EnvRead.append {v₁ v₂ : Value} {π₀ π₁ : PathElems} {pos : Nat}
    {env : Env} (h₀ : EnvRead env ⟨pos, π₀⟩ v₁) (h₁ : Read v₁ π₁ v₂) :
    EnvRead env ⟨pos, π₀ ++ π₁⟩ v₂ := by
  cases h₀ with
  | base hl hr => exact EnvRead.baseOld hl (hr.append h₁)

private theorem EnvRead.split {v₂ : Value} {π₀ π₁ : PathElems} {pos : Nat} {env : Env}
    (h : EnvRead env ⟨pos, π₀ ++ π₁⟩ v₂) :
    ∃ v₁, EnvRead env ⟨pos, π₀⟩ v₁ ∧ Read v₁ π₁ v₂ := by
  cases h with
  | base hl hr =>
      obtain ⟨v₁, h1, h2⟩ := hr.split
      exact ⟨v₁, EnvRead.baseOld hl h1, h2⟩

/-! ### C. Write concatenation -/

private theorem Write.append {v₀ v₁ v₁' nt out : Value} {π₀ π₁ : PathElems}
    (hr : Read v₀ π₀ v₁) (hw₁ : Write v₁ π₁ nt v₁')
    (hw₀ : Write v₀ π₀ v₁' out) : Write v₀ (π₀ ++ π₁) nt out := by
  induction hr generalizing v₁' out with
  | base hp he =>
      subst hp; subst he
      cases hw₀ with
      | base _ ho => subst ho; exact hw₁
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | derefShrBorrow _ hp' _ _ => simp at hp'
      | mutLoan _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | resLoan _ hp' _ _ => simp at hp'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldCons _ _ hp' _ _ => simp at hp'
  | derefBox he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | base hp' _ => simp at hp'
      | derefBox he0' hp' ho hw₀' =>
          injection he0' with ht; injection hp' with _ hP; subst_vars
          exact Write.derefBox rfl rfl rfl (ih hw₁ hw₀')
      | derefMutBorrow he0' _ _ _ => simp at he0'
      | derefShrBorrow he0' _ _ _ => simp at he0'
      | mutLoan _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | resLoan _ hp' _ _ => simp at hp'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldCons _ _ hp' _ _ => simp at hp'
  | derefMutBorrow he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | base hp' _ => simp at hp'
      | derefBox he0' _ _ _ => simp at he0'
      | derefMutBorrow he0' hp' ho hw₀' =>
          injection he0' with hα hpr hcur; injection hp' with _ hP
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα; subst_vars
          exact Write.derefMutBorrow rfl rfl rfl (ih hw₁ hw₀')
      | derefShrBorrow he0' _ _ _ => simp at he0'
      | mutLoan _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | resLoan _ hp' _ _ => simp at hp'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldCons _ _ hp' _ _ => simp at hp'
  | derefShrBorrow he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | base hp' _ => simp at hp'
      | derefBox he0' _ _ _ => simp at he0'
      | derefMutBorrow he0' _ _ _ => simp at he0'
      | derefShrBorrow he0' hp' ho hw₀' =>
          injection he0' with hα hcur; injection hp' with _ hP
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα; subst_vars
          exact Write.derefShrBorrow rfl rfl rfl (ih hw₁ hw₀')
      | mutLoan _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | resLoan _ hp' _ _ => simp at hp'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldCons _ _ hp' _ _ => simp at hp'
  | mutLoan he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | base hp' _ => simp at hp'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | derefShrBorrow _ hp' _ _ => simp at hp'
      | mutLoan he0' hp' ho hw₀' =>
          injection he0' with hα ht; injection hp' with _ hP
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα; subst_vars
          exact Write.mutLoan rfl rfl rfl (ih hw₁ hw₀')
      | shrLoan he0' _ _ _ => simp at he0'
      | resLoan he0' _ _ _ => simp at he0'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldCons _ _ hp' _ _ => simp at hp'
  | shrLoan he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | base hp' _ => simp at hp'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | derefShrBorrow _ hp' _ _ => simp at hp'
      | mutLoan he0' _ _ _ => simp at he0'
      | shrLoan he0' hp' ho hw₀' =>
          injection he0' with hα ht; injection hp' with _ hP
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα; subst_vars
          exact Write.shrLoan rfl rfl rfl (ih hw₁ hw₀')
      | resLoan he0' _ _ _ => simp at he0'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldCons _ _ hp' _ _ => simp at hp'
  | fieldTuple he0 hlookup hp _ ih =>
      subst he0
      subst hp
      cases hw₀ with
      | base hp' _ => simp at hp'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | derefShrBorrow _ hp' _ _ => simp at hp'
      | mutLoan _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | resLoan _ hp' _ _ => simp at hp'
      | fieldTuple he0' hlookup' hp' ho hw₀' =>
          injection hp' with hhead hP
          injection hhead
          subst_vars
          injection he0' with hlist
          subst hlist
          rw [hlookup] at hlookup'
          injection hlookup'
          subst_vars
          exact Write.fieldTupleOld rfl hlookup rfl rfl (ih hw₁ hw₀')
      | fieldCons he0' _ _ _ _ => simp at he0'
  | fieldCons he0 hlookup hp _ ih =>
      subst he0
      subst hp
      cases hw₀ with
      | base hp' _ => simp at hp'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | derefShrBorrow _ hp' _ _ => simp at hp'
      | mutLoan _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | resLoan _ hp' _ _ => simp at hp'
      | fieldTuple he0' _ _ _ _ => simp at he0'
      | fieldCons he0' hlookup' hp' ho hw₀' =>
          injection hp' with hhead hP
          injection hhead
          subst_vars
          injection he0' with _ _ _ hlist
          subst hlist
          rw [hlookup] at hlookup'
          injection hlookup'
          subst_vars
          exact Write.fieldConsOld rfl hlookup rfl rfl (ih hw₁ hw₀')
  | resLoan he0 hp _ ih =>
      subst he0
      subst hp
      cases hw₀ with
      | base hp' _ => simp at hp'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | derefShrBorrow _ hp' _ _ => simp at hp'
      | mutLoan he0' _ _ _ => simp at he0'
      | shrLoan he0' _ _ _ => simp at he0'
      | resLoan he0' hp' ho hw₀' =>
          injection he0' with hα hτp hτc hβ hτf
          simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα hβ
          injection hp' with _ hP
          subst_vars
          exact Write.resLoan rfl rfl rfl (ih hw₁ hw₀')
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldCons _ _ hp' _ _ => simp at hp'

private theorem Write.split {v₀ nt out : Value} {π₀ π₁ : PathElems} (h : Write v₀ (π₀ ++ π₁) nt out) :
    ∃ v₁ v₁', Read v₀ π₀ v₁ ∧ Write v₁ π₁ nt v₁' ∧ Write v₀ π₀ v₁' out := by
  induction π₀ generalizing v₀ out with
  | nil => exact ⟨v₀, out, Read.baseOld rfl rfl, h, Write.baseOld rfl rfl⟩
  | cons e P ih =>
      cases h with
      | base hp _ => simp at hp
      | derefBox he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.derefBox he0 rfl hread, hw1, Write.derefBox he0 rfl ho hw0⟩
      | derefMutBorrow he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.derefMutBorrow he0 rfl hread, hw1, Write.derefMutBorrow he0 rfl ho hw0⟩
      | derefShrBorrow he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.derefShrBorrow he0 rfl hread, hw1, Write.derefShrBorrow he0 rfl ho hw0⟩
      | mutLoan he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.mutLoan he0 rfl hread, hw1, Write.mutLoan he0 rfl ho hw0⟩
      | shrLoan he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.shrLoan he0 rfl hread, hw1, Write.shrLoan he0 rfl ho hw0⟩
      | resLoan he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.resLoan he0 rfl hread, hw1, Write.resLoan he0 rfl ho hw0⟩
      | fieldTuple he0 hlookup hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁',
            Read.fieldTupleOld he0 hlookup rfl hread,
            hw1, Write.fieldTupleOld he0 hlookup rfl ho hw0⟩
      | fieldCons he0 hlookup hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁',
            Read.fieldConsOld he0 hlookup rfl hread,
            hw1, Write.fieldConsOld he0 hlookup rfl ho hw0⟩

private theorem EnvWrite.append {v₁ v₁' nt : Value} {π₀ π₁ : PathElems} {pos : Nat}
    {env env' : Env} (hr : EnvRead env ⟨pos, π₀⟩ v₁) (hw₁ : Write v₁ π₁ nt v₁')
    (hw₀ : EnvWrite env ⟨pos, π₀⟩ v₁' env') : EnvWrite env ⟨pos, π₀ ++ π₁⟩ nt env' := by
  cases hr with
  | base hl hread =>
      cases hw₀ with
      | base hl₀ hwrite he' =>
          rw [hl] at hl₀; injection hl₀ with ht; subst ht
          exact EnvWrite.baseOld hl (Write.append hread hw₁ hwrite) he'

private theorem EnvWrite.split {nt : Value} {π₀ π₁ : PathElems} {pos : Nat}
    {env env' : Env} (h : EnvWrite env ⟨pos, π₀ ++ π₁⟩ nt env') :
    ∃ v₁ v₁', EnvRead env ⟨pos, π₀⟩ v₁ ∧ Write v₁ π₁ nt v₁' ∧ EnvWrite env ⟨pos, π₀⟩ v₁' env' := by
  cases h with
  | base hl hwrite he' =>
      obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := Write.split hwrite
      exact ⟨v₁, v₁', EnvRead.baseOld hl hread, hw1, EnvWrite.baseOld hl hw0 he'⟩

/-! ### D. Injectivity (determinism) -/

private theorem Read.det {v r r' : Value} {π : PathElems} (h : Read v π r) (h' : Read v π r') : r = r' := by
  induction h generalizing r' with
  | base hp he =>
    subst he
    cases h' with
    | base _ he' => exact he'.symm
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | mutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ => rw [hp] at hp'; simp at hp'
  | derefBox he0 hp _ ih =>
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with ht; subst ht
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | derefMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefShrBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | mutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ => rw [hp] at hp'; simp at hp'
  | derefMutBorrow he0 hp _ ih =>
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ _ hcur; subst hcur
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | derefShrBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | mutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ => rw [hp] at hp'; simp at hp'
  | derefShrBorrow he0 hp _ ih =>
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefShrBorrow he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ hcur; subst hcur
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | mutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ => rw [hp] at hp'; simp at hp'
  | mutLoan he0 hp _ ih =>
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | mutLoan he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ ht; subst ht
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | shrLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | resLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ => rw [hp] at hp'; simp at hp'
  | shrLoan he0 hp _ ih =>
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | mutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ ht; subst ht
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | resLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ => rw [hp] at hp'; simp at hp'
  | fieldTuple he0 hlookup hp _ ih =>
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | mutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple he0' hlookup' hp' hread' =>
        rw [he0] at he0'
        injection he0' with hlist
        subst hlist
        rw [hp] at hp'
        injection hp' with hhead hP
        injection hhead
        subst_vars
        rw [hlookup] at hlookup'
        injection hlookup'
        subst_vars
        exact ih hread'
    | fieldCons he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | fieldCons he0 hlookup hp _ ih =>
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | mutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldCons he0' hlookup' hp' hread' =>
        rw [he0] at he0'
        injection he0' with _ _ _ hlist
        subst hlist
        rw [hp] at hp'
        injection hp' with hhead hP
        injection hhead
        subst_vars
        rw [hlookup] at hlookup'
        injection hlookup'
        subst_vars
        exact ih hread'
  | resLoan he0 hp _ ih =>
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | mutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | resLoan he0' hp' hread' =>
        rw [he0] at he0'
        injection he0' with hα hτp hτc hβ hτf
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα hβ
        rw [hp] at hp'
        injection hp' with _ hP
        subst_vars
        exact ih hread'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ => rw [hp] at hp'; simp at hp'

theorem Read.eq_of_nil {v r : Value} (h : Read v [] r) : r = v :=
  h.det (.baseOld rfl rfl)

theorem Read.tail_of_prefix {v c r : Value} {P Q : PathElems}
    (hp : Read v P c) (h : Read v (P ++ Q) r) : Read c Q r := by
  obtain ⟨c', hp', hq⟩ := h.split
  have he := hp'.det hp
  subst c'
  exact hq

private theorem Write.det {v nt o o' : Value} {π : PathElems} (h : Write v π nt o) (h' : Write v π nt o') : o = o' := by
  induction h generalizing o' with
  | base hp ho =>
    subst ho
    cases h' with
    | base _ ho' => exact ho'.symm
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | mutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
  | derefBox he0 hp ho _ ih =>
    subst ho
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox he0' hp' ho' hw' =>
        rw [he0] at he0'; injection he0' with ht; subst ht
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        subst ho'; rw [ih hw']
    | derefMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefShrBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | mutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
  | derefMutBorrow he0 hp ho _ ih =>
    subst ho
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hα hpr hcur; injection hp' with _ hP
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
        subst_vars; rw [ih hw']
    | derefShrBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | mutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
  | derefShrBorrow he0 hp ho _ ih =>
    subst ho
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefShrBorrow he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hα hcur; injection hp' with _ hP
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
        subst_vars; rw [ih hw']
    | mutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
  | mutLoan he0 hp ho _ ih =>
    subst ho
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | mutLoan he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hα ht; injection hp' with _ hP
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
        subst_vars; rw [ih hw']
    | shrLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | resLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
  | shrLoan he0 hp ho _ ih =>
    subst ho
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | mutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hα ht; injection hp' with _ hP
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
        subst_vars; rw [ih hw']
    | resLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
  | fieldTuple he0 hlookup hp ho _ ih =>
    subst ho
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | mutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple he0' hlookup' hp' ho' hw' =>
        rw [he0] at he0'
        injection he0' with hlist
        subst hlist
        rw [hp] at hp'
        injection hp' with hhead hP
        injection hhead
        subst_vars
        rw [hlookup] at hlookup'
        injection hlookup'
        subst_vars
        rw [ih hw']
    | fieldCons he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
  | fieldCons he0 hlookup hp ho _ ih =>
    subst ho
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | mutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldCons he0' hlookup' hp' ho' hw' =>
        rw [he0] at he0'
        injection he0' with _ _ _ hlist
        subst hlist
        rw [hp] at hp'
        injection hp' with hhead hP
        injection hhead
        subst_vars
        rw [hlookup] at hlookup'
        injection hlookup'
        subst_vars
        rw [ih hw']
  | resLoan he0 hp ho _ ih =>
    subst ho
    cases h' with
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | mutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | resLoan he0' hp' ho' hw' =>
        rw [he0] at he0'
        injection he0' with hα hτp hτc hβ hτf
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα hβ
        rw [hp] at hp'
        injection hp' with _ hP
        subst_vars
        rw [ih hw']
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldCons _ _ hp' _ _ => rw [hp] at hp'; simp at hp'

theorem EnvRead.det {r r' : Value} {π : PathElems} {pos : Nat} {env : Env}
    (h : EnvRead env ⟨pos, π⟩ r) (h' : EnvRead env ⟨pos, π⟩ r') : r = r' := by
  cases h with
  | base hl hr =>
    cases h' with
    | base hl' hr' =>
        rw [hl] at hl'; injection hl' with ht; subst ht
        exact Read.det hr hr'

theorem EnvWrite.det {nt : Value} {π : PathElems} {pos : Nat} {env env' env'' : Env}
    (h : EnvWrite env ⟨pos, π⟩ nt env') (h' : EnvWrite env ⟨pos, π⟩ nt env'') :
    env' = env'' := by
  cases h with
  | base hl hw he =>
    cases h' with
    | base hl' hw' he' =>
        rw [hl] at hl'; injection hl' with ht; subst ht
        have : _ = _ := Write.det hw hw'
        subst this; rw [he, he']

/-! ### E. Write then read -/

/-- Reading back the path that was just written returns the written value. -/
private theorem Write.readback {v nt out : Value} {π : PathElems} (h : Write v π nt out) : Read out π nt := by
  induction h with
  | base hp ho => subst ho; exact Read.baseOld hp rfl
  | derefBox _ hp ho _ ih => subst ho; exact Read.derefBox rfl hp ih
  | derefMutBorrow _ hp ho _ ih => subst ho; exact Read.derefMutBorrow rfl hp ih
  | derefShrBorrow _ hp ho _ ih => subst ho; exact Read.derefShrBorrow rfl hp ih
  | mutLoan _ hp ho _ ih => subst ho; exact Read.mutLoan rfl hp ih
  | shrLoan _ hp ho _ ih => subst ho; exact Read.shrLoan rfl hp ih
  | resLoan _ hp ho _ ih => subst ho; exact Read.resLoan rfl hp ih
  | fieldTuple _ hlookup hp ho _ ih =>
      subst ho
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact Read.fieldTupleOld rfl (by
        simp [hi]) hp ih
  | fieldCons _ hlookup hp ho _ ih =>
      subst ho
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact Read.fieldConsOld rfl (by
        simp [hi]) hp ih

/-- Looking up a position right after updating it returns the new value. -/
private theorem Env.lookup_update_self {env : Env} {pos : Nat} {told t' : Value}
    (h : env.lookup pos = some told) : (env.update pos t').lookup pos = some t' := by
  unfold Env.update Env.lookup at *
  cases hb : env.bindings[pos]? with
  | none => rw [hb] at h; simp at h
  | some bt =>
      obtain ⟨b, tv⟩ := bt
      have hlt : pos < env.bindings.length := (List.getElem?_eq_some_iff.mp hb).1
      simp [hlt]

/-- Updating one position does not change the lookup at a different position. -/
private theorem Env.lookup_update_ne {env : Env} {pos pos' : Nat} {t' : Value} (hne : pos ≠ pos') :
    (env.update pos t').lookup pos' = env.lookup pos' := by
  unfold Env.update Env.lookup
  cases hb : env.bindings[pos]? with
  | none => rfl
  | some bt => simp [hne]

/-- Reading through a just-written location returns (a subread of) the written value. -/
private theorem EnvWrite.read_append {nt r : Value} {π π' : PathElems} {pos : Nat}
    {env env' : Env} (hw : EnvWrite env ⟨pos, π⟩ nt env') :
    EnvRead env' ⟨pos, π ++ π'⟩ r ↔ Read nt π' r := by
  cases hw with
  | base hl hwrite henv =>
      subst henv
      constructor
      · intro hread
        cases hread with
        | base hl' hr =>
            have heq := (Env.lookup_update_self hl).symm.trans hl'
            injection heq with hteq; subst hteq
            obtain ⟨mid, hmidπ, hmidπ'⟩ := hr.split
            have hmid := Read.det hmidπ (Write.readback hwrite)
            subst hmid; exact hmidπ'
      · intro hr
        exact EnvRead.baseOld (Env.lookup_update_self hl) ((Write.readback hwrite).append hr)

/-- The lifetime is bound: the path rules, whose lifetime metavariables are
    optional free lifetimes, do not apply to it. -/
def LftVar.isBound : Option LftVar → Bool
  | some (.bound _) => true
  | _ => false

@[simp] theorem LftVar.isBound_ofOpt (a : Option Lifetime) :
    LftVar.isBound (LftVar.ofOpt a) = false := by
  cases a with
  | none => rfl
  | some α => rfl

@[simp] theorem LftVar.isBound_monadLift (a : Option Lifetime) :
    LftVar.isBound (a >>= fun α => pure (LftVar.free α)) = false := by
  cases a with
  | none => rfl
  | some α => rfl

theorem LftVar.eq_ofOpt_of_not_isBound {a : Option LftVar} (h : LftVar.isBound a = false) :
    ∃ a' : Option Lifetime, a = LftVar.ofOpt a' := by
  rcases a with _ | ⟨α⟩ | b
  · exact ⟨none, rfl⟩
  · exact ⟨some α, rfl⟩
  · simp [LftVar.isBound] at h

/-- The child of a value selected by a single path element (`none` if the element does not
apply to the value's shape). Used to characterise single-step reads. -/
def Value.childAt : Value → PathElem → Option Value
  | .box t, .deref => some t
  | .mutBorrow α _ c, .deref => if LftVar.isBound α then none else some c
  | .shrBorrow α c, .deref => if LftVar.isBound α then none else some c
  | .mutLoan α t, .loan => if LftVar.isBound α then none else some t
  | .shrLoan α t, .loan => if LftVar.isBound α then none else some t
  | .resLoan α _ τ_c β _, .loan =>
      if LftVar.isBound α || LftVar.isBound β then none else some τ_c
  | .tuple τs, .field i => τs[i]?
  | .cons _ _ _ υs, .field f => υs[f]?
  | _, _ => none

/-- Disjointness is preserved by dropping a shared head element. -/
private theorem PathElems.disjoint_cons {e : PathElem} {P P' : PathElems}
    (hd : PathElems.Disjoint (e :: P) (e :: P')) : PathElems.Disjoint P P' :=
  ⟨fun h => hd.1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩),
   fun h => hd.2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)⟩

/-- A single-step read peels one path element: it succeeds exactly when that element selects
a child, and then reads recursively into it. -/
private theorem Read.cons_iff {v r : Value} {e : PathElem} {P : PathElems} :
    Read v (e :: P) r ↔ ∃ c, v.childAt e = some c ∧ Read c P r := by
  constructor
  · intro h
    cases h with
    | base hp _ => simp at hp
    | derefBox he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | derefMutBorrow he0 hp hr =>
        subst he0; injection hp with he hQ; subst he; subst hQ
        exact ⟨_, by simp [Value.childAt], hr⟩
    | derefShrBorrow he0 hp hr =>
        subst he0; injection hp with he hQ; subst he; subst hQ
        exact ⟨_, by simp [Value.childAt], hr⟩
    | mutLoan he0 hp hr =>
        subst he0; injection hp with he hQ; subst he; subst hQ
        exact ⟨_, by simp [Value.childAt], hr⟩
    | shrLoan he0 hp hr =>
        subst he0; injection hp with he hQ; subst he; subst hQ
        exact ⟨_, by simp [Value.childAt], hr⟩
    | resLoan he0 hp hr =>
        subst he0; injection hp with he hQ; subst he; subst hQ
        exact ⟨_, by simp [Value.childAt], hr⟩
    | fieldTuple he0 hlookup hp hr =>
        subst he0
        injection hp with he hQ
        subst he
        subst hQ
        exact ⟨_, hlookup, hr⟩
    | fieldCons he0 hlookup hp hr =>
        subst he0
        injection hp with he hQ
        subst he
        subst hQ
        exact ⟨_, hlookup, hr⟩
  · rintro ⟨c, hc, hr⟩
    cases e with
    | deref =>
        cases v with
        | box _ => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact Read.derefBox rfl rfl hr
        | mutBorrow a _ _ =>
            cases hb : LftVar.isBound a with
            | true => simp [Value.childAt, hb] at hc
            | false =>
                simp only [Value.childAt, hb, Bool.false_eq_true, if_false,
                  Option.some.injEq] at hc
                subst hc
                obtain ⟨a', rfl⟩ := LftVar.eq_ofOpt_of_not_isBound hb
                rw [← LftVar.monadLift_eq_ofOpt a']
                exact Read.derefMutBorrow rfl rfl hr
        | shrBorrow a _ =>
            cases hb : LftVar.isBound a with
            | true => simp [Value.childAt, hb] at hc
            | false =>
                simp only [Value.childAt, hb, Bool.false_eq_true, if_false,
                  Option.some.injEq] at hc
                subst hc
                obtain ⟨a', rfl⟩ := LftVar.eq_ofOpt_of_not_isBound hb
                rw [← LftVar.monadLift_eq_ofOpt a']
                exact Read.derefShrBorrow rfl rfl hr
        | lit _ => simp [Value.childAt] at hc
        | var _ => simp [Value.childAt] at hc
        | tuple _ => simp [Value.childAt] at hc
        | mutLoan _ _ => simp [Value.childAt] at hc
        | shrLoan _ _ => simp [Value.childAt] at hc
        | resLoan _ _ _ _ _ => simp [Value.childAt] at hc
        | resBorrow _ _ _ _ => simp [Value.childAt] at hc
        | adt _ _ _ => simp [Value.childAt] at hc
        | cons _ _ _ _ => simp [Value.childAt] at hc
        | bot _ => simp [Value.childAt] at hc
        | symbolic _ _ => simp [Value.childAt] at hc
        | ifThenElse _ _ _ => simp [Value.childAt] at hc
        | fnPtr _ _ => simp [Value.childAt] at hc
    | loan =>
        cases v with
        | mutLoan a _ =>
            cases hb : LftVar.isBound a with
            | true => simp [Value.childAt, hb] at hc
            | false =>
                simp only [Value.childAt, hb, Bool.false_eq_true, if_false,
                  Option.some.injEq] at hc
                subst hc
                obtain ⟨a', rfl⟩ := LftVar.eq_ofOpt_of_not_isBound hb
                rw [← LftVar.monadLift_eq_ofOpt a']
                exact Read.mutLoan rfl rfl hr
        | shrLoan a _ =>
            cases hb : LftVar.isBound a with
            | true => simp [Value.childAt, hb] at hc
            | false =>
                simp only [Value.childAt, hb, Bool.false_eq_true, if_false,
                  Option.some.injEq] at hc
                subst hc
                obtain ⟨a', rfl⟩ := LftVar.eq_ofOpt_of_not_isBound hb
                rw [← LftVar.monadLift_eq_ofOpt a']
                exact Read.shrLoan rfl rfl hr
        | resLoan a _ _ b _ =>
            cases hb : (LftVar.isBound a || LftVar.isBound b) with
            | true => simp [Value.childAt, hb] at hc
            | false =>
                simp only [Value.childAt, hb, Bool.false_eq_true, if_false,
                  Option.some.injEq] at hc
                subst hc
                simp only [Bool.or_eq_false_iff] at hb
                obtain ⟨a', rfl⟩ := LftVar.eq_ofOpt_of_not_isBound hb.1
                obtain ⟨b', rfl⟩ := LftVar.eq_ofOpt_of_not_isBound hb.2
                rw [← LftVar.monadLift_eq_ofOpt a', ← LftVar.monadLift_eq_ofOpt b']
                exact Read.resLoan rfl rfl hr
        | resBorrow _ _ _ _ => simp [Value.childAt] at hc
        | lit _ => simp [Value.childAt] at hc
        | var _ => simp [Value.childAt] at hc
        | tuple _ => simp [Value.childAt] at hc
        | box _ => simp [Value.childAt] at hc
        | mutBorrow _ _ _ => simp [Value.childAt] at hc
        | shrBorrow _ _ => simp [Value.childAt] at hc
        | adt _ _ _ => simp [Value.childAt] at hc
        | cons _ _ _ _ => simp [Value.childAt] at hc
        | bot _ => simp [Value.childAt] at hc
        | symbolic _ _ => simp [Value.childAt] at hc
        | ifThenElse _ _ _ => simp [Value.childAt] at hc
        | fnPtr _ _ => simp [Value.childAt] at hc
    | field i =>
        cases v with
        | tuple τs => exact Read.fieldTupleOld rfl hc rfl hr
        | cons _ _ _ υs => exact Read.fieldConsOld rfl hc rfl hr
        | adt _ _ _ => simp [Value.childAt] at hc
        | lit _ => simp [Value.childAt] at hc
        | var _ => simp [Value.childAt] at hc
        | box _ => simp [Value.childAt] at hc
        | mutBorrow _ _ _ => simp [Value.childAt] at hc
        | shrBorrow _ _ => simp [Value.childAt] at hc
        | mutLoan _ _ => simp [Value.childAt] at hc
        | shrLoan _ _ => simp [Value.childAt] at hc
        | resLoan _ _ _ _ _ => simp [Value.childAt] at hc
        | resBorrow _ _ _ _ => simp [Value.childAt] at hc
        | bot _ => simp [Value.childAt] at hc
        | symbolic _ _ => simp [Value.childAt] at hc
        | ifThenElse _ _ _ => simp [Value.childAt] at hc
        | fnPtr _ _ => simp [Value.childAt] at hc

/-- Writing at a path does not affect a read at a disjoint path (value level). -/
private theorem Write.read_disjoint_value {v nt r out : Value} {π π' : PathElems}
    (hw : Write v π nt out) (hd : PathElems.Disjoint π π') :
    Read out π' r ↔ Read v π' r := by
  induction hw generalizing π' r with
  | base hp _ => subst hp; exact absurd List.nil_prefix hd.1
  | derefBox he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | deref =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']
              exact ih hd2
          | loan => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | derefMutBorrow he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | deref =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, LftVar.isBound_monadLift, Bool.false_eq_true, if_false,
                Option.some.injEq, exists_eq_left']
              exact ih hd2
          | loan => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | derefShrBorrow he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | deref =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, LftVar.isBound_monadLift, Bool.false_eq_true, if_false,
                Option.some.injEq, exists_eq_left']
              exact ih hd2
          | loan => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | mutLoan he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | loan =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, LftVar.isBound_monadLift, Bool.false_eq_true, if_false,
                Option.some.injEq, exists_eq_left']
              exact ih hd2
          | deref => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | shrLoan he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | loan =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, LftVar.isBound_monadLift, Bool.false_eq_true, if_false,
                Option.some.injEq, exists_eq_left']
              exact ih hd2
          | deref => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | fieldTuple he0 hlookup hp ho hw' ih =>
      rename_i written oldChild newChild items fieldIndex tail
      subst he0
      subst hp
      subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | deref => simp [Value.childAt]
          | loan => simp [Value.childAt]
          | field j =>
              by_cases hij : items = j
              · subst j
                have hd2 := PathElems.disjoint_cons hd
                obtain ⟨hi, hget⟩ :=
                  List.getElem?_eq_some_iff.mp hlookup
                simp only [Value.childAt]
                simp [hi, Option.some.injEq, exists_eq_left']
                rw [hget]
                exact ih hd2
              · simp [Value.childAt, hij]
  | fieldCons he0 hlookup hp ho hw' ih =>
      rename_i items fieldIndex _ tail
      subst he0
      subst hp
      subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | deref => simp [Value.childAt]
          | loan => simp [Value.childAt]
          | field j =>
              by_cases hij : fieldIndex = j
              · subst j
                have hd2 := PathElems.disjoint_cons hd
                obtain ⟨hi, hget⟩ :=
                  List.getElem?_eq_some_iff.mp hlookup
                simp only [Value.childAt]
                simp [hi, Option.some.injEq, exists_eq_left']
                rw [hget]
                exact ih hd2
              · simp [Value.childAt, hij]
  | resLoan he0 hp ho hw' ih =>
      subst he0
      subst hp
      subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | loan =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, LftVar.isBound_monadLift, Bool.or_false,
                Bool.false_eq_true, if_false, Option.some.injEq, exists_eq_left']
              exact ih hd2
          | deref => simp [Value.childAt]
          | field _ => simp [Value.childAt]

/-- Writing at `p` does not affect a read at a disjoint path `p'`. -/
private theorem EnvWrite.read_disjoint {nt r : Value} {env env' : Env} {p p' : Path} (hw : EnvWrite env p nt env')
    (hd : Path.Disjoint p p') : EnvRead env' p' r ↔ EnvRead env p' r := by
  obtain ⟨pos, π⟩ := p
  obtain ⟨pos', π'⟩ := p'
  cases hw with
  | base hl hwrite henv =>
      subst henv
      by_cases hpos : pos = pos'
      · subst hpos
        have hdπ : PathElems.Disjoint π π' :=
          ⟨fun h => hd.1 ⟨rfl, h⟩, fun h => hd.2 ⟨rfl, h⟩⟩
        constructor
        · intro hr
          cases hr with
          | base hl' hread =>
              have heq := (Env.lookup_update_self hl).symm.trans hl'
              injection heq with ht; subst ht
              exact EnvRead.baseOld hl ((Write.read_disjoint_value hwrite hdπ).mp hread)
        · intro hr
          cases hr with
          | base hl' hread =>
              have heq := hl.symm.trans hl'
              injection heq with ht; subst ht
              exact EnvRead.baseOld (Env.lookup_update_self hl)
                ((Write.read_disjoint_value hwrite hdπ).mpr hread)
      · constructor
        · intro hr
          cases hr with
          | base hl' hread =>
              rw [Env.lookup_update_ne hpos] at hl'
              exact EnvRead.baseOld hl' hread
        · intro hr
          cases hr with
          | base hl' hread =>
              exact EnvRead.baseOld (by rw [Env.lookup_update_ne hpos]; exact hl') hread

end BorrowCheck.BC

end
