module

public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

/-!
# Properties of LLBC^α path access

Path concatenation, injectivity (determinism) of reads and writes, and the interaction of
writes with reads at disjoint / prefixed paths, for the LLBC^α `Read`/`Write`/`EnvRead`/
`EnvWrite` judgements.

These mirror `BorrowCheck.BC.Proofs.Path`, but on LLBC^α *values*. LLBC^α has fewer path
rules than BC: there is no read/write *through* a shared borrow (that requires an environment
jump — handled by `PlaceEval`, not `Read`/`Write`), and no read/write *into* a mutable loan
(mutable loans carry only a type annotation, not a value). So the case analyses below omit
BC's `mutLoan` and `derefShrBorrow` cases.
-/

namespace BorrowCheck.LLBCA

@[simp] theorem Path.append_pos (π : Path) (pe : PathElems) :
    (π ++ pe).pos = π.pos := rfl

@[simp] theorem Path.append_projs (π : Path) (pe : PathElems) :
    (π ++ pe).projs = π.projs ++ pe := rfl

/-! ### The injection `ι` of BC paths into LLBC^α paths

`BC.PathElem.toLLBCA` is `ι` of the reference. Its image consists exactly of the four BC
productions, which is what makes `bot`, `var` and `cycle` impossible in a path produced by a
BC judgement — no induction on the derivation required. -/

@[simp] theorem _root_.BorrowCheck.BC.PathElem.toLLBCA_deref :
    BC.PathElem.deref.toLLBCA = PathElem.deref := rfl

@[simp] theorem _root_.BorrowCheck.BC.PathElem.toLLBCA_loan :
    BC.PathElem.loan.toLLBCA = PathElem.loan := rfl

@[simp] theorem _root_.BorrowCheck.BC.PathElem.toLLBCA_field (i : Nat) :
    (BC.PathElem.field i).toLLBCA = PathElem.field i := rfl

@[simp] theorem _root_.BorrowCheck.BC.PathElems.toLLBCA_nil :
    BC.PathElems.toLLBCA [] = [] := rfl

@[simp] theorem _root_.BorrowCheck.BC.PathElems.toLLBCA_cons
    (e : BC.PathElem) (Pi : BC.PathElems) :
    BC.PathElems.toLLBCA (e :: Pi) = e.toLLBCA :: BC.PathElems.toLLBCA Pi := rfl

@[simp] theorem _root_.BorrowCheck.BC.PathElems.toLLBCA_append
    (Pi Pi' : BC.PathElems) :
    BC.PathElems.toLLBCA (Pi ++ Pi')
      = BC.PathElems.toLLBCA Pi ++ BC.PathElems.toLLBCA Pi' := by
  simp [BC.PathElems.toLLBCA]

@[simp] theorem _root_.BorrowCheck.BC.PathElems.toLLBCA_eq_nil_iff
    {Pi : BC.PathElems} : BC.PathElems.toLLBCA Pi = [] ↔ Pi = [] := by
  cases Pi with
  | nil => simp
  | cons e Pi => simp

@[simp] theorem _root_.BorrowCheck.BC.Path.toLLBCA_pos (π : BC.Path) :
    π.toLLBCA.pos = π.pos := rfl

@[simp] theorem _root_.BorrowCheck.BC.Path.toLLBCA_projs (π : BC.Path) :
    π.toLLBCA.projs = BC.PathElems.toLLBCA π.projs := rfl

@[simp] theorem _root_.BorrowCheck.BC.Path.toLLBCA_mk (pos : Nat) (Pi : BC.PathElems) :
    (BC.Path.mk pos Pi).toLLBCA = ⟨pos, BC.PathElems.toLLBCA Pi⟩ := rfl

@[simp] theorem _root_.BorrowCheck.BC.Path.toLLBCA_append
    (π : BC.Path) (pe : BC.PathElems) :
    (π ++ pe).toLLBCA = π.toLLBCA ++ BC.PathElems.toLLBCA pe := by
  obtain ⟨pos, projs⟩ := π
  show (⟨pos, BC.PathElems.toLLBCA (projs ++ pe)⟩ : Path)
      = ⟨pos, BC.PathElems.toLLBCA projs ++ BC.PathElems.toLLBCA pe⟩
  rw [BC.PathElems.toLLBCA_append]

/-- `ι` is injective on single projections. -/
theorem _root_.BorrowCheck.BC.PathElem.toLLBCA_injective {e e' : BC.PathElem}
    (h : e.toLLBCA = e'.toLLBCA) : e = e' := by
  cases e with
  | deref =>
      cases e' with
      | deref => rfl
      | loan => simp [BC.PathElem.toLLBCA] at h
      | field i => simp [BC.PathElem.toLLBCA] at h
  | loan =>
      cases e' with
      | deref => simp [BC.PathElem.toLLBCA] at h
      | loan => rfl
      | field i => simp [BC.PathElem.toLLBCA] at h
  | field i =>
      cases e' with
      | deref => simp [BC.PathElem.toLLBCA] at h
      | loan => simp [BC.PathElem.toLLBCA] at h
      | field j => simpa [BC.PathElem.toLLBCA] using h

/-- `ι` is injective on projection sequences. -/
theorem _root_.BorrowCheck.BC.PathElems.toLLBCA_injective {Pi Pi' : BC.PathElems}
    (h : BC.PathElems.toLLBCA Pi = BC.PathElems.toLLBCA Pi') : Pi = Pi' := by
  induction Pi generalizing Pi' with
  | nil =>
      cases Pi' with
      | nil => rfl
      | cons e' Pi' => simp at h
  | cons e Pi ih =>
      cases Pi' with
      | nil => simp at h
      | cons e' Pi' =>
          obtain ⟨he, hPi⟩ := List.cons.inj h
          exact congrArg₂ _ (BC.PathElem.toLLBCA_injective he) (ih hPi)

/-- `ι` is injective on paths: `ι(·) : Π → Π^α` is a total injection, as the reference
    states. -/
theorem _root_.BorrowCheck.BC.Path.toLLBCA_injective {π π' : BC.Path}
    (h : π.toLLBCA = π'.toLLBCA) : π = π' := by
  obtain ⟨pos, projs⟩ := π
  obtain ⟨pos', projs'⟩ := π'
  obtain ⟨hpos, hprojs⟩ := Path.mk.injEq .. ▸ h
  exact congrArg₂ _ hpos (BC.PathElems.toLLBCA_injective hprojs)

/-- Membership transfers along `ι` in both directions. -/
@[simp] theorem _root_.BorrowCheck.BC.PathElems.mem_toLLBCA
    {e : BC.PathElem} {Pi : BC.PathElems} :
    e.toLLBCA ∈ BC.PathElems.toLLBCA Pi ↔ e ∈ Pi := by
  constructor
  · intro h
    obtain ⟨e', hmem, he⟩ := List.mem_map.mp h
    exact BC.PathElem.toLLBCA_injective he ▸ hmem
  · intro h
    exact List.mem_map.mpr ⟨e, h, rfl⟩

/-- No BC projection is mapped to `bot`. -/
theorem _root_.BorrowCheck.BC.PathElem.toLLBCA_ne_bot (e : BC.PathElem) :
    e.toLLBCA ≠ PathElem.bot := by
  cases e with
  | deref => simp [BC.PathElem.toLLBCA]
  | loan => simp [BC.PathElem.toLLBCA]
  | field i => simp [BC.PathElem.toLLBCA]

/-- No BC projection is mapped to `var`. -/
theorem _root_.BorrowCheck.BC.PathElem.toLLBCA_ne_var (e : BC.PathElem) :
    e.toLLBCA ≠ PathElem.var := by
  cases e with
  | deref => simp [BC.PathElem.toLLBCA]
  | loan => simp [BC.PathElem.toLLBCA]
  | field i => simp [BC.PathElem.toLLBCA]

/-- No BC projection is mapped to `cycle`. -/
theorem _root_.BorrowCheck.BC.PathElem.toLLBCA_ne_cycle (e : BC.PathElem) :
    e.toLLBCA ≠ PathElem.cycle := by
  cases e with
  | deref => simp [BC.PathElem.toLLBCA]
  | loan => simp [BC.PathElem.toLLBCA]
  | field i => simp [BC.PathElem.toLLBCA]

/-- A BC path never mentions `bot`: it is not in the image of `ι`. -/
@[simp] theorem _root_.BorrowCheck.BC.PathElems.bot_not_mem_toLLBCA
    (Pi : BC.PathElems) : PathElem.bot ∉ BC.PathElems.toLLBCA Pi := by
  intro h
  obtain ⟨e, -, he⟩ := List.mem_map.mp h
  exact BC.PathElem.toLLBCA_ne_bot e he

/-- A BC path never mentions `var`: it is not in the image of `ι`. -/
@[simp] theorem _root_.BorrowCheck.BC.PathElems.var_not_mem_toLLBCA
    (Pi : BC.PathElems) : PathElem.var ∉ BC.PathElems.toLLBCA Pi := by
  intro h
  obtain ⟨e, -, he⟩ := List.mem_map.mp h
  exact BC.PathElem.toLLBCA_ne_var e he

/-- A BC path never mentions `cycle`: it is not in the image of `ι`. -/
@[simp] theorem _root_.BorrowCheck.BC.PathElems.cycle_not_mem_toLLBCA
    (Pi : BC.PathElems) : PathElem.cycle ∉ BC.PathElems.toLLBCA Pi := by
  intro h
  obtain ⟨e, -, he⟩ := List.mem_map.mp h
  exact BC.PathElem.toLLBCA_ne_cycle e he

/-! ### A. Prefix characterization -/

/-- A list prefix `π <+: π'` exhibits the suffix: `π' = π ++ π''`. -/
theorem PathElems.isPrefix_exists_append {π π' : PathElems} (h : π <+: π') :
    ∃ π'', π' = π ++ π'' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht.symm⟩

/-! ### B. Read concatenation -/

theorem Read.append {v₀ v₁ v₂ : Value} {π₀ π₁ : PathElems} (h₀ : Read v₀ π₀ v₁) (h₁ : Read v₁ π₁ v₂) :
    Read v₀ (π₀ ++ π₁) v₂ := by
  induction h₀ with
  | ifThenElse he hp hr ih =>
      subst he; subst hp
      exact .ifThenElse rfl rfl (ih h₁)
  | base hp he => subst hp; subst he; exact h₁
  | var he0 hp _ ih =>
      subst he0; subst hp; exact Read.var rfl rfl (ih h₁)
  | derefBox he0 hp _ ih => subst he0; subst hp; exact Read.derefBox rfl rfl (ih h₁)
  | derefMutBorrow he0 hp _ ih => subst he0; subst hp; exact Read.derefMutBorrow rfl rfl (ih h₁)
  | pinnedMutBorrow he0 hp _ ih => subst he0; subst hp; exact Read.pinnedMutBorrow rfl rfl (ih h₁)
  | cyclicMutBorrow he0 hp _ ih => subst he0; subst hp; exact Read.cyclicMutBorrow rfl rfl (ih h₁)
  | virtualMutLoan he0 hp _ ih =>
      subst he0; subst hp; exact Read.virtualMutLoan rfl rfl (ih h₁)
  | fakeMutLoan he0 hp _ ih =>
      subst he0; subst hp; exact Read.fakeMutLoan rfl rfl (ih h₁)
  | resLoan he0 hp _ ih =>
      subst he0; subst hp; exact Read.resLoan rfl rfl (ih h₁)
  | activatedResLoan he0 hp _ ih =>
      subst he0; subst hp; exact Read.activatedResLoan rfl rfl (ih h₁)
  | activatedResBorrow he0 hp _ ih =>
      subst he0; subst hp; exact Read.activatedResBorrow rfl rfl (ih h₁)
  | cyclicResLoan he0 hp _ ih =>
      subst he0; subst hp; exact Read.cyclicResLoan rfl rfl (ih h₁)
  | bot he0 hp _ ih => subst he0; subst hp; exact Read.bot rfl rfl (ih h₁)
  | deadMutBorrow he0 hp _ ih => subst he0; subst hp; exact Read.deadMutBorrow rfl rfl (ih h₁)
  | deadShrBorrow he0 hp _ ih => subst he0; subst hp; exact Read.deadShrBorrow rfl rfl (ih h₁)
  | shrLoan he0 hp _ ih => subst he0; subst hp; exact Read.shrLoan rfl rfl (ih h₁)
  | fieldTuple he0 hlookup hp _ ih =>
      subst he0
      subst hp
      exact Read.fieldTuple rfl hlookup rfl (ih h₁)
  | fieldAdt he0 hlookup hp _ ih =>
      subst he0
      subst hp
      exact Read.fieldAdt rfl hlookup rfl (ih h₁)
  | fieldVariants he0 hlookup hp _ ih =>
      subst he0
      subst hp
      exact Read.fieldVariants rfl hlookup rfl (ih h₁)

theorem Read.split {v₀ v₂ : Value} {π₀ π₁ : PathElems} (h : Read v₀ (π₀ ++ π₁) v₂) :
    ∃ v₁, Read v₀ π₀ v₁ ∧ Read v₁ π₁ v₂ := by
  induction π₀ generalizing v₀ with
  | nil => exact ⟨v₀, Read.base rfl rfl, h⟩
  | cons e P ih =>
      cases h with
      | ifThenElse he hp hr =>
          injection hp with he' hQ
          subst he'; subst hQ
          obtain ⟨v₁, h₁, h₂⟩ := ih hr
          exact ⟨v₁, .ifThenElse he rfl h₁, h₂⟩
      | base hp _ => simp at hp
      | var he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.var he0 rfl h1, h2⟩
      | derefBox he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.derefBox he0 rfl h1, h2⟩
      | derefMutBorrow he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.derefMutBorrow he0 rfl h1, h2⟩
      | pinnedMutBorrow he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.pinnedMutBorrow he0 rfl h1, h2⟩
      | cyclicMutBorrow he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.cyclicMutBorrow he0 rfl h1, h2⟩
      | virtualMutLoan he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.virtualMutLoan he0 rfl h1, h2⟩
      | fakeMutLoan he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.fakeMutLoan he0 rfl h1, h2⟩
      | resLoan he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.resLoan he0 rfl h1, h2⟩
      | activatedResLoan he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.activatedResLoan he0 rfl h1, h2⟩
      | activatedResBorrow he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.activatedResBorrow he0 rfl h1, h2⟩
      | cyclicResLoan he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.cyclicResLoan he0 rfl h1, h2⟩
      | bot he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.bot he0 rfl h1, h2⟩
      | deadMutBorrow he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.deadMutBorrow he0 rfl h1, h2⟩
      | deadShrBorrow he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.deadShrBorrow he0 rfl h1, h2⟩
      | shrLoan he0 hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.shrLoan he0 rfl h1, h2⟩
      | fieldTuple he0 hlookup hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.fieldTuple he0 hlookup rfl h1, h2⟩
      | fieldAdt he0 hlookup hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.fieldAdt he0 hlookup rfl h1, h2⟩
      | fieldVariants he0 hlookup hp hr =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, h1, h2⟩ := ih hr
          exact ⟨v₁, Read.fieldVariants he0 hlookup rfl h1, h2⟩

theorem EnvRead.append {v₁ v₂ : Value} {π₀ π₁ : PathElems} {pos : Nat} {env : Env}
    (h₀ : EnvRead env ⟨pos, π₀⟩ v₁) (h₁ : Read v₁ π₁ v₂) :
    EnvRead env ⟨pos, π₀ ++ π₁⟩ v₂ := by
  cases h₀ with
  | base hl hr => exact EnvRead.base hl (hr.append h₁)

theorem EnvRead.split {v₂ : Value} {π₀ π₁ : PathElems} {pos : Nat} {env : Env} (h : EnvRead env ⟨pos, π₀ ++ π₁⟩ v₂) :
    ∃ v₁, EnvRead env ⟨pos, π₀⟩ v₁ ∧ Read v₁ π₁ v₂ := by
  cases h with
  | base hl hr =>
      obtain ⟨v₁, h1, h2⟩ := hr.split
      exact ⟨v₁, EnvRead.base hl h1, h2⟩

/-! ### C. Write concatenation -/

theorem Write.append {v₀ v₁ v₁' nt out : Value} {π₀ π₁ : PathElems} (hr : Read v₀ π₀ v₁) (hw₁ : Write v₁ π₁ nt v₁')
    (hw₀ : Write v₀ π₀ v₁' out) : Write v₀ (π₀ ++ π₁) nt out := by
  induction hr generalizing v₁' out with
  | ifThenElse he hp hr ih =>
      subst he; subst hp
      cases hw₀ with
      | ifThenElse he' hp' ho hw =>
          injection he'
          injection hp'
          subst_vars
          exact .ifThenElse rfl rfl rfl (ih hw₁ hw)
      | base hp _ => simp at hp
      | var he | derefBox he | derefMutBorrow he | pinnedMutBorrow he | cyclicMutBorrow he
      | virtualMutLoan he | fakeMutLoan he
      | resLoan he | activatedResLoan he | activatedResBorrow he | cyclicResLoan he
      | bot he | deadMutBorrow he | deadShrBorrow he | shrLoan he | fieldTuple he | fieldAdt he
          | fieldVariants he => cases he
  | base hp he =>
      subst hp; subst he
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base _ ho => subst ho; exact hw₁
      | var _ hp' _ _ => simp at hp'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | pinnedMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan _ hp' _ _ => simp at hp'
      | fakeMutLoan _ hp' _ _ => simp at hp'
      | bot _ hp' _ _ => simp at hp'
      | deadMutBorrow _ hp' _ _ => simp at hp'
      | deadShrBorrow _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan _ hp' _ _ | activatedResLoan _ hp' _ _
      | activatedResBorrow _ hp' _ _ | cyclicResLoan _ hp' _ _ => simp at hp'
  | var he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' hp' _ hw₀' =>
          injection he0' with hname hinner
          injection hp' with _ hP
          subst_vars
          exact Write.var rfl rfl rfl (ih hw₁ hw₀')
      | derefBox he0' _ _ _ => simp at he0'
      | derefMutBorrow he0' _ _ _ => simp at he0'
      | pinnedMutBorrow he0' _ _ _ => simp at he0'
      | cyclicMutBorrow he0' _ _ _ => simp at he0'
      | virtualMutLoan he0' _ _ _ => simp at he0'
      | fakeMutLoan he0' _ _ _ => simp at he0'
      | bot he0' _ _ _ => simp at he0'
      | deadMutBorrow he0' _ _ _ => simp at he0'
      | deadShrBorrow he0' _ _ _ => simp at he0'
      | shrLoan he0' _ _ _ => simp at he0'
      | fieldTuple he0' _ _ _ _ => simp at he0'
      | fieldAdt he0' _ _ _ _ => simp at he0'
      | fieldVariants he0' _ _ _ _ => simp at he0'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | derefBox he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox he0' hp' ho hw₀' =>
          injection he0' with ht; injection hp' with _ hP; subst_vars
          exact Write.derefBox rfl rfl rfl (ih hw₁ hw₀')
      | derefMutBorrow he0' _ _ _ => simp at he0'
      | pinnedMutBorrow he0' _ _ _ => simp at he0'
      | cyclicMutBorrow he0' _ _ _ => simp at he0'
      | virtualMutLoan he0' _ _ _ => simp at he0'
      | fakeMutLoan he0' _ _ _ => simp at he0'
      | bot _ hp' _ _ => simp at hp'
      | deadMutBorrow _ hp' _ _ => simp at hp'
      | deadShrBorrow _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | derefMutBorrow he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | deadMutBorrow he0' _ _ _ => simp at he0'
      | deadShrBorrow he0' _ _ _ => simp at he0'
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox he0' _ _ _ => simp at he0'
      | derefMutBorrow he0' hp' ho hw₀' =>
          injection he0' with hl hα hpr hcur; injection hp' with _ hP; subst_vars
          exact Write.derefMutBorrow rfl rfl rfl (ih hw₁ hw₀')
      | pinnedMutBorrow he0' _ _ _ => simp at he0'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan _ hp' _ _ => simp at hp'
      | fakeMutLoan _ hp' _ _ => simp at hp'
      | bot _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | pinnedMutBorrow he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox he0' _ _ _ => simp at he0'
      | derefMutBorrow he0' _ _ _ => simp at he0'
      | pinnedMutBorrow he0' hp' ho hw₀' =>
          injection he0' with hl hα hpr hcur; injection hp' with _ hP; subst_vars
          exact Write.pinnedMutBorrow rfl rfl rfl (ih hw₁ hw₀')
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan _ hp' _ _ => simp at hp'
      | fakeMutLoan _ hp' _ _ => simp at hp'
      | bot _ hp' _ _ => simp at hp'
      | deadMutBorrow _ hp' _ _ => simp at hp'
      | deadShrBorrow _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | cyclicMutBorrow he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox he0' _ _ _ => simp at he0'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | pinnedMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow he0' hp' ho hw₀' =>
          injection he0' with hl hpr hcur; injection hp' with _ hP; subst_vars
          exact Write.cyclicMutBorrow rfl rfl rfl (ih hw₁ hw₀')
      | virtualMutLoan _ hp' _ _ => simp at hp'
      | fakeMutLoan _ hp' _ _ => simp at hp'
      | bot _ hp' _ _ => simp at hp'
      | deadMutBorrow _ hp' _ _ => simp at hp'
      | deadShrBorrow _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | virtualMutLoan he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | pinnedMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan he0' hp' ho hw₀' =>
          injection he0' with hα hv hτ; injection hp' with _ hP; subst_vars
          exact Write.virtualMutLoan rfl rfl rfl (ih hw₁ hw₀')
      | fakeMutLoan he0' _ _ _ => simp at he0'
      | bot he0' _ _ _ => simp at he0'
      | deadMutBorrow he0' _ _ _ => simp at he0'
      | deadShrBorrow he0' _ _ _ => simp at he0'
      | shrLoan he0' _ _ _ => simp at he0'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | fakeMutLoan he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | pinnedMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan he0' _ _ _ => simp at he0'
      | fakeMutLoan he0' hp' ho hw₀' =>
          injection he0' with hα hv; injection hp' with _ hP; subst_vars
          exact Write.fakeMutLoan rfl rfl rfl (ih hw₁ hw₀')
      | bot he0' _ _ _ => simp at he0'
      | deadMutBorrow he0' _ _ _ => simp at he0'
      | deadShrBorrow he0' _ _ _ => simp at he0'
      | shrLoan he0' _ _ _ => simp at he0'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | bot he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | pinnedMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan he0' _ _ _ => simp at he0'
      | fakeMutLoan he0' _ _ _ => simp at he0'
      | bot he0' hp' ho hw₀' =>
          injection he0' with hv hτ; injection hv with hinner
          injection hp' with _ hP; subst_vars
          exact Write.bot rfl rfl rfl (ih hw₁ hw₀')
      | deadMutBorrow he0' hp' ho hw₀' => simp at he0'
      | deadShrBorrow he0' hp' ho hw₀' => simp at he0'
      | shrLoan he0' _ _ _ => simp at he0'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | deadMutBorrow he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | pinnedMutBorrow he0' _ _ _ => simp at he0'
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan he0' _ _ _ => simp at he0'
      | fakeMutLoan he0' _ _ _ => simp at he0'
      | bot he0' hp' ho hw₀' => simp at he0'
      | deadMutBorrow he0' hp' ho hw₀' =>
          injection he0' with _ _ _ _ _ hv; injection hv with hinner
          injection hp' with _ hP; subst_vars
          exact Write.deadMutBorrow rfl rfl rfl (ih hw₁ hw₀')
      | deadShrBorrow he0' hp' ho hw₀' => simp at he0'
      | shrLoan he0' _ _ _ => simp at he0'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | deadShrBorrow he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | pinnedMutBorrow he0' _ _ _ => simp at he0'
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan he0' _ _ _ => simp at he0'
      | fakeMutLoan he0' _ _ _ => simp at he0'
      | bot he0' hp' ho hw₀' => simp at he0'
      | deadMutBorrow he0' hp' ho hw₀' => simp at he0'
      | deadShrBorrow he0' hp' ho hw₀' =>
          injection he0' with _ _ _ hv; injection hv with hinner
          injection hp' with _ hP; subst_vars
          exact Write.deadShrBorrow rfl rfl rfl (ih hw₁ hw₀')
      | shrLoan he0' _ _ _ => simp at he0'
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | shrLoan he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | pinnedMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan he0' _ _ _ => simp at he0'
      | fakeMutLoan he0' _ _ _ => simp at he0'
      | bot he0' _ _ _ => simp at he0'
      | deadMutBorrow he0' _ _ _ => simp at he0'
      | deadShrBorrow he0' _ _ _ => simp at he0'
      | shrLoan he0' hp' ho hw₀' =>
          injection he0' with hl hα; injection hp' with _ hP; subst_vars
          exact Write.shrLoan rfl rfl rfl (ih hw₁ hw₀')
      | fieldTuple _ _ hp' _ _ => simp at hp'
      | fieldAdt _ _ hp' _ _ => simp at hp'
      | fieldVariants _ _ hp' _ _ => simp at hp'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | resLoan he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | resLoan he0' hp' ho hw₀' =>
          injection he0'
          injection hp'
          subst_vars
          exact Write.resLoan rfl rfl rfl (ih hw₁ hw₀')
      | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | pinnedMutBorrow hv _ _ _
      | cyclicMutBorrow hv _ _ _
      | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _
      | activatedResLoan hv _ _ _ | activatedResBorrow hv _ _ _ | cyclicResLoan hv _ _ _
      | bot hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _ | shrLoan hv _ _ _
      | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _ => simp at hv
  | activatedResLoan he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | activatedResLoan he0' hp' ho hw₀' =>
          injection he0'
          injection hp'
          subst_vars
          exact Write.activatedResLoan rfl rfl rfl (ih hw₁ hw₀')
      | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | pinnedMutBorrow hv _ _ _
      | cyclicMutBorrow hv _ _ _
      | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _
      | resLoan hv _ _ _ | activatedResBorrow hv _ _ _ | cyclicResLoan hv _ _ _
      | bot hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _ | shrLoan hv _ _ _
      | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _ => simp at hv
  | activatedResBorrow he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | activatedResBorrow he0' hp' ho hw₀' =>
          injection he0'
          injection hp'
          subst_vars
          exact Write.activatedResBorrow rfl rfl rfl (ih hw₁ hw₀')
      | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | pinnedMutBorrow hv _ _ _
      | cyclicMutBorrow hv _ _ _
      | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _
      | resLoan hv _ _ _ | activatedResLoan hv _ _ _ | cyclicResLoan hv _ _ _
      | bot hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _ | shrLoan hv _ _ _
      | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _ => simp at hv
  | cyclicResLoan he0 hp _ ih =>
      subst he0; subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | cyclicResLoan he0' hp' ho hw₀' =>
          injection he0'
          injection hp'
          subst_vars
          exact Write.cyclicResLoan rfl rfl rfl (ih hw₁ hw₀')
      | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | pinnedMutBorrow hv _ _ _
      | cyclicMutBorrow hv _ _ _
      | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _
      | resLoan hv _ _ _ | activatedResLoan hv _ _ _ | activatedResBorrow hv _ _ _
      | bot hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _ | shrLoan hv _ _ _
      | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _ => simp at hv
  | fieldTuple he0 hlookup hp _ ih =>
      subst he0
      subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | pinnedMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan _ hp' _ _ => simp at hp'
      | fakeMutLoan _ hp' _ _ => simp at hp'
      | bot _ hp' _ _ => simp at hp'
      | deadMutBorrow _ hp' _ _ => simp at hp'
      | deadShrBorrow _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | fieldTuple he0' hlookup' hp' ho hw₀' =>
          injection hp' with hhead hP
          injection hhead
          subst_vars
          injection he0' with hlist
          subst hlist
          rw [hlookup] at hlookup'
          injection hlookup'
          subst_vars
          exact Write.fieldTuple rfl hlookup rfl rfl (ih hw₁ hw₀')
      | fieldAdt he0' _ _ _ _ => simp at he0'
      | fieldVariants he0' _ _ _ _ => simp at he0'
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | fieldAdt he0 hlookup hp _ ih =>
      subst he0
      subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | pinnedMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan _ hp' _ _ => simp at hp'
      | fakeMutLoan _ hp' _ _ => simp at hp'
      | bot _ hp' _ _ => simp at hp'
      | deadMutBorrow _ hp' _ _ => simp at hp'
      | deadShrBorrow _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | fieldTuple he0' _ _ _ _ => simp at he0'
      | fieldVariants he0' _ _ _ _ => simp at he0'
      | fieldAdt he0' hlookup' hp' ho hw₀' =>
          injection hp' with hhead hP
          injection hhead
          subst_vars
          injection he0' with _ _ _ _ _ hlist
          subst hlist
          rw [hlookup] at hlookup'
          injection hlookup'
          subst_vars
          exact Write.fieldAdt rfl hlookup rfl rfl (ih hw₁ hw₀')
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'
  | fieldVariants he0 hlookup hp _ ih =>
      subst he0
      subst hp
      cases hw₀ with
      | ifThenElse _ hp' _ _ => simp at hp'
      | base hp' _ => simp at hp'
      | var he0' _ _ _ => simp at he0'
      | derefBox _ hp' _ _ => simp at hp'
      | derefMutBorrow _ hp' _ _ => simp at hp'
      | pinnedMutBorrow _ hp' _ _ => simp at hp'
      | cyclicMutBorrow _ hp' _ _ => simp at hp'
      | virtualMutLoan _ hp' _ _ => simp at hp'
      | fakeMutLoan _ hp' _ _ => simp at hp'
      | bot _ hp' _ _ => simp at hp'
      | deadMutBorrow _ hp' _ _ => simp at hp'
      | deadShrBorrow _ hp' _ _ => simp at hp'
      | shrLoan _ hp' _ _ => simp at hp'
      | fieldTuple he0' _ _ _ _ => simp at he0'
      | fieldAdt he0' _ _ _ _ => simp at he0'
      | fieldVariants he0' hlookup' hp' ho hw₀' =>
          injection hp' with hhead hP
          injection hhead
          subst_vars
          injection he0' with _ _ _ hlist _
          subst hlist
          rw [hlookup] at hlookup'
          injection hlookup'
          subst_vars
          exact Write.fieldVariants rfl hlookup rfl rfl (ih hw₁ hw₀')
      | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
      | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => simp at he0'

theorem Write.split {v₀ nt out : Value} {π₀ π₁ : PathElems} (h : Write v₀ (π₀ ++ π₁) nt out) :
    ∃ v₁ v₁', Read v₀ π₀ v₁ ∧ Write v₁ π₁ nt v₁' ∧ Write v₀ π₀ v₁' out := by
  induction π₀ generalizing v₀ out with
  | nil => exact ⟨v₀, out, Read.base rfl rfl, h, Write.base rfl rfl⟩
  | cons e P ih =>
      cases h with
      | ifThenElse he hp ho hw =>
          injection hp with he' hQ
          subst he'; subst hQ
          obtain ⟨v₁, v₁', hr, hw₁, hw₀⟩ := ih hw
          exact ⟨v₁, v₁', .ifThenElse he rfl hr, hw₁, .ifThenElse he rfl ho hw₀⟩
      | base hp _ => simp at hp
      | var he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.var he0 rfl hread, hw1,
            Write.var he0 rfl ho hw0⟩
      | derefBox he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.derefBox he0 rfl hread, hw1, Write.derefBox he0 rfl ho hw0⟩
      | derefMutBorrow he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.derefMutBorrow he0 rfl hread, hw1, Write.derefMutBorrow he0 rfl ho hw0⟩
      | pinnedMutBorrow he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.pinnedMutBorrow he0 rfl hread, hw1, Write.pinnedMutBorrow he0 rfl ho hw0⟩
      | cyclicMutBorrow he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.cyclicMutBorrow he0 rfl hread, hw1, Write.cyclicMutBorrow he0 rfl ho hw0⟩
      | virtualMutLoan he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.virtualMutLoan he0 rfl hread, hw1,
            Write.virtualMutLoan he0 rfl ho hw0⟩
      | fakeMutLoan he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.fakeMutLoan he0 rfl hread, hw1,
            Write.fakeMutLoan he0 rfl ho hw0⟩
      | resLoan he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.resLoan he0 rfl hread, hw1,
            Write.resLoan he0 rfl ho hw0⟩
      | activatedResLoan he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.activatedResLoan he0 rfl hread, hw1,
            Write.activatedResLoan he0 rfl ho hw0⟩
      | activatedResBorrow he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.activatedResBorrow he0 rfl hread, hw1,
            Write.activatedResBorrow he0 rfl ho hw0⟩
      | cyclicResLoan he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.cyclicResLoan he0 rfl hread, hw1,
            Write.cyclicResLoan he0 rfl ho hw0⟩
      | bot he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.bot he0 rfl hread, hw1, Write.bot he0 rfl ho hw0⟩
      | deadMutBorrow he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.deadMutBorrow he0 rfl hread, hw1, Write.deadMutBorrow he0 rfl ho hw0⟩
      | deadShrBorrow he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.deadShrBorrow he0 rfl hread, hw1, Write.deadShrBorrow he0 rfl ho hw0⟩
      | shrLoan he0 hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁', Read.shrLoan he0 rfl hread, hw1, Write.shrLoan he0 rfl ho hw0⟩
      | fieldTuple he0 hlookup hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁',
            Read.fieldTuple he0 hlookup rfl hread,
            hw1, Write.fieldTuple he0 hlookup rfl ho hw0⟩
      | fieldAdt he0 hlookup hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁',
            Read.fieldAdt he0 hlookup rfl hread,
            hw1, Write.fieldAdt he0 hlookup rfl ho hw0⟩
      | fieldVariants he0 hlookup hp ho hw =>
          injection hp with he hQ; subst he; subst hQ
          obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := ih hw
          exact ⟨v₁, v₁',
            Read.fieldVariants he0 hlookup rfl hread,
            hw1, Write.fieldVariants he0 hlookup rfl ho hw0⟩

theorem EnvWrite.append {v₁ v₁' nt : Value} {π₀ π₁ : PathElems} {pos : Nat} {env env' : Env}
    (hr : EnvRead env ⟨pos, π₀⟩ v₁) (hw₁ : Write v₁ π₁ nt v₁')
    (hw₀ : EnvWrite env ⟨pos, π₀⟩ v₁' env') : EnvWrite env ⟨pos, π₀ ++ π₁⟩ nt env' := by
  cases hr with
  | base hl hread =>
      cases hw₀ with
      | base hl₀ hwrite he' =>
          rw [hl] at hl₀; injection hl₀ with ht; subst ht
          exact EnvWrite.base hl (Write.append hread hw₁ hwrite) he'

theorem EnvWrite.split {nt : Value} {π₀ π₁ : PathElems} {pos : Nat} {env env' : Env}
    (h : EnvWrite env ⟨pos, π₀ ++ π₁⟩ nt env') :
    ∃ v₁ v₁', EnvRead env ⟨pos, π₀⟩ v₁ ∧ Write v₁ π₁ nt v₁' ∧ EnvWrite env ⟨pos, π₀⟩ v₁' env' := by
  cases h with
  | base hl hwrite he' =>
      obtain ⟨v₁, v₁', hread, hw1, hw0⟩ := Write.split hwrite
      exact ⟨v₁, v₁', EnvRead.base hl hread, hw1, EnvWrite.base hl hw0 he'⟩

/-! ### D. Injectivity (determinism) -/

theorem Read.det {v r r' : Value} {π : PathElems} (h : Read v π r) (h' : Read v π r') : r = r' := by
  induction h generalizing r' with
  | ifThenElse he hp hr ih =>
      subst he; subst hp
      cases h' with
      | ifThenElse he' hp' hr' =>
          injection he'
          injection hp'
          subst_vars
          exact ih hr'
      | base hp _ => simp at hp
      | var he | derefBox he | derefMutBorrow he | pinnedMutBorrow he | cyclicMutBorrow he
      | virtualMutLoan he | fakeMutLoan he
      | resLoan he | activatedResLoan he | activatedResBorrow he | cyclicResLoan he
      | bot he | deadMutBorrow he | deadShrBorrow he | shrLoan he | fieldTuple he | fieldAdt he
          | fieldVariants he => cases he
  | base hp he =>
    subst he
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base _ he' => exact he'.symm
    | var _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ | activatedResLoan _ hp' _
    | activatedResBorrow _ hp' _ | cyclicResLoan _ hp' _ => rw [hp] at hp'; simp at hp'
  | var he0 hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' hp' hread' =>
        rw [hp] at hp'
        injection hp' with _ hP
        rw [he0] at he0'
        injection he0' with hname hinner
        subst_vars
        exact ih hread'
    | derefBox he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | pinnedMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | cyclicMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | virtualMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldAdt he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldVariants he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | derefBox he0 hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with ht; subst ht
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | derefMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | pinnedMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | cyclicMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | virtualMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | bot _ hp' _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | derefMutBorrow he0 hp _ ih =>
    cases h' with
    | deadMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ _ _ _ _ hcur; subst hcur
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | pinnedMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | cyclicMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | virtualMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | pinnedMutBorrow he0 hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | pinnedMutBorrow he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ _ _ _ _ _ hcur; subst hcur
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | cyclicMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | virtualMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | cyclicMutBorrow he0 hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | pinnedMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | cyclicMutBorrow he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ _ _ _ _ _ _ hcur; subst hcur
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | virtualMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | virtualMutLoan he0 hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ _ ht _ _; subst ht
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | fakeMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | fakeMutLoan he0 hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ ht; subst ht
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | bot he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | bot he0 hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with ht _; injection ht with ht'; subst ht'
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | deadMutBorrow he0' hp' hread' => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' hp' hread' => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | deadMutBorrow he0 hp _ ih =>
    cases h' with
    | pinnedMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' hp' hread' => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ _ _ _ _ ht; injection ht with ht'; subst ht'
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | deadShrBorrow he0' hp' hread' => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | deadShrBorrow he0 hp _ ih =>
    cases h' with
    | pinnedMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' hp' hread' => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' hp' hread' => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ _ _ ht; injection ht with ht'; subst ht'
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | shrLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | shrLoan he0 hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' hp' hread' =>
        rw [he0] at he0'; injection he0' with _ _ _ ht; subst ht
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        exact ih hread'
    | fieldTuple _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | resLoan he0 hp _ ih =>
    subst he0; subst hp
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => simp at hp'
    | resLoan he0' hp' hr =>
        injection he0'
        injection hp'
        subst_vars
        exact ih hr
    | var hv _ _ | derefBox hv _ _ | derefMutBorrow hv _ _ | pinnedMutBorrow hv _ _
    | cyclicMutBorrow hv _ _
    | virtualMutLoan hv _ _ | fakeMutLoan hv _ _
    | activatedResLoan hv _ _ | activatedResBorrow hv _ _ | cyclicResLoan hv _ _
    | bot hv _ _ | deadMutBorrow hv _ _ | deadShrBorrow hv _ _ | shrLoan hv _ _
    | fieldTuple hv _ _ _ | fieldAdt hv _ _ _ | fieldVariants hv _ _ _ => simp at hv
  | activatedResLoan he0 hp _ ih =>
    subst he0; subst hp
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => simp at hp'
    | activatedResLoan he0' hp' hr =>
        injection he0'
        injection hp'
        subst_vars
        exact ih hr
    | var hv _ _ | derefBox hv _ _ | derefMutBorrow hv _ _ | pinnedMutBorrow hv _ _
    | cyclicMutBorrow hv _ _
    | virtualMutLoan hv _ _ | fakeMutLoan hv _ _
    | resLoan hv _ _ | activatedResBorrow hv _ _ | cyclicResLoan hv _ _
    | bot hv _ _ | deadMutBorrow hv _ _ | deadShrBorrow hv _ _ | shrLoan hv _ _
    | fieldTuple hv _ _ _ | fieldAdt hv _ _ _ | fieldVariants hv _ _ _ => simp at hv
  | activatedResBorrow he0 hp _ ih =>
    subst he0; subst hp
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => simp at hp'
    | activatedResBorrow he0' hp' hr =>
        injection he0'
        injection hp'
        subst_vars
        exact ih hr
    | var hv _ _ | derefBox hv _ _ | derefMutBorrow hv _ _ | pinnedMutBorrow hv _ _
    | cyclicMutBorrow hv _ _
    | virtualMutLoan hv _ _ | fakeMutLoan hv _ _
    | resLoan hv _ _ | activatedResLoan hv _ _ | cyclicResLoan hv _ _
    | bot hv _ _ | deadMutBorrow hv _ _ | deadShrBorrow hv _ _ | shrLoan hv _ _
    | fieldTuple hv _ _ _ | fieldAdt hv _ _ _ | fieldVariants hv _ _ _ => simp at hv
  | cyclicResLoan he0 hp _ ih =>
    subst he0; subst hp
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => simp at hp'
    | cyclicResLoan he0' hp' hr =>
        injection he0'
        injection hp'
        subst_vars
        exact ih hr
    | var hv _ _ | derefBox hv _ _ | derefMutBorrow hv _ _ | pinnedMutBorrow hv _ _
    | cyclicMutBorrow hv _ _
    | virtualMutLoan hv _ _ | fakeMutLoan hv _ _
    | resLoan hv _ _ | activatedResLoan hv _ _ | activatedResBorrow hv _ _
    | bot hv _ _ | deadMutBorrow hv _ _ | deadShrBorrow hv _ _ | shrLoan hv _ _
    | fieldTuple hv _ _ _ | fieldAdt hv _ _ _ | fieldVariants hv _ _ _ => simp at hv
  | fieldTuple he0 hlookup hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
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
    | fieldAdt he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldVariants he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | fieldAdt he0 hlookup hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldVariants he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldAdt he0' hlookup' hp' hread' =>
        rw [he0] at he0'
        injection he0' with _ _ _ _ _ hlist
        subst hlist
        rw [hp] at hp'
        injection hp' with hhead hP
        injection hhead
        subst_vars
        rw [hlookup] at hlookup'
        injection hlookup'
        subst_vars
        exact ih hread'

    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'
  | fieldVariants he0 hlookup hp _ ih =>
    cases h' with
    | ifThenElse _ hp' _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ => rw [hp] at hp'; simp at hp'
    | fieldTuple he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldAdt he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldVariants he0' hlookup' hp' hread' =>
        rw [he0] at he0'
        injection he0' with _ _ _ hlist _
        subst hlist
        rw [hp] at hp'
        injection hp' with hhead hP
        injection hhead
        subst_vars
        rw [hlookup] at hlookup'
        injection hlookup'
        subst_vars
        exact ih hread'

    | resLoan he0' _ _ | activatedResLoan he0' _ _
    | activatedResBorrow he0' _ _ | cyclicResLoan he0' _ _ => rw [he0] at he0'; simp at he0'

theorem Write.det {v nt o o' : Value} {π : PathElems} (h : Write v π nt o) (h' : Write v π nt o') : o = o' := by
  induction h generalizing o' with
  | ifThenElse he hp ho hw ih =>
      subst he; subst hp; subst ho
      cases h' with
      | ifThenElse he' hp' ho' hw' =>
          injection he'
          injection hp'
          subst_vars
          rw [ih hw']
      | base hp _ => simp at hp
      | var he | derefBox he | derefMutBorrow he | pinnedMutBorrow he | cyclicMutBorrow he
      | virtualMutLoan he | fakeMutLoan he
      | resLoan he | activatedResLoan he | activatedResBorrow he | cyclicResLoan he
      | bot he | deadMutBorrow he | deadShrBorrow he | shrLoan he | fieldTuple he | fieldAdt he
          | fieldVariants he => cases he
  | base hp ho =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base _ ho' => exact ho'.symm
    | var _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan _ hp' _ _ | activatedResLoan _ hp' _ _
    | activatedResBorrow _ hp' _ _ | cyclicResLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
  | var he0 hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' hp' ho' hw' =>
        rw [he0] at he0'
        rw [hp] at hp'
        injection he0' with hname hinner
        injection hp' with _ hP
        subst_vars
        rw [ih hw']
    | derefBox he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | pinnedMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | cyclicMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | virtualMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldAdt he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldVariants he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | derefBox he0 hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox he0' hp' ho' hw' =>
        rw [he0] at he0'; injection he0' with ht; subst ht
        rw [hp] at hp'; injection hp' with _ hP; subst hP
        subst ho'; rw [ih hw']
    | derefMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | pinnedMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | cyclicMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | virtualMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | derefMutBorrow he0 hp ho _ ih =>
    subst ho
    cases h' with
    | deadMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hl hα hpr hcur; injection hp' with _ hP
        subst_vars; rw [ih hw']
    | pinnedMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | cyclicMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | virtualMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | pinnedMutBorrow he0 hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | pinnedMutBorrow he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hl hα hpr hcur; injection hp' with _ hP
        subst_vars; rw [ih hw']
    | cyclicMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | virtualMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | cyclicMutBorrow he0 hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | pinnedMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | cyclicMutBorrow he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hl hpr hcur; injection hp' with _ hP
        subst_vars; rw [ih hw']
    | virtualMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | virtualMutLoan he0 hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hα hv hτ; injection hp' with _ hP
        subst_vars; rw [ih hw']
    | fakeMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | fakeMutLoan he0 hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hα hv; injection hp' with _ hP
        subst_vars; rw [ih hw']
    | bot he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | bot he0 hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hv hτ; injection hv with hinner
        injection hp' with _ hP
        subst_vars; rw [ih hw']
    | deadMutBorrow he0' hp' ho' hw' => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' hp' ho' hw' => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | deadMutBorrow he0 hp ho _ ih =>
    subst ho
    cases h' with
    | pinnedMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' hp' ho' hw' => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with _ _ _ _ _ hv; injection hv with hinner
        injection hp' with _ hP
        subst_vars; rw [ih hw']
    | deadShrBorrow he0' hp' ho' hw' => rw [he0] at he0'; simp at he0'
    | shrLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | deadShrBorrow he0 hp ho _ ih =>
    subst ho
    cases h' with
    | pinnedMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' hp' ho' hw' => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' hp' ho' hw' => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with _ _ _ hv; injection hv with hinner
        injection hp' with _ hP
        subst_vars; rw [ih hw']
    | shrLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | shrLoan he0 hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | fakeMutLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | bot he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | deadMutBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | deadShrBorrow he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | shrLoan he0' hp' ho' hw' =>
        rw [he0] at he0'; rw [hp] at hp'
        injection he0' with hl hα; injection hp' with _ hP
        subst_vars; rw [ih hw']
    | fieldTuple _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldAdt _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldVariants _ _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | resLoan he0 hp ho _ ih =>
    subst he0; subst hp; subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => simp at hp'
    | resLoan he0' hp' ho' hw' =>
        injection he0'
        injection hp'
        subst_vars
        rw [ih hw']
    | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | pinnedMutBorrow hv _ _ _
    | cyclicMutBorrow hv _ _ _
    | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _
    | activatedResLoan hv _ _ _ | activatedResBorrow hv _ _ _ | cyclicResLoan hv _ _ _
    | bot hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _ | shrLoan hv _ _ _
    | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _ => simp at hv
  | activatedResLoan he0 hp ho _ ih =>
    subst he0; subst hp; subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => simp at hp'
    | activatedResLoan he0' hp' ho' hw' =>
        injection he0'
        injection hp'
        subst_vars
        rw [ih hw']
    | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | pinnedMutBorrow hv _ _ _
    | cyclicMutBorrow hv _ _ _
    | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _
    | resLoan hv _ _ _ | activatedResBorrow hv _ _ _ | cyclicResLoan hv _ _ _
    | bot hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _ | shrLoan hv _ _ _
    | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _ => simp at hv
  | activatedResBorrow he0 hp ho _ ih =>
    subst he0; subst hp; subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => simp at hp'
    | activatedResBorrow he0' hp' ho' hw' =>
        injection he0'
        injection hp'
        subst_vars
        rw [ih hw']
    | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | pinnedMutBorrow hv _ _ _
    | cyclicMutBorrow hv _ _ _
    | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _
    | resLoan hv _ _ _ | activatedResLoan hv _ _ _ | cyclicResLoan hv _ _ _
    | bot hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _ | shrLoan hv _ _ _
    | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _ => simp at hv
  | cyclicResLoan he0 hp ho _ ih =>
    subst he0; subst hp; subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => simp at hp'
    | cyclicResLoan he0' hp' ho' hw' =>
        injection he0'
        injection hp'
        subst_vars
        rw [ih hw']
    | var hv _ _ _ | derefBox hv _ _ _ | derefMutBorrow hv _ _ _ | pinnedMutBorrow hv _ _ _
    | cyclicMutBorrow hv _ _ _
    | virtualMutLoan hv _ _ _ | fakeMutLoan hv _ _ _
    | resLoan hv _ _ _ | activatedResLoan hv _ _ _ | activatedResBorrow hv _ _ _
    | bot hv _ _ _ | deadMutBorrow hv _ _ _ | deadShrBorrow hv _ _ _ | shrLoan hv _ _ _
    | fieldTuple hv _ _ _ _ | fieldAdt hv _ _ _ _ | fieldVariants hv _ _ _ _ => simp at hv
  | fieldTuple he0 hlookup hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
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
    | fieldAdt he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldVariants he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | fieldAdt he0 hlookup hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldVariants he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldAdt he0' hlookup' hp' ho' hw' =>
        rw [he0] at he0'
        injection he0' with _ _ _ _ _ hlist
        subst hlist
        rw [hp] at hp'
        injection hp' with hhead hP
        injection hhead
        subst_vars
        rw [hlookup] at hlookup'
        injection hlookup'
        subst_vars
        rw [ih hw']

    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'
  | fieldVariants he0 hlookup hp ho _ ih =>
    subst ho
    cases h' with
    | ifThenElse _ hp' _ _ => simp_all
    | base hp' _ => rw [hp] at hp'; simp at hp'
    | var he0' _ _ _ => rw [he0] at he0'; simp at he0'
    | derefBox _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | derefMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | pinnedMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | cyclicMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | virtualMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fakeMutLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | bot _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadMutBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | deadShrBorrow _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | shrLoan _ hp' _ _ => rw [hp] at hp'; simp at hp'
    | fieldTuple he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldAdt he0' _ _ _ _ => rw [he0] at he0'; simp at he0'
    | fieldVariants he0' hlookup' hp' ho' hw' =>
        rw [he0] at he0'
        injection he0' with _ _ _ hlist _
        subst hlist
        rw [hp] at hp'
        injection hp' with hhead hP
        injection hhead
        subst_vars
        rw [hlookup] at hlookup'
        injection hlookup'
        subst_vars
        rw [ih hw']

    | resLoan he0' _ _ _ | activatedResLoan he0' _ _ _
    | activatedResBorrow he0' _ _ _ | cyclicResLoan he0' _ _ _ => rw [he0] at he0'; simp at he0'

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
theorem Write.readback {v nt out : Value} {π : PathElems} (h : Write v π nt out) : Read out π nt := by
  induction h with
  | ifThenElse he hp ho hw ih => exact .ifThenElse ho hp ih
  | base hp ho => subst ho; exact Read.base hp rfl
  | var _ hp ho _ ih => subst ho; exact Read.var rfl hp ih
  | derefBox _ hp ho _ ih => subst ho; exact Read.derefBox rfl hp ih
  | derefMutBorrow _ hp ho _ ih => subst ho; exact Read.derefMutBorrow rfl hp ih
  | pinnedMutBorrow _ hp ho _ ih => subst ho; exact Read.pinnedMutBorrow rfl hp ih
  | cyclicMutBorrow _ hp ho _ ih => subst ho; exact Read.cyclicMutBorrow rfl hp ih
  | virtualMutLoan _ hp ho _ ih => subst ho; exact Read.virtualMutLoan rfl hp ih
  | fakeMutLoan _ hp ho _ ih => subst ho; exact Read.fakeMutLoan rfl hp ih
  | resLoan _ hp ho _ ih => subst ho; exact Read.resLoan rfl hp ih
  | activatedResLoan _ hp ho _ ih => subst ho; exact Read.activatedResLoan rfl hp ih
  | activatedResBorrow _ hp ho _ ih => subst ho; exact Read.activatedResBorrow rfl hp ih
  | cyclicResLoan _ hp ho _ ih => subst ho; exact Read.cyclicResLoan rfl hp ih
  | bot _ hp ho _ ih => subst ho; exact Read.bot rfl hp ih
  | deadMutBorrow _ hp ho _ ih => subst ho; exact Read.deadMutBorrow rfl hp ih
  | deadShrBorrow _ hp ho _ ih => subst ho; exact Read.deadShrBorrow rfl hp ih
  | shrLoan _ hp ho _ ih => subst ho; exact Read.shrLoan rfl hp ih
  | fieldAdt _ hlookup hp ho _ ih =>
      subst ho
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact Read.fieldAdt rfl (by simp [hi]) hp ih
  | fieldVariants _ hlookup hp ho _ ih =>
      subst ho
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact Read.fieldVariants rfl (by simp [hi]) hp ih
  | fieldTuple _ hlookup hp ho _ ih =>
      subst ho
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact Read.fieldTuple rfl (by simp [hi]) hp ih

/-- Looking up a position right after updating it returns the new value. -/
theorem Env.lookup_update_self {env : Env} {pos : Nat} {told t' : Value}
    (h : env.lookup pos = some told) : (env.update pos t').lookup pos = some t' := by
  unfold Env.lookup at *
  cases hb : env.bindings[pos]? with
  | none => rw [hb] at h; simp at h
  | some bt =>
      obtain ⟨b, tv⟩ := bt
      have hlt : pos < env.bindings.length := (List.getElem?_eq_some_iff.mp hb).1
      rw [Env.bindings_update _ _ _ hb]
      simp [hlt]

/-- Updating the same position twice keeps only the second value.

    Unconditional: `Env.updateElems` leaves an out-of-range position alone, so no
    lookup hypothesis is needed. -/
theorem Env.update_override {Ω : Env} {i : Nat} {a b : Value} :
    (Ω.update i a).update i b = Ω.update i b := by
  simp only [Env.update, Env.updateElems_override]

/-- Updating one position does not change the lookup at a different position. -/
theorem Env.lookup_update_ne {env : Env} {pos pos' : Nat} {t' : Value} (hne : pos ≠ pos') :
    (env.update pos t').lookup pos' = env.lookup pos' := by
  unfold Env.lookup
  cases hb : env.bindings[pos]? with
  | none => rw [Env.bindings_update_of_none _ _ _ hb]
  | some bt =>
      obtain ⟨b, tv⟩ := bt
      rw [Env.bindings_update _ _ _ hb]
      simp [hne]

/-- Reading through a just-written location returns (a subread of) the written value. -/
theorem EnvWrite.read_append {nt r : Value} {π π' : PathElems} {pos : Nat} {env env' : Env}
    (hw : EnvWrite env ⟨pos, π⟩ nt env') :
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
        exact EnvRead.base (Env.lookup_update_self hl) ((Write.readback hwrite).append hr)

/-- The child of a value selected by a single path element (`none` if the element does not
apply to the value's shape). Used to characterise single-step reads. Note there is no child
for a mutable loan (it carries only a type) or a shared borrow (dereferencing it needs an
environment jump). -/
def Value.childAt : Value → PathElem → Option Value
  | .var _ v, .var => some v
  | .box t, .deref => some t
  | .mutBorrow _ _ _ _ _ c, .deref => some c
  | .pinnedMutBorrow _ _ _ _ _ _ c, .deref => some c
  | .cyclicMutBorrow _ _ _ _ _ _ _ c, .cycle => some c
  | .virtualMutLoan _ _ v _ _, .loan => some v
  | .fakeMutLoan _ v, .loan => some v
  | .resLoan _ _ _ _ _ v _ _ _ _ _, .loan => some v
  | .activatedResLoan _ _ _ _ _ v, .loan => some v
  | .activatedResBorrow _ _ _ _ v, .loan => some v
  | .cyclicResLoan _ _ _ _ _ _ _ v, .loan => some v
  | .bot (some v) _, .bot => some v
  | .deadMutBorrow _ _ _ _ _ (some v), .bot => some v
  | .deadShrBorrow _ _ _ (some v), .bot => some v
  | .shrLoan _ _ _ t, .loan => some t
  | .tuple vs, .field i => vs[i]?
  | .adt _ _ _ _ _ υs _ _ _, .field f => υs[f]?
  | .variants _ _ _ υs _, .field f => υs[f]?
  | .ifThenElse _ _ v _ _, .ifThenElse => some v
  | _, _ => none

/-- A child is smaller than its parent. -/
theorem Value.sizeOf_childAt {v c : Value} {e : PathElem} (h : v.childAt e = some c) :
    sizeOf c < sizeOf v := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | var x u =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.var.sizeOf_spec]
          omega
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | box u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.box.sizeOf_spec]
          omega
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | mutBorrow ℓ α₀ α τ_0 τ u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.mutBorrow.sizeOf_spec]
          omega
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c u =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.cyclicMutBorrow.sizeOf_spec]
          omega
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h
  | pinnedMutBorrow ℓ α₀ β_c τ_0 τ τ_c u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.pinnedMutBorrow.sizeOf_spec]
          omega
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | virtualMutLoan α₀ α u τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.virtualMutLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | fakeMutLoan α u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.fakeMutLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | shrLoan vis ℓ α u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.shrLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | resLoan res ℓ α₀ α p u vis β₀ β f ts =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.resLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | activatedResLoan α p c₀ β f u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.activatedResLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | activatedResBorrow α p β f u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.activatedResBorrow.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | cyclicResLoan vis ℓ Α_c β₀ β f ts u =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.cyclicResLoan.sizeOf_spec]
          omega
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | ifThenElse σ b u τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst h
          simp only [Value.ifThenElse.sizeOf_spec]
          omega
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
      cases e with
      | bot =>
          cases o with
          | none => simp [Value.childAt] at h
          | some u =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
              omega
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | deadShrBorrow α τ₀ τ o =>
      cases e with
      | bot =>
          cases o with
          | none => simp [Value.childAt] at h
          | some u =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
              omega
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | bot o τ =>
      cases e with
      | bot =>
          cases o with
          | none => simp [Value.childAt] at h
          | some u =>
              simp only [Value.childAt, Option.some.injEq] at h
              subst h
              simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
              omega
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | tuple vs | adt _ _ _ _ _ vs | variants _ _ _ vs _ =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          have hm := List.sizeOf_lt_of_mem (List.mem_of_getElem? h)
          simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec, Value.variants.sizeOf_spec]
          omega
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h

/-- `v.UnfoldedPath Pi`: following the path elements `Pi` from `v`, no `field`
    element ever selects a field of a *folded* ADT (one whose `cons` flag is
    `false`).

    BC place projection has no rule for a folded ADT — `PlaceProj-Field-Cons`
    requires a constructor application and there is no `PlaceProj-Field-Adt` on
    the BC side — so every LLBCα path that mirrors a BC access satisfies this
    (`PlaceEval.unfoldedPath`). Auxiliary results that must rebuild BC typing
    information after walking a path take it as a side condition: for a folded
    ADT, `Value.WellFormed` constrains the fields by the *declared* field types
    (`HasType`), and that cannot be re-established from the layout information a
    write preserves. -/
inductive Value.UnfoldedPath : Value → PathElems → Prop where
  /-- The empty path imposes nothing. -/
  | nil : ∀ {v : Value} {Pi : PathElems}, Pi = [] → Value.UnfoldedPath v Pi
  /-- A step may descend into any child; selecting a field of an ADT requires
      that ADT to be a constructor application. -/
  | step : ∀ {v c : Value} {e : PathElem} {Pi Q : PathElems},
      Pi = e :: Q →
      v.childAt e = some c →
      (∀ {T : String} {n : Nat} {cons : Bool}
        {αs : Option AdtHeader}
        {τs : List BC.Ty} {υs : List Value} {f : Nat} {ηs ζ φ},
        v = .adt T n cons αs τs υs ηs ζ φ → e = .field f →
        cons = true) →
      Value.UnfoldedPath c Q →
      Value.UnfoldedPath v Pi

/-- Inversion: a nonempty unfolded path selects a child and its tail is
    unfolded from that child. -/
theorem Value.UnfoldedPath.tail {v c : Value} {e : PathElem} {Q : PathElems}
    (h : Value.UnfoldedPath v (e :: Q)) (hchild : v.childAt e = some c) :
    Value.UnfoldedPath c Q := by
  cases h with
  | nil hPi => simp at hPi
  | step hPi hchild' _ hinner =>
      injection hPi with he hQ
      subst he
      subst hQ
      rw [hchild'] at hchild
      injection hchild with hc
      subst hc
      exact hinner

/-- Inversion: a nonempty unfolded path out of an ADT that selects a field
    forces the ADT to be a constructor application. -/
theorem Value.UnfoldedPath.adt_cons {T : String} {n : Nat}
    {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {f : Nat} {Q : PathElems}
    (h : Value.UnfoldedPath (.adt T n cons αs τs υs ηs ζ φ)
      (.field f :: Q)) :
    cons = true := by
  cases h with
  | nil hPi => simp at hPi
  | step hPi _ hadt _ =>
      injection hPi with he _
      subst he
      exact hadt rfl rfl

/-- Writing through a path preserves the side condition: a write replaces the
    value at the end of the path and leaves every ADT it traverses (in
    particular its `cons` flag) untouched. -/
theorem Value.UnfoldedPath.write {w w' nt : Value} {P : PathElems}
    (hwrite : Write w P nt w') (h : w.UnfoldedPath P) :
    w'.UnfoldedPath P := by
  induction hwrite with
  | ifThenElse hv hP hout _ ih =>
      subst hv; subst hout; subst hP
      exact .step rfl rfl (by simp) (ih (h.tail rfl))
  | base hP hout => exact .nil hP
  | var hv hP hout _ ih
  | derefBox hv hP hout _ ih
  | derefMutBorrow hv hP hout _ ih
  | pinnedMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih
  | virtualMutLoan hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih
  | resLoan hv hP hout _ ih
  | activatedResLoan hv hP hout _ ih
  | activatedResBorrow hv hP hout _ ih
  | cyclicResLoan hv hP hout _ ih
  | bot hv hP hout _ ih
  | deadMutBorrow hv hP hout _ ih
  | deadShrBorrow hv hP hout _ ih
  | shrLoan hv hP hout _ ih =>
      subst hv
      subst hout
      subst hP
      exact .step rfl rfl (by simp) (ih (h.tail rfl))
  | fieldTuple hv hlookup hP hout _ ih =>
      subst hv
      subst hout
      subst hP
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      refine .step rfl ?_ (by simp)
        (ih (h.tail (by simpa [Value.childAt] using hlookup)))
      simpa [Value.childAt] using
        List.getElem?_set_self (by simpa using hi)
  | fieldAdt hv hlookup hP hout _ ih =>
      subst hv
      subst hout
      subst hP
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hcons := h.adt_cons
      subst hcons
      refine .step rfl ?_ (fun hv _ => by
          injection hv with _ hn hc _ _ _
          subst hn
          subst hc
          exact rfl)
        (ih (h.tail (by simpa [Value.childAt] using hlookup)))
      simpa [Value.childAt] using
        List.getElem?_set_self (by simpa using hi)
  | fieldVariants hv hlookup hP hout _ ih =>
      subst hv
      subst hout
      subst hP
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      refine .step rfl ?_ (fun hv _ => by cases hv)
        (ih (h.tail (by simpa [Value.childAt] using hlookup)))
      simpa [Value.childAt] using
        List.getElem?_set_self (by simpa using hi)

/-- `Ω.UnfoldedPath π`: the environment path `π` never selects a field of a
    folded ADT (see `Value.UnfoldedPath`). This is the form in which the side
    condition travels through the simulation proofs, because a place evaluation
    resolves a variable before walking its projections. -/
def Env.UnfoldedPath (Ω : Env) (π : Path) : Prop :=
  ∀ root, Ω.lookup π.pos = some root → root.UnfoldedPath π.projs

/-- Disjointness is preserved by dropping a shared head element. -/
private theorem PathElems.disjoint_cons {e : PathElem} {P P' : PathElems}
    (hd : PathElems.Disjoint (e :: P) (e :: P')) : PathElems.Disjoint P P' :=
  ⟨fun h => hd.1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩),
   fun h => hd.2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)⟩

/-- A single-step read peels one path element: it succeeds exactly when that element selects
a child, and then reads recursively into it. -/
theorem Read.cons_iff {v r : Value} {e : PathElem} {P : PathElems} :
    Read v (e :: P) r ↔ ∃ c, v.childAt e = some c ∧ Read c P r := by
  constructor
  · intro h
    cases h with
    | ifThenElse he0 hp hr =>
        subst he0
        injection hp with he hQ
        subst he; subst hQ
        exact ⟨_, rfl, hr⟩
    | base hp _ => simp at hp
    | var he0 hp hr =>
        subst he0
        injection hp with he hQ
        subst he
        subst hQ
        exact ⟨_, rfl, hr⟩
    | derefBox he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | derefMutBorrow he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | pinnedMutBorrow he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | cyclicMutBorrow he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | virtualMutLoan he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | fakeMutLoan he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | resLoan he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | activatedResLoan he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | activatedResBorrow he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | cyclicResLoan he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | bot he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | deadMutBorrow he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | deadShrBorrow he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | shrLoan he0 hp hr => subst he0; injection hp with he hQ; subst he; subst hQ; exact ⟨_, rfl, hr⟩
    | fieldTuple he0 hlookup hp hr =>
        subst he0
        injection hp with he hQ
        subst he
        subst hQ
        exact ⟨_, hlookup, hr⟩
    | fieldAdt he0 hlookup hp hr =>
        subst he0
        injection hp with he hQ
        subst he
        subst hQ
        exact ⟨_, hlookup, hr⟩
    | fieldVariants he0 hlookup hp hr =>
        subst he0
        injection hp with he hQ
        subst he
        subst hQ
        exact ⟨_, hlookup, hr⟩
  · rintro ⟨c, hc, hr⟩
    cases e with
    | ifThenElse =>
        cases v with
        | ifThenElse s b inner τ_i_0 τ =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact .ifThenElse rfl rfl hr
        | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
        | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
        | deadShrBorrow | resLoan | resBorrow | activatedResLoan | activatedResBorrow
        | cyclicResLoan | cyclicResBorrow | box | adt | variants | bot | fnPtr =>
            simp [Value.childAt] at hc
    | var =>
        cases v with
        | ifThenElse => simp [Value.childAt] at hc
        | fnPtr _ _ _ => simp [Value.childAt] at hc
        | var _ _ =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact Read.var rfl rfl hr
        | lit _ _ => simp [Value.childAt] at hc
        | tuple _ => simp [Value.childAt] at hc
        | box _ => simp [Value.childAt] at hc
        | mutBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | deadMutBorrow _ _ => simp [Value.childAt] at hc
        | shrBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | deadShrBorrow _ => simp [Value.childAt] at hc
        | mutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutBorrow _ _ _ => simp [Value.childAt] at hc
        | pinnedMutBorrow _ _ _ => simp [Value.childAt] at hc
        | virtualMutLoan _ _ _ _ _ => simp [Value.childAt] at hc
        | fakeMutLoan _ _ => simp [Value.childAt] at hc
        | resLoan | resBorrow | activatedResLoan | activatedResBorrow
        | cyclicResLoan | cyclicResBorrow => simp [Value.childAt] at hc
        | shrLoan _ _ _ => simp [Value.childAt] at hc
        | adt _ _ _ _ _ _ => simp [Value.childAt] at hc
        | variants _ _ _ _ _ => simp [Value.childAt] at hc
        | bot _ _ => simp [Value.childAt] at hc
    | deref =>
        cases v with
        | ifThenElse => simp [Value.childAt] at hc
        | fnPtr _ _ _ => simp [Value.childAt] at hc
        | box _ => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact Read.derefBox rfl rfl hr
        | mutBorrow _ _ _ _ _ =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact Read.derefMutBorrow rfl rfl hr
        | deadMutBorrow _ _ => simp [Value.childAt] at hc
        | lit _ _ => simp [Value.childAt] at hc
        | var _ _ => simp [Value.childAt] at hc
        | tuple _ => simp [Value.childAt] at hc
        | mutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutBorrow _ _ _ => simp [Value.childAt] at hc
        | pinnedMutBorrow _ _ _ _ _ =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact Read.pinnedMutBorrow rfl rfl hr
        | virtualMutLoan _ _ _ _ _ => simp [Value.childAt] at hc
        | fakeMutLoan _ _ => simp [Value.childAt] at hc
        | resLoan | resBorrow | activatedResLoan | activatedResBorrow
        | cyclicResLoan | cyclicResBorrow => simp [Value.childAt] at hc
        | shrLoan _ _ _ => simp [Value.childAt] at hc
        | shrBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | deadShrBorrow _ => simp [Value.childAt] at hc
        | adt _ _ _ _ _ _ => simp [Value.childAt] at hc
        | variants _ _ _ _ _ => simp [Value.childAt] at hc
        | bot _ _ => simp [Value.childAt] at hc
    | loan =>
        cases v with
        | ifThenElse => simp [Value.childAt] at hc
        | fnPtr _ _ _ => simp [Value.childAt] at hc
        | shrLoan _ _ _ => simp only [Value.childAt, Option.some.injEq] at hc; subst hc; exact Read.shrLoan rfl rfl hr
        | virtualMutLoan _ _ _ _ _ =>
            simp only [Value.childAt, Option.some.injEq] at hc; subst hc
            exact Read.virtualMutLoan rfl rfl hr
        | fakeMutLoan _ _ =>
            simp only [Value.childAt, Option.some.injEq] at hc; subst hc
            exact Read.fakeMutLoan rfl rfl hr
        | resLoan =>
            simp only [Value.childAt, Option.some.injEq] at hc; subst hc
            exact Read.resLoan rfl rfl hr
        | activatedResLoan =>
            simp only [Value.childAt, Option.some.injEq] at hc; subst hc
            exact Read.activatedResLoan rfl rfl hr
        | activatedResBorrow =>
            simp only [Value.childAt, Option.some.injEq] at hc; subst hc
            exact Read.activatedResBorrow rfl rfl hr
        | cyclicResLoan =>
            simp only [Value.childAt, Option.some.injEq] at hc; subst hc
            exact Read.cyclicResLoan rfl rfl hr
        | resBorrow | cyclicResBorrow => simp [Value.childAt] at hc
        | lit _ _ => simp [Value.childAt] at hc
        | var _ _ => simp [Value.childAt] at hc
        | tuple _ => simp [Value.childAt] at hc
        | box _ => simp [Value.childAt] at hc
        | mutBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | deadMutBorrow _ _ => simp [Value.childAt] at hc
        | shrBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | deadShrBorrow _ => simp [Value.childAt] at hc
        | mutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutBorrow _ _ _ => simp [Value.childAt] at hc
        | pinnedMutBorrow _ _ _ => simp [Value.childAt] at hc
        | adt _ _ _ _ _ _ => simp [Value.childAt] at hc
        | variants _ _ _ _ _ => simp [Value.childAt] at hc
        | bot _ _ => simp [Value.childAt] at hc
    | bot =>
        cases v with
        | ifThenElse => simp [Value.childAt] at hc
        | fnPtr _ _ _ => simp [Value.childAt] at hc
        | bot v _ =>
            cases v with
            | none => simp [Value.childAt] at hc
            | some _ =>
                simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                exact Read.bot rfl rfl hr
        | deadMutBorrow _ _ _ _ _ v =>
            cases v with
            | none => simp [Value.childAt] at hc
            | some _ =>
                simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                exact Read.deadMutBorrow rfl rfl hr
        | deadShrBorrow _ _ _ v =>
            cases v with
            | none => simp [Value.childAt] at hc
            | some _ =>
                simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                exact Read.deadShrBorrow rfl rfl hr
        | lit _ _ => simp [Value.childAt] at hc
        | var _ _ => simp [Value.childAt] at hc
        | tuple _ => simp [Value.childAt] at hc
        | box _ => simp [Value.childAt] at hc
        | mutBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | shrBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | mutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutBorrow _ _ _ => simp [Value.childAt] at hc
        | pinnedMutBorrow _ _ _ => simp [Value.childAt] at hc
        | virtualMutLoan _ _ _ _ _ => simp [Value.childAt] at hc
        | fakeMutLoan _ _ => simp [Value.childAt] at hc
        | resLoan | resBorrow | activatedResLoan | activatedResBorrow
        | cyclicResLoan | cyclicResBorrow => simp [Value.childAt] at hc
        | shrLoan _ _ _ => simp [Value.childAt] at hc
        | adt _ _ _ _ _ _ => simp [Value.childAt] at hc
        | variants _ _ _ _ _ => simp [Value.childAt] at hc
    | cycle =>
        cases v with
        | ifThenElse => simp [Value.childAt] at hc
        | fnPtr _ _ _ => simp [Value.childAt] at hc
        | cyclicMutBorrow _ _ _ =>
            simp only [Value.childAt, Option.some.injEq] at hc; subst hc
            exact Read.cyclicMutBorrow rfl rfl hr
        | pinnedMutBorrow _ _ _ => simp [Value.childAt] at hc
        | lit _ _ => simp [Value.childAt] at hc
        | var _ _ => simp [Value.childAt] at hc
        | tuple _ => simp [Value.childAt] at hc
        | box _ => simp [Value.childAt] at hc
        | mutBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | deadMutBorrow _ _ => simp [Value.childAt] at hc
        | shrBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | deadShrBorrow _ => simp [Value.childAt] at hc
        | mutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | virtualMutLoan _ _ _ _ _ => simp [Value.childAt] at hc
        | fakeMutLoan _ _ => simp [Value.childAt] at hc
        | resLoan | resBorrow | activatedResLoan | activatedResBorrow
        | cyclicResLoan | cyclicResBorrow => simp [Value.childAt] at hc
        | shrLoan _ _ _ => simp [Value.childAt] at hc
        | adt _ _ _ _ _ _ => simp [Value.childAt] at hc
        | variants _ _ _ _ _ => simp [Value.childAt] at hc
        | bot _ _ => simp [Value.childAt] at hc
    | field i =>
        cases v with
        | ifThenElse => simp [Value.childAt] at hc
        | fnPtr _ _ _ => simp [Value.childAt] at hc
        | tuple vs => exact Read.fieldTuple rfl hc rfl hr
        | adt _ _ _ _ _ υs => exact Read.fieldAdt rfl hc rfl hr
        | variants _ _ _ υs _ => exact Read.fieldVariants rfl hc rfl hr
        | lit _ _ => simp [Value.childAt] at hc
        | var _ _ => simp [Value.childAt] at hc
        | box _ => simp [Value.childAt] at hc
        | mutBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | deadMutBorrow _ _ => simp [Value.childAt] at hc
        | shrBorrow _ _ _ _ _ => simp [Value.childAt] at hc
        | deadShrBorrow _ => simp [Value.childAt] at hc
        | mutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutLoan _ _ _ _ _ _ => simp [Value.childAt] at hc
        | cyclicMutBorrow _ _ _ => simp [Value.childAt] at hc
        | pinnedMutBorrow _ _ _ => simp [Value.childAt] at hc
        | virtualMutLoan _ _ _ _ _ => simp [Value.childAt] at hc
        | fakeMutLoan _ _ => simp [Value.childAt] at hc
        | resLoan | resBorrow | activatedResLoan | activatedResBorrow
        | cyclicResLoan | cyclicResBorrow => simp [Value.childAt] at hc
        | shrLoan _ _ _ => simp [Value.childAt] at hc
        | bot _ _ => simp [Value.childAt] at hc

def PathElem.branch? : PathElem → Option Nat
  | .field i => some i
  | .deref | .loan | .bot | .var | .cycle | .ifThenElse => none

def PathElems.branches (P : PathElems) : List Nat :=
  P.filterMap PathElem.branch?

/-- Continue a read through a known immediate child. -/
theorem Read.after_child {source child out : Value} {e : PathElem} {P : PathElems}
    (h : Read source (e :: P) out) (hc : source.childAt e = some child) :
    Read child P out := by
  obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
  rw [hc] at hw
  cases hw
  exact hr

/-- Entering a cyclic mutable borrow through `cycle` crosses a borrow exactly
    like `deref` does, so it contributes the same anonymous step. -/
def PathElem.borrowTrace? : PathElem → Option (Option Nat)
  | .deref | .cycle => some none
  | .field i => some (some i)
  | .loan | .bot | .var | .ifThenElse => none

def PathElems.borrowTrace (P : PathElems) : List (Option Nat) :=
  P.filterMap PathElem.borrowTrace?

@[simp] theorem PathElems.branches_ifThenElse (P : PathElems) :
    PathElems.branches (.ifThenElse :: P) = PathElems.branches P := rfl

@[simp] theorem PathElems.borrowTrace_ifThenElse (P : PathElems) :
    PathElems.borrowTrace (.ifThenElse :: P) = PathElems.borrowTrace P := rfl

@[simp] theorem PathElems.branches_deref (P : PathElems) :
    PathElems.branches (.deref :: P) = PathElems.branches P := rfl

@[simp] theorem PathElems.branches_loan (P : PathElems) :
    PathElems.branches (.loan :: P) = PathElems.branches P := rfl

@[simp] theorem PathElems.branches_bot (P : PathElems) :
    PathElems.branches (.bot :: P) = PathElems.branches P := rfl

@[simp] theorem PathElems.branches_var (P : PathElems) :
    PathElems.branches (.var :: P) = PathElems.branches P := rfl

@[simp] theorem PathElems.branches_cycle (P : PathElems) :
    PathElems.branches (.cycle :: P) = PathElems.branches P := rfl

@[simp] theorem PathElems.branches_field (i : Nat) (P : PathElems) :
    PathElems.branches (.field i :: P) =
      i :: PathElems.branches P := rfl

@[simp] theorem PathElems.borrowTrace_deref (P : PathElems) :
    PathElems.borrowTrace (.deref :: P) =
      none :: PathElems.borrowTrace P := rfl

@[simp] theorem PathElems.borrowTrace_cycle (P : PathElems) :
    PathElems.borrowTrace (.cycle :: P) =
      none :: PathElems.borrowTrace P := rfl

@[simp] theorem PathElems.borrowTrace_loan (P : PathElems) :
    PathElems.borrowTrace (.loan :: P) =
      PathElems.borrowTrace P := rfl

@[simp] theorem PathElems.borrowTrace_bot (P : PathElems) :
    PathElems.borrowTrace (.bot :: P) =
      PathElems.borrowTrace P := rfl

@[simp] theorem PathElems.borrowTrace_var (P : PathElems) :
    PathElems.borrowTrace (.var :: P) =
      PathElems.borrowTrace P := rfl

@[simp] theorem PathElems.borrowTrace_field (i : Nat) (P : PathElems) :
    PathElems.borrowTrace (.field i :: P) =
      some i :: PathElems.borrowTrace P := rfl

theorem PathElems.branches_append (P Q : PathElems) :
    PathElems.branches (P ++ Q) =
      PathElems.branches P ++ PathElems.branches Q := by
  induction P with
  | nil => rfl
  | cons e P ih =>
      cases e with
      | ifThenElse => exact ih
      | deref =>
          change PathElems.branches (P ++ Q) =
            PathElems.branches P ++ PathElems.branches Q
          exact ih
      | loan =>
          change PathElems.branches (P ++ Q) =
            PathElems.branches P ++ PathElems.branches Q
          exact ih
      | bot =>
          change PathElems.branches (P ++ Q) =
            PathElems.branches P ++ PathElems.branches Q
          exact ih
      | var =>
          change PathElems.branches (P ++ Q) =
            PathElems.branches P ++ PathElems.branches Q
          exact ih
      | cycle =>
          change PathElems.branches (P ++ Q) =
            PathElems.branches P ++ PathElems.branches Q
          exact ih
      | field i =>
          change i :: PathElems.branches (P ++ Q) =
            i :: (PathElems.branches P ++ PathElems.branches Q)
          rw [ih]

theorem PathElems.borrowTrace_append (P Q : PathElems) :
    PathElems.borrowTrace (P ++ Q) =
      PathElems.borrowTrace P ++ PathElems.borrowTrace Q := by
  induction P with
  | nil => rfl
  | cons e P ih =>
      cases e with
      | ifThenElse => exact ih
      | deref =>
          change none :: PathElems.borrowTrace (P ++ Q) =
            none :: (PathElems.borrowTrace P ++
              PathElems.borrowTrace Q)
          rw [ih]
      | cycle =>
          change none :: PathElems.borrowTrace (P ++ Q) =
            none :: (PathElems.borrowTrace P ++
              PathElems.borrowTrace Q)
          rw [ih]
      | loan =>
          change PathElems.borrowTrace (P ++ Q) =
            PathElems.borrowTrace P ++ PathElems.borrowTrace Q
          exact ih
      | bot =>
          change PathElems.borrowTrace (P ++ Q) =
            PathElems.borrowTrace P ++ PathElems.borrowTrace Q
          exact ih
      | var =>
          change PathElems.borrowTrace (P ++ Q) =
            PathElems.borrowTrace P ++ PathElems.borrowTrace Q
          exact ih
      | field i =>
          change some i :: PathElems.borrowTrace (P ++ Q) =
            some i :: (PathElems.borrowTrace P ++
              PathElems.borrowTrace Q)
          rw [ih]

private theorem PathElems.borrowTrace_filterMap (P : PathElems) :
    (PathElems.borrowTrace P).filterMap id =
      PathElems.branches P := by
  induction P with
  | nil => rfl
  | cons e P ih =>
      cases e with
      | ifThenElse => exact ih
      | deref =>
          change (PathElems.borrowTrace P).filterMap id =
            PathElems.branches P
          exact ih
      | cycle =>
          change (PathElems.borrowTrace P).filterMap id =
            PathElems.branches P
          exact ih
      | loan =>
          change (PathElems.borrowTrace P).filterMap id =
            PathElems.branches P
          exact ih
      | bot =>
          change (PathElems.borrowTrace P).filterMap id =
            PathElems.branches P
          exact ih
      | var =>
          change (PathElems.borrowTrace P).filterMap id =
            PathElems.branches P
          exact ih
      | field i =>
          change i ::
              (PathElems.borrowTrace P).filterMap id =
            i :: PathElems.branches P
          rw [ih]

theorem PathElems.branches_eq_of_borrowTrace_eq
    {P Q : PathElems}
    (h : PathElems.borrowTrace P =
      PathElems.borrowTrace Q) :
    PathElems.branches P = PathElems.branches Q := by
  have hfiltered :=
    congrArg (List.filterMap id) h
  rw [PathElems.borrowTrace_filterMap,
    PathElems.borrowTrace_filterMap] at hfiltered
  exact hfiltered

theorem PathElems.branches_prefix {P Q : PathElems}
    (h : P <+: Q) :
    PathElems.branches P <+: PathElems.branches Q := by
  obtain ⟨suffix, rfl⟩ := h
  exact ⟨PathElems.branches suffix,
    (PathElems.branches_append P suffix).symm⟩

theorem PathElems.branches_comparable_of_comparable
    {P Q : PathElems} (h : P <+: Q ∨ Q <+: P) :
    PathElems.branches P <+: PathElems.branches Q ∨
      PathElems.branches Q <+: PathElems.branches P := by
  rcases h with h | h
  · exact Or.inl (PathElems.branches_prefix h)
  · exact Or.inr (PathElems.branches_prefix h)

private theorem PathElems.comparable_cons {e : PathElem}
    {P Q : PathElems} (h : P <+: Q ∨ Q <+: P) :
    e :: P <+: e :: Q ∨ e :: Q <+: e :: P := by
  rcases h with h | h
  · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
  · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

theorem Read.comparable_of_branches_comparable
    {v r r' : Value} {P Q : PathElems}
    (hP : Read v P r) (hQ : Read v Q r')
    (hbranches :
      PathElems.branches P <+: PathElems.branches Q ∨
      PathElems.branches Q <+: PathElems.branches P) :
    P <+: Q ∨ Q <+: P := by
  induction hP generalizing Q r' with
  | ifThenElse hvalue hpath hinner ih =>
      subst hvalue; subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          obtain ⟨child, hchild, hread⟩ := Read.cons_iff.mp hQ
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hchild
  | base hpath hvalue =>
      subst hpath
      subst hvalue
      exact Or.inl List.nil_prefix
  | var hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | cycle => simp [Value.childAt] at hchild
          | field _ => simp [Value.childAt] at hchild
  | derefBox hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | cycle => simp [Value.childAt] at hchild
          | field _ => simp [Value.childAt] at hchild
  | derefMutBorrow hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | cycle => simp [Value.childAt] at hchild
          | field _ => simp [Value.childAt] at hchild
  | pinnedMutBorrow hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | cycle => simp [Value.childAt] at hchild
          | field _ => simp [Value.childAt] at hchild
  | cyclicMutBorrow hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | cycle =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | field _ => simp [Value.childAt] at hchild
  | virtualMutLoan hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref => simp [Value.childAt] at hchild
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | bot => simp [Value.childAt] at hchild
          | cycle => simp [Value.childAt] at hchild
          | field _ => simp [Value.childAt] at hchild
  | fakeMutLoan hvalue hpath hinner ih
  | resLoan hvalue hpath hinner ih
  | activatedResLoan hvalue hpath hinner ih
  | activatedResBorrow hvalue hpath hinner ih
  | cyclicResLoan hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref => simp [Value.childAt] at hchild
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | bot => simp [Value.childAt] at hchild
          | cycle => simp [Value.childAt] at hchild
          | field _ => simp [Value.childAt] at hchild
  | bot hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | cycle => simp [Value.childAt] at hchild
          | field _ => simp [Value.childAt] at hchild
  | deadMutBorrow hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | cycle => simp [Value.childAt] at hchild
          | field _ => simp [Value.childAt] at hchild
  | deadShrBorrow hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | cycle => simp [Value.childAt] at hchild
          | field _ => simp [Value.childAt] at hchild
  | shrLoan hvalue hpath hinner ih =>
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref => simp [Value.childAt] at hchild
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact PathElems.comparable_cons (ih hread hbranches)
          | bot => simp [Value.childAt] at hchild
          | cycle => simp [Value.childAt] at hchild
          | field _ => simp [Value.childAt] at hchild
  | fieldTuple hvalue hlookup hpath hinner ih =>
      rename_i result childValue tupleValues fieldIndex tailPath
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | cycle => simp [Value.childAt] at hchild
          | field j =>
              by_cases hij : tupleValues = j
              · subst j
                simp only [Value.childAt] at hchild
                rw [hlookup] at hchild
                injection hchild
                subst_vars
                have htails := hbranches
                simp only [PathElems.branches_field,
                  List.cons_prefix_cons, true_and] at htails
                exact PathElems.comparable_cons (ih hread htails)
              · simp [PathElems.branches_field, hij] at hbranches
                exact (hij hbranches.1.symm).elim
  | fieldAdt hvalue hlookup hpath hinner ih =>
      rename_i _ _ fieldIndex _ _
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | cycle => simp [Value.childAt] at hchild
          | field j =>
              by_cases hij : fieldIndex = j
              · subst j
                simp only [Value.childAt] at hchild
                rw [hlookup] at hchild
                injection hchild
                subst_vars
                have htails := hbranches
                simp only [PathElems.branches_field,
                  List.cons_prefix_cons, true_and] at htails
                exact PathElems.comparable_cons (ih hread htails)
              · simp [PathElems.branches_field, hij] at hbranches
                exact (hij hbranches.1.symm).elim
  | fieldVariants hvalue hlookup hpath hinner ih =>
      rename_i _ _ fieldIndex _ _
      subst hvalue
      subst hpath
      cases Q with
      | nil => exact Or.inr List.nil_prefix
      | cons e Q =>
          rw [Read.cons_iff] at hQ
          obtain ⟨child, hchild, hread⟩ := hQ
          cases e with
          | ifThenElse => simp [Value.childAt] at hchild
          | var => simp [Value.childAt] at hchild
          | deref => simp [Value.childAt] at hchild
          | loan => simp [Value.childAt] at hchild
          | bot => simp [Value.childAt] at hchild
          | cycle => simp [Value.childAt] at hchild
          | field j =>
              by_cases hij : fieldIndex = j
              · subst j
                simp only [Value.childAt] at hchild
                rw [hlookup] at hchild
                injection hchild
                subst_vars
                have htails := hbranches
                simp only [PathElems.branches_field,
                  List.cons_prefix_cons, true_and] at htails
                exact PathElems.comparable_cons (ih hread htails)
              · simp [PathElems.branches_field, hij] at hbranches
                exact (hij hbranches.1.symm).elim

private theorem Read.mutBorrow_nonempty_borrowTrace
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {v_c r : Value}
    (hread : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) P r)
    (hne : P ≠ []) :
    PathElems.borrowTrace P ≠ [] := by
  cases P with
  | nil => exact (hne rfl).elim
  | cons e P =>
      rw [Read.cons_iff] at hread
      obtain ⟨child, hchild, hinner⟩ := hread
      cases e with
      | ifThenElse => simp [Value.childAt] at hchild
      | var => simp [Value.childAt] at hchild
      | deref => simp
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field _ => simp [Value.childAt] at hchild

theorem Read.mutBorrow_paths_eq_of_comparable_trace
    {v : Value} {P Q : PathElems} {ℓ : LoanId}
    {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Ty} {v_c v'_c : Value}
    (hread : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hread' : Read v Q (.mutBorrow ℓ α'₀ α' τ'_p_0 τ'_p v'_c))
    (hcomparable : P <+: Q ∨ Q <+: P)
    (htrace :
      PathElems.borrowTrace Q =
        PathElems.borrowTrace P) :
    Q = P := by
  rcases hcomparable with hprefix | hprefix
  · obtain ⟨suffix, hQ⟩ :=
      PathElems.isPrefix_exists_append hprefix
    subst Q
    obtain ⟨mid, hprefixRead, hsuffixRead⟩ := hread'.split
    have hmid := Read.det hprefixRead hread
    subst mid
    have htraceSuffix :
        PathElems.borrowTrace suffix = [] := by
      rw [PathElems.borrowTrace_append] at htrace
      have happend :
          PathElems.borrowTrace P ++
              PathElems.borrowTrace suffix =
            PathElems.borrowTrace P ++ [] := by
        simpa using htrace
      exact List.append_right_injective _ happend
    by_cases hsuffix : suffix = []
    · subst suffix
      simp
    · exact (Read.mutBorrow_nonempty_borrowTrace
        hsuffixRead hsuffix htraceSuffix).elim
  · obtain ⟨suffix, hP⟩ :=
      PathElems.isPrefix_exists_append hprefix
    subst P
    obtain ⟨mid, hprefixRead, hsuffixRead⟩ := hread.split
    have hmid := Read.det hprefixRead hread'
    subst mid
    have htraceSuffix :
        PathElems.borrowTrace suffix = [] := by
      rw [PathElems.borrowTrace_append] at htrace
      have happend :
          PathElems.borrowTrace Q ++
              PathElems.borrowTrace suffix =
            PathElems.borrowTrace Q ++ [] := by
        simpa using htrace.symm
      exact List.append_right_injective _ happend
    by_cases hsuffix : suffix = []
    · subst suffix
      simp
    · exact (Read.mutBorrow_nonempty_borrowTrace
        hsuffixRead hsuffix htraceSuffix).elim

/-- Writing at a path does not affect a read at a disjoint path (value level). -/
theorem Write.read_disjoint_value {v nt r out : Value} {π π' : PathElems}
    (hw : Write v π nt out) (hd : PathElems.Disjoint π π') :
    Read out π' r ↔ Read v π' r := by
  induction hw generalizing π' r with
  | ifThenElse he hp ho hw ih =>
      subst he; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e P =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']
              exact ih (PathElems.disjoint_cons hd)
          | var | deref | loan | bot | cycle | field => simp [Value.childAt]
  | base hp _ => subst hp; exact absurd List.nil_prefix hd.1
  | var he0 hp ho hw' ih =>
      subst he0
      subst hp
      subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq,
                exists_eq_left']
              exact ih hd2
          | deref => simp [Value.childAt]
          | loan => simp [Value.childAt]
          | bot => simp [Value.childAt]
          | cycle => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | derefBox he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | deref =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']; exact ih hd2
          | loan => simp [Value.childAt]
          | bot => simp [Value.childAt]
          | cycle => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | derefMutBorrow he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | deref =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']; exact ih hd2
          | loan => simp [Value.childAt]
          | bot => simp [Value.childAt]
          | cycle => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | pinnedMutBorrow he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | deref =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']; exact ih hd2
          | loan => simp [Value.childAt]
          | bot => simp [Value.childAt]
          | cycle => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | cyclicMutBorrow he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | deref => simp [Value.childAt]
          | loan => simp [Value.childAt]
          | bot => simp [Value.childAt]
          | cycle =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']; exact ih hd2
          | field _ => simp [Value.childAt]
  | virtualMutLoan he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | loan =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']; exact ih hd2
          | bot => simp [Value.childAt]
          | deref => simp [Value.childAt]
          | cycle => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | fakeMutLoan he0 hp ho hw' ih
  | resLoan he0 hp ho hw' ih
  | activatedResLoan he0 hp ho hw' ih
  | activatedResBorrow he0 hp ho hw' ih
  | cyclicResLoan he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | loan =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']; exact ih hd2
          | bot => simp [Value.childAt]
          | deref => simp [Value.childAt]
          | cycle => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | bot he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | bot =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']; exact ih hd2
          | loan => simp [Value.childAt]
          | deref => simp [Value.childAt]
          | cycle => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | deadMutBorrow he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | bot =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']; exact ih hd2
          | loan => simp [Value.childAt]
          | deref => simp [Value.childAt]
          | cycle => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | deadShrBorrow he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | bot =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']; exact ih hd2
          | loan => simp [Value.childAt]
          | deref => simp [Value.childAt]
          | cycle => simp [Value.childAt]
          | field _ => simp [Value.childAt]
  | shrLoan he0 hp ho hw' ih =>
      subst he0; subst hp; subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | loan =>
              have hd2 := PathElems.disjoint_cons hd
              simp only [Value.childAt, Option.some.injEq, exists_eq_left']; exact ih hd2
          | bot => simp [Value.childAt]
          | deref => simp [Value.childAt]
          | cycle => simp [Value.childAt]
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
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | deref => simp [Value.childAt]
          | loan => simp [Value.childAt]
          | bot => simp [Value.childAt]
          | cycle => simp [Value.childAt]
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
  | fieldAdt he0 hlookup hp ho hw' ih =>
      rename_i _ fieldIndex _ _
      subst he0
      subst hp
      subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | deref => simp [Value.childAt]
          | loan => simp [Value.childAt]
          | bot => simp [Value.childAt]
          | cycle => simp [Value.childAt]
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
  | fieldVariants he0 hlookup hp ho hw' ih =>
      rename_i _ fieldIndex _ _
      subst he0
      subst hp
      subst ho
      cases π' with
      | nil => exact absurd List.nil_prefix hd.2
      | cons e' P' =>
          rw [Read.cons_iff, Read.cons_iff]
          cases e' with
          | ifThenElse => simp [Value.childAt]
          | var => simp [Value.childAt]
          | deref => simp [Value.childAt]
          | loan => simp [Value.childAt]
          | bot => simp [Value.childAt]
          | cycle => simp [Value.childAt]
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

/-- **A write never moves the frame boundary.** `Env.update` replaces one
    binding in place, whichever side of the boundary it falls on. -/
theorem EnvWrite.curFrame_bindings_length {Ω Ω' : Env} {π : Path} {new : Value}
    (hwrite : EnvWrite Ω π new Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  cases hwrite with
  | base _ _ hΩ =>
      subst hΩ
      exact Env.curFrame_bindings_length_update _ _ _

/-- Two environment paths rooted at different binding positions are disjoint:
    `Path.IsPrefix` demands equal positions. -/
theorem Path.disjoint_of_pos_ne {p p' : Path} (h : p.pos ≠ p'.pos) :
    Path.Disjoint p p' :=
  ⟨fun hp => h hp.1, fun hp => h hp.1.symm⟩

/-- Writing at `p` does not affect a read at a disjoint path `p'`. -/
theorem EnvWrite.read_disjoint {nt r : Value} {env env' : Env} {p p' : Path} (hw : EnvWrite env p nt env')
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
              exact EnvRead.base hl ((Write.read_disjoint_value hwrite hdπ).mp hread)
        · intro hr
          cases hr with
          | base hl' hread =>
              have heq := hl.symm.trans hl'
              injection heq with ht; subst ht
              exact EnvRead.base (Env.lookup_update_self hl)
                ((Write.read_disjoint_value hwrite hdπ).mpr hread)
      · constructor
        · intro hr
          cases hr with
          | base hl' hread =>
              rw [Env.lookup_update_ne hpos] at hl'
              exact EnvRead.base hl' hread
        · intro hr
          cases hr with
          | base hl' hread =>
              exact EnvRead.base (by rw [Env.lookup_update_ne hpos]; exact hl') hread


theorem PlaceEval.mono {Γ Γ' : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ' Ω π v P k v' π' := by
  induction h with
  | ifThenElse hv _ ih => exact .ifThenElse hv ih
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP hallow _ ih =>
      refine .derefMutBorrow hv hP ?_ ih
      rcases hallow with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      exact .derefMutBorrowDerefCapa hv hP hk (hΓΓ'.lftLe hle) ih
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      refine .derefPinnedMutBorrow hv hP ?_ ih
      rcases hallow with h | ⟨β, h, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨β, h, hΓΓ'.lftLe hle⟩
  | derefShrBorrow hv hread hallow _ ih =>
      refine .derefShrBorrow hv hread ?_ ih
      rcases hallow with h | ⟨β, h, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨β, h, hΓΓ'.lftLe hle⟩
  | enterSharedLoan hv hk _ ih => exact .enterSharedLoan hv hk ih
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv hallow ih
  | enterFakeMutLoan hv _ ih =>
      exact .enterFakeMutLoan hv ih
  | enterReservedLoan hv hk _ ih =>
      refine .enterReservedLoan hv ?_ ih
      rcases hk with h | h | h | ⟨γ, hk, hle⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨γ, hk, hΓΓ'.lftLe hle⟩))
  | enterActivatedResLoan hv _ ih => exact .enterActivatedResLoan hv ih
  | enterActivatedResBorrow hv _ ih => exact .enterActivatedResBorrow hv ih
  | cyclicResBorrow hv hP hallow hr _ ih =>
      refine .cyclicResBorrow hv hP ?_ hr ih
      rcases hallow with h | h | h | ⟨γ, hk, hle⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨γ, hk, hΓΓ'.lftLe hle⟩))
  | cyclicMutLoan hv hread _ ih =>
      exact .cyclicMutLoan hv hread ih
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv ih
  | enterDeadMutBorrow hv _ ih => exact .enterDeadMutBorrow hv ih
  | enterDeadShrBorrow hv _ ih => exact .enterDeadShrBorrow hv ih
  | fieldTuple hv hlookup hP _ ih =>
      exact .fieldTuple hv hlookup hP ih
  | fieldAdt hv hlookup hP _ ih =>
      exact .fieldAdt hv hlookup hP ih
  | fieldVariants hv hlookup hP _ ih =>
      exact .fieldVariants hv hlookup hP ih

/-- `PlaceEval.mono` needing only the order facts from the capability's
    lifetime, the only ones a place evaluation inspects. -/
theorem PlaceEval.mono_capa {Γ Γ' : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {k : Capa}
    (hΓΓ' : ∀ {γ : Lifetime} {α : Option Lifetime}, k = .deref γ →
      BC.LftLe Γ (some γ) α → BC.LftLe Γ' (some γ) α)
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ' Ω π v P k v' π' := by
  induction h with
  | ifThenElse hv _ ih => exact .ifThenElse hv (ih hΓΓ')
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hΓΓ')
  | derefMutBorrow hv hP hallow _ ih =>
      refine .derefMutBorrow hv hP ?_ (ih hΓΓ')
      rcases hallow with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      exact .derefMutBorrowDerefCapa hv hP hk (hΓΓ' hk hle) (ih hΓΓ')
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      refine .derefPinnedMutBorrow hv hP ?_ (ih hΓΓ')
      rcases hallow with h | ⟨β, h, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨β, h, hΓΓ' h hle⟩
  | derefShrBorrow hv hread hallow _ ih =>
      refine .derefShrBorrow hv hread ?_ (ih hΓΓ')
      rcases hallow with h | ⟨β, h, hle⟩
      · exact Or.inl h
      · exact Or.inr ⟨β, h, hΓΓ' h hle⟩
  | enterSharedLoan hv hk _ ih => exact .enterSharedLoan hv hk (ih hΓΓ')
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv hallow (ih hΓΓ')
  | enterFakeMutLoan hv _ ih =>
      exact .enterFakeMutLoan hv (ih hΓΓ')
  | enterReservedLoan hv hk _ ih =>
      refine .enterReservedLoan hv ?_ (ih hΓΓ')
      rcases hk with h | h | h | ⟨γ, hk, hle⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨γ, hk, hΓΓ' hk hle⟩))
  | enterActivatedResLoan hv _ ih => exact .enterActivatedResLoan hv (ih hΓΓ')
  | enterActivatedResBorrow hv _ ih => exact .enterActivatedResBorrow hv (ih hΓΓ')
  | cyclicResBorrow hv hP hallow hr _ ih =>
      refine .cyclicResBorrow hv hP ?_ hr (ih hΓΓ')
      rcases hallow with h | h | h | ⟨γ, hk, hle⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨γ, hk, hΓΓ' hk hle⟩))
  | cyclicMutLoan hv hread _ ih =>
      exact .cyclicMutLoan hv hread (ih hΓΓ')
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv (ih hΓΓ')
  | enterDeadMutBorrow hv _ ih => exact .enterDeadMutBorrow hv (ih hΓΓ')
  | enterDeadShrBorrow hv _ ih => exact .enterDeadShrBorrow hv (ih hΓΓ')
  | fieldTuple hv hlookup hP _ ih =>
      exact .fieldTuple hv hlookup hP (ih hΓΓ')
  | fieldAdt hv hlookup hP _ ih =>
      exact .fieldAdt hv hlookup hP (ih hΓΓ')
  | fieldVariants hv hlookup hP _ ih =>
      exact .fieldVariants hv hlookup hP (ih hΓΓ')

private theorem PlaceEval.deref_mono_aux
    {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {k : Capa} {α β : Lifetime}
    (hle : BC.LftLe Γ α β)
    (hk : k = .deref β)
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ Ω π v P (.deref α) v' π' := by
  induction h generalizing α β with
  | ifThenElse hv _ ih => exact .ifThenElse hv (ih hle hk)
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hle hk)
  | derefMutBorrow hv hP hallow _ ih =>
      rcases hallow with h | h | h
      · rw [hk] at h; cases h
      · rw [hk] at h; cases h
      · rw [hk] at h; cases h
  | derefMutBorrowDerefCapa hv hP hk' hδ _ ih =>
      have he := hk.symm.trans hk'
      injection he with e
      subst e
      exact .derefMutBorrowDerefCapa hv hP rfl
        (BC.LftLe.trans hle hδ) (ih hle hk)
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      have ih' := ih hle hk
      rcases hallow with h | ⟨δ, hk', hδ⟩
      · rw [hk] at h; cases h
      · have he : Capa.deref β = Capa.deref δ := hk.symm.trans hk'
        injection he with e
        subst e
        exact .derefPinnedMutBorrow hv hP
          (Or.inr ⟨α, rfl, BC.LftLe.trans hle hδ⟩) ih'
  | derefShrBorrow hv hread hallow _ ih =>
      have ih' := ih hle hk
      rcases hallow with h | ⟨δ, hk', hδ⟩
      · rw [hk] at h; cases h
      · have he : Capa.deref β = Capa.deref δ := hk.symm.trans hk'
        injection he with e
        subst e
        exact .derefShrBorrow hv hread
          (Or.inr ⟨α, rfl, BC.LftLe.trans hle hδ⟩) ih'
  | enterSharedLoan hv hne _ ih =>
      exact .enterSharedLoan hv (by intro h; cases h) (ih hle hk)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv (Or.inr ⟨α, rfl⟩) (ih hle hk)
  | enterFakeMutLoan hv _ ih =>
      exact .enterFakeMutLoan hv (ih hle hk)
  | enterReservedLoan hv hne _ ih =>
      rcases hne with hm | hi | hn | ⟨γ, hk', hγ⟩
      · rw [hk] at hm; cases hm
      · rw [hk] at hi; cases hi
      · rw [hk] at hn; cases hn
      · have he := hk.symm.trans hk'
        injection he with he
        subst he
        exact .enterReservedLoan hv
          (Or.inr (Or.inr (Or.inr ⟨α, rfl, BC.LftLe.trans hle hγ⟩))) (ih hle hk)
  | enterActivatedResLoan hv _ ih =>
      exact .enterActivatedResLoan hv (ih hle hk)
  | enterActivatedResBorrow hv _ ih =>
      exact .enterActivatedResBorrow hv (ih hle hk)
  | cyclicResBorrow hv hP hallow hr _ ih =>
      rcases hallow with hm | hi | hn | ⟨γ, hk', hγ⟩
      · rw [hk] at hm; cases hm
      · rw [hk] at hi; cases hi
      · rw [hk] at hn; cases hn
      · have he := hk.symm.trans hk'
        injection he with he
        subst he
        exact .cyclicResBorrow hv hP
          (Or.inr (Or.inr (Or.inr ⟨α, rfl, BC.LftLe.trans hle hγ⟩))) hr (ih hle hk)
  | cyclicMutLoan hv hread _ ih =>
      exact .cyclicMutLoan hv hread (ih hle hk)
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv (ih hle hk)
  | enterDeadMutBorrow hv _ ih => exact .enterDeadMutBorrow hv (ih hle hk)
  | enterDeadShrBorrow hv _ ih => exact .enterDeadShrBorrow hv (ih hle hk)
  | fieldTuple hv hlookup hP _ ih =>
      exact .fieldTuple hv hlookup hP (ih hle hk)
  | fieldAdt hv hlookup hP _ ih =>
      exact .fieldAdt hv hlookup hP (ih hle hk)
  | fieldVariants hv hlookup hP _ ih =>
      exact .fieldVariants hv hlookup hP (ih hle hk)

theorem PlaceEval.deref_mono {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {α β : Lifetime}
    (hle : BC.LftLe Γ α β)
    (h : PlaceEval Γ Ω π v P (.deref β) v' π') :
    PlaceEval Γ Ω π v P (.deref α) v' π' :=
  PlaceEval.deref_mono_aux hle rfl h

private theorem PlaceEval.deref_to_immut_aux
    {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {k : Capa} {β : Lifetime}
    (hk : k = .deref β)
    (h : PlaceEval Γ Ω π v P k v' π') :
    PlaceEval Γ Ω π v P .immut v' π' := by
  induction h with
  | ifThenElse hv _ ih => exact .ifThenElse hv (ih hk)
  | base hP hv => exact .base hP hv
  | derefBox hv hP _ ih => exact .derefBox hv hP (ih hk)
  | derefMutBorrow hv hP hallow _ ih =>
      exact .derefMutBorrow hv hP (Or.inr (Or.inl rfl)) (ih hk)
  | derefMutBorrowDerefCapa hv hP hk' hle _ ih =>
      exact .derefMutBorrow hv hP (Or.inr (Or.inl rfl)) (ih hk)
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      exact .derefPinnedMutBorrow hv hP (Or.inl rfl) (ih hk)
  | derefShrBorrow hv hread hallow _ ih =>
      exact .derefShrBorrow hv hread (Or.inl rfl) (ih hk)
  | enterSharedLoan hv hne _ ih =>
      exact .enterSharedLoan hv (by decide) (ih hk)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv (Or.inl rfl) (ih hk)
  | enterFakeMutLoan hv _ ih =>
      exact .enterFakeMutLoan hv (ih hk)
  | enterReservedLoan hv hne _ ih =>
      exact .enterReservedLoan hv (.inr (.inl rfl)) (ih hk)
  | enterActivatedResLoan hv _ ih => exact .enterActivatedResLoan hv (ih hk)
  | enterActivatedResBorrow hv _ ih => exact .enterActivatedResBorrow hv (ih hk)
  | cyclicResBorrow hv hP hallow hr _ ih =>
      exact .cyclicResBorrow hv hP (Or.inr (Or.inl rfl)) hr (ih hk)
  | cyclicMutLoan hv hread _ ih =>
      exact .cyclicMutLoan hv hread (ih hk)
  | enterVirtualBottom hv _ ih => exact .enterVirtualBottom hv (ih hk)
  | enterDeadMutBorrow hv _ ih => exact .enterDeadMutBorrow hv (ih hk)
  | enterDeadShrBorrow hv _ ih => exact .enterDeadShrBorrow hv (ih hk)
  | fieldTuple hv hlookup hP _ ih =>
      exact .fieldTuple hv hlookup hP (ih hk)
  | fieldAdt hv hlookup hP _ ih =>
      exact .fieldAdt hv hlookup hP (ih hk)
  | fieldVariants hv hlookup hP _ ih =>
      exact .fieldVariants hv hlookup hP (ih hk)

theorem PlaceEval.deref_to_immut {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : Projs} {β : Lifetime}
    (h : PlaceEval Γ Ω π v P (.deref β) v' π') :
    PlaceEval Γ Ω π v P .immut v' π' :=
  PlaceEval.deref_to_immut_aux rfl h

theorem Read.loans_subset {v : Value} {projs : PathElems} {r : Value}
    (h : Read v projs r) : ∀ ℓ ∈ r.loans, ℓ ∈ v.loans := by
  induction h with
  | ifThenElse he _ _ ih =>
      subst he
      exact ih
  | base _ he =>
      subst he
      exact fun _ hℓ => hℓ
  | var he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      exact ih ℓ hℓ
  | derefBox he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      exact ih ℓ hℓ
  | derefMutBorrow he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      simp only [Value.loans, List.mem_cons]
      exact Or.inr (ih ℓ hℓ)
  | pinnedMutBorrow he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      simp only [Value.loans, List.mem_cons]
      exact Or.inr (ih ℓ hℓ)
  | cyclicMutBorrow he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      simp only [Value.loans, List.mem_cons]
      exact Or.inr (ih ℓ hℓ)
  | virtualMutLoan he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      exact ih ℓ hℓ
  | fakeMutLoan he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      exact ih ℓ hℓ
  | activatedResLoan he0 _ _ ih | activatedResBorrow he0 _ _ ih =>
      subst he0
      exact ih
  | resLoan he0 _ _ ih | cyclicResLoan he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      simp only [Value.loans, List.mem_cons]
      exact Or.inr (ih ℓ hℓ)
  | bot he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      exact ih ℓ hℓ
  | deadMutBorrow he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      exact ih ℓ hℓ
  | deadShrBorrow he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      exact ih ℓ hℓ
  | shrLoan he0 _ _ ih =>
      subst he0
      intro ℓ hℓ
      simp only [Value.loans, List.mem_cons]
      exact Or.inr (ih ℓ hℓ)
  | fieldTuple he0 hlookup _ _ ih =>
      subst he0
      intro ℓ hℓ
      simp only [Value.loans]
      exact Values.loans_of_getElem?_eq_some hlookup (ih ℓ hℓ)
  | fieldAdt he0 hlookup _ _ ih =>
      subst he0
      intro ℓ hℓ
      simp only [Value.loans]
      exact Values.loans_of_getElem?_eq_some hlookup (ih ℓ hℓ)
  | fieldVariants he0 hlookup _ _ ih =>
      subst he0
      intro ℓ hℓ
      simp only [Value.loans]
      exact Values.loans_of_getElem?_eq_some hlookup (ih ℓ hℓ)

/-- The endpoint of a place evaluation started at a read reads the output. -/
theorem PlaceEval.read_endpoint
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω pre v P k out π) (hr : EnvRead Ω pre v) :
    EnvRead Ω π out := by
  induction hp with
  | ifThenElse hv hp ih =>
      exact ih (hr.append (.ifThenElse hv rfl (.base rfl rfl)))
  | enterReservedLoan hv hk hp ih =>
      exact ih (hr.append (.resLoan hv rfl (.base rfl rfl)))
  | enterActivatedResLoan hv hp ih =>
      exact ih (hr.append (.activatedResLoan hv rfl (.base rfl rfl)))
  | enterActivatedResBorrow hv hp ih =>
      exact ih (hr.append (.activatedResBorrow hv rfl (.base rfl rfl)))
  | cyclicResBorrow hv hP hk hl hp ih =>
      exact ih (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
  | base hP hv => cases hv; exact hr
  | derefBox hv hP hp ih =>
      exact ih (hr.append (Read.derefBox hv rfl (.base rfl rfl)))
  | derefMutBorrow hv hP hk hp ih | derefMutBorrowDerefCapa hv hP hk hle hp ih =>
      exact ih (hr.append (Read.derefMutBorrow hv rfl (.base rfl rfl)))
  | derefPinnedMutBorrow hv hP hk hp ih =>
      exact ih (hr.append (Read.pinnedMutBorrow hv rfl (.base rfl rfl)))
  | derefShrBorrow hv hl hk hp ih =>
      exact ih (hl.append (Read.shrLoan rfl rfl (.base rfl rfl)))
  | enterSharedLoan hv hk hp ih =>
      exact ih (hr.append (Read.shrLoan hv rfl (.base rfl rfl)))
  | enterVirtualMutLoan hv hk hp ih =>
      exact ih (hr.append (Read.virtualMutLoan hv rfl (.base rfl rfl)))
  | enterFakeMutLoan hv hp ih =>
      exact ih (hr.append (Read.fakeMutLoan hv rfl (.base rfl rfl)))
  | cyclicMutLoan hv hb hp ih =>
      exact ih (hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  | enterVirtualBottom hv hp ih =>
      exact ih (hr.append (Read.bot hv rfl (.base rfl rfl)))
  | enterDeadMutBorrow hv hp ih =>
      exact ih (hr.append (Read.deadMutBorrow hv rfl (.base rfl rfl)))
  | enterDeadShrBorrow hv hp ih =>
      exact ih (hr.append (Read.deadShrBorrow hv rfl (.base rfl rfl)))
  | fieldTuple hv hi hP hp ih =>
      exact ih (hr.append (Read.fieldTuple hv hi rfl (.base rfl rfl)))
  | fieldAdt hv hi hP hp ih =>
      exact ih (hr.append (Read.fieldAdt hv hi rfl (.base rfl rfl)))
  | fieldVariants hv hi hP hp ih =>
      exact ih (hr.append (Read.fieldVariants hv hi rfl (.base rfl rfl)))

/-- Place evaluations compose: a walk followed by a walk from its endpoint. -/
theorem PlaceEval.then {Γ : BC.LftCtx} {Ω : Env}
    {π π' π'' : Path} {v v' out : Value}
    {P Q : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (hnext : PlaceEval Γ Ω π' v' Q k out π'') :
    PlaceEval Γ Ω π v (P ++ Q) k out π'' := by
  induction h with
  | ifThenElse hv hi ih => exact .ifThenElse hv (ih hnext)
  | enterReservedLoan hv hk hi ih => exact .enterReservedLoan hv hk (ih hnext)
  | enterActivatedResLoan hv hi ih => exact .enterActivatedResLoan hv (ih hnext)
  | enterActivatedResBorrow hv hi ih => exact .enterActivatedResBorrow hv (ih hnext)
  | cyclicResBorrow hv hp hc hr hi ih =>
      exact .cyclicResBorrow hv (by rw [hp]; rfl) hc hr (ih hnext)
  | base hP hv =>
      subst hP
      subst hv
      simpa using hnext
  | derefBox hv hP _ ih =>
      exact .derefBox hv (by rw [hP]; rfl) (ih hnext)
  | derefMutBorrow hv hP hallow _ ih =>
      exact .derefMutBorrow hv (by rw [hP]; rfl)
        hallow (ih hnext)
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      exact .derefMutBorrowDerefCapa hv
        (by rw [hP]; rfl) hk hle (ih hnext)
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      exact .derefPinnedMutBorrow hv (by rw [hP]; rfl) hallow (ih hnext)
  | derefShrBorrow hv hloan hallow _ ih =>
      exact .derefShrBorrow hv hloan hallow (ih hnext)
  | enterSharedLoan hv hk _ ih =>
      exact .enterSharedLoan hv hk (ih hnext)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv hallow (ih hnext)
  | enterFakeMutLoan hv _ ih =>
      exact .enterFakeMutLoan hv (ih hnext)
  | cyclicMutLoan hv hborrow _ ih =>
      exact .cyclicMutLoan hv hborrow (ih hnext)
  | enterVirtualBottom hv _ ih =>
      exact .enterVirtualBottom hv (ih hnext)
  | enterDeadMutBorrow hv _ ih =>
      exact .enterDeadMutBorrow hv (ih hnext)
  | enterDeadShrBorrow hv _ ih =>
      exact .enterDeadShrBorrow hv (ih hnext)
  | fieldTuple hv hlookup hP _ ih =>
      exact .fieldTuple hv hlookup (by rw [hP]; rfl) (ih hnext)
  | fieldAdt hv hlookup hP _ ih =>
      exact .fieldAdt hv hlookup (by rw [hP]; rfl) (ih hnext)
  | fieldVariants hv hlookup hP _ ih =>
      exact .fieldVariants hv hlookup (by rw [hP]; rfl) (ih hnext)

end BorrowCheck.LLBCA

end
