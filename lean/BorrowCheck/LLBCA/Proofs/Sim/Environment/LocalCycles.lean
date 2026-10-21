module

public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Subtyping
public import BorrowCheck.LLBCA.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The exact value-local projection of both frozen environment cycle clauses. -/
def Value.ClosedCycles (v : Value) : Prop :=
  (∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
    Read v Q (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    ∃ (Q_b : PathElems) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (v_c : Value),
      Read v Q_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
      Q_b ++ [PathElem.cycle] <+: Q) ∧
  (∀ {Q : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
    Read v Q (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) →
    ∃ (Q_l : PathElems) (vis : Bool) (β_l : Lifetime) (τ_l : BC.Value)
      (τ_l_s : List BC.Value) (v_c : Value),
      Read v Q_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_l τ_l_s v_c) ∧
      Q_l ++ [PathElem.loan] <+: Q)

@[simp] def Value.notCycleOwner : Value → Prop
  | .cyclicMutBorrow .. | .cyclicResLoan .. => False
  | _ => True

@[simp] def Value.notCycleTarget : Value → Prop
  | .cyclicMutLoan .. | .cyclicResBorrow .. => False
  | _ => True

/-- Technical path certificate: no step crosses a retained cyclic owner's
    boundary. The CRL boundary is `.loan`, not `.cycle`. -/
@[simp] def Value.CycleFreePath (v : Value) : PathElems → Prop
  | [] => True
  | e :: P => v.notCycleOwner ∧ ∀ c, v.childAt e = some c → c.CycleFreePath P

theorem Value.ClosedCycles.of_children {v : Value}
    (hroot : v.notCycleTarget)
    (hc : ∀ e c, v.childAt e = some c → c.ClosedCycles) : v.ClosedCycles := by
  constructor
  · intro Q vis ℓ Α_c α f ts hr
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        rw [← he] at hroot
        exact hroot.elim
    | cons e Q =>
        obtain ⟨c, hchild, hr⟩ := Read.cons_iff.mp hr
        obtain ⟨P, β, p₀, p, cty₀, cty, inner, hb, hpre⟩ := (hc e c hchild).1 hr
        refine ⟨e :: P, β, p₀, p, cty₀, cty, inner,
          Read.cons_iff.mpr ⟨c, hchild, hb⟩, ?_⟩
        exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
  · intro Q ℓ Α_c β₀ β f₀ f p ts hr
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        rw [← he] at hroot
        exact hroot.elim
    | cons e Q =>
        obtain ⟨c, hchild, hr⟩ := Read.cons_iff.mp hr
        obtain ⟨P, vis, β_l, f_l, ts_l, inner, hl, hpre⟩ := (hc e c hchild).2 hr
        refine ⟨e :: P, vis, β_l, f_l, ts_l, inner,
          Read.cons_iff.mpr ⟨c, hchild, hl⟩, ?_⟩
        exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩

theorem Value.ClosedCycles.child {v c : Value} {e : PathElem}
    (h : v.ClosedCycles) (howner : v.notCycleOwner)
    (hc : v.childAt e = some c) : c.ClosedCycles := by
  constructor
  · intro Q vis ℓ Α_c α f ts hr
    obtain ⟨P, β, p₀, p, cty₀, cty, inner, hb, hpre⟩ :=
      h.1 (Read.cons_iff.mpr ⟨c, hc, hr⟩)
    cases P with
    | nil =>
        have he := hb.det (.base rfl rfl)
        rw [← he] at howner
        exact howner.elim
    | cons e' P =>
        obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp hpre
        obtain ⟨c', hc', hb⟩ := Read.cons_iff.mp hb
        have he : c' = c := Option.some.inj (hc'.symm.trans hc)
        subst c'
        exact ⟨P, β, p₀, p, cty₀, cty, inner, hb, htail⟩
  · intro Q ℓ Α_c β₀ β f₀ f p ts hr
    obtain ⟨P, vis, β_l, f_l, ts_l, inner, hl, hpre⟩ :=
      h.2 (Read.cons_iff.mpr ⟨c, hc, hr⟩)
    cases P with
    | nil =>
        have he := hl.det (.base rfl rfl)
        rw [← he] at howner
        exact howner.elim
    | cons e' P =>
        obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp hpre
        obtain ⟨c', hc', hl⟩ := Read.cons_iff.mp hl
        have he : c' = c := Option.some.inj (hc'.symm.trans hc)
        subst c'
        exact ⟨P, vis, β_l, f_l, ts_l, inner, hl, htail⟩

private theorem Value.ClosedCycles.cyclicMutLoan_elim {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {f : BC.Value} {ts : List BC.Value}
    (h : (Value.cyclicMutLoan vis ℓ Α_c α f ts).ClosedCycles) : False := by
  obtain ⟨P, β, p₀, p, c₀, c, inner, hr, hp⟩ := h.1 (.base rfl rfl)
  have hh := hp.length_le
  simp at hh

theorem Value.ClosedCycles.cyclicResBorrow_elim {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    (h : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).ClosedCycles) : False := by
  obtain ⟨P, vis, β_l, f_l, ts_l, inner, hr, hp⟩ := h.2 (.base rfl rfl)
  have hh := hp.length_le
  simp at hh

theorem Value.ClosedCycles.root_not_target {v : Value} (h : v.ClosedCycles) :
    v.notCycleTarget := by
  cases v with
  | ifThenElse => trivial
  | cyclicMutLoan => exact h.cyclicMutLoan_elim
  | cyclicResBorrow => exact h.cyclicResBorrow_elim
  | lit | var | tuple | box | mutLoan | mutBorrow | deadMutBorrow | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resLoan
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | adt | bot
  | fnPtr => trivial

private theorem Value.ClosedCycles.retag {v w : Value} (h : v.ClosedCycles)
    (hroot : w.notCycleTarget)
    (hchildren : ∀ e, v.childAt e = w.childAt e)
    (hmb : ∀ ℓ Α_c β p₀ p c₀ c inner, v = .cyclicMutBorrow ℓ Α_c β p₀ p c₀ c inner →
      ∃ β' p'₀ p' c'₀ c' inner', w = .cyclicMutBorrow ℓ Α_c β' p'₀ p' c'₀ c' inner')
    (hrl : ∀ vis ℓ Α_c β₀ β f ts inner, v = .cyclicResLoan vis ℓ Α_c β₀ β f ts inner →
      ∃ vis' β' f' ts' inner', w = .cyclicResLoan vis' ℓ Α_c β₀ β' f' ts' inner') :
    w.ClosedCycles := by
  have hreads : ∀ e P t, Read v (e :: P) t ↔ Read w (e :: P) t := by
    intro e P t
    simp only [Read.cons_iff, hchildren]
  constructor
  · intro Q vis ℓ Α_c α f ts hr
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        rw [← he] at hroot
        exact hroot.elim
    | cons e Q =>
        obtain ⟨P, β, p₀, p, c₀, c, inner, hb, hpre⟩ := h.1 ((hreads e Q _).mpr hr)
        cases P with
        | nil =>
            have he := hb.det (.base rfl rfl)
            obtain ⟨β', p'₀, p', c'₀, c', inner', hw⟩ := hmb ℓ Α_c β p₀ p c₀ c inner he.symm
            exact ⟨[], β', p'₀, p', c'₀, c', inner', .base rfl hw.symm, hpre⟩
        | cons e' P =>
            exact ⟨e' :: P, β, p₀, p, c₀, c, inner, (hreads e' P _).mp hb, hpre⟩
  · intro Q ℓ Α_c β₀ β f₀ f p ts hr
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        rw [← he] at hroot
        exact hroot.elim
    | cons e Q =>
        obtain ⟨P, vis, β_l, f_l, ts_l, inner, hl, hpre⟩ := h.2 ((hreads e Q _).mpr hr)
        cases P with
        | nil =>
            have he := hl.det (.base rfl rfl)
            obtain ⟨vis', β', f', ts', inner', hw⟩ :=
              hrl vis ℓ Α_c β₀ β_l f_l ts_l inner he.symm
            exact ⟨[], vis', β', f', ts', inner', .base rfl hw.symm, hpre⟩
        | cons e' P =>
            exact ⟨e' :: P, vis, β_l, f_l, ts_l, inner, (hreads e' P _).mp hl, hpre⟩

theorem Value.ClosedCycles.of_noCyclicMutLoan {v : Value}
    (hml : ∀ {Q vis ℓ Α_c α f ts}, ¬ Read v Q (.cyclicMutLoan vis ℓ Α_c α f ts))
    (hrb : ∀ {Q ℓ Α_c β₀ β f₀ f p ts}, ¬ Read v Q (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)) :
    v.ClosedCycles :=
  ⟨fun hr => (hml hr).elim, fun hr => (hrb hr).elim⟩

theorem Value.ClosedCycles.lit {q : Option (SymbolId × Bool)} {lv : Literal} :
    (Value.lit q lv).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.symbolic {s : SymbolId} {lv : Literal} :
    (Value.lit (some (s, true)) lv).ClosedCycles :=
  .lit

theorem Value.ClosedCycles.ifThenElse {s : SymbolId} {b : Bool} {v : Value}
    {τ_i_0 τ : BC.Value} (h : v.ClosedCycles) :
    (Value.ifThenElse s b v τ_i_0 τ).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | ifThenElse =>
      simp only [Value.childAt, Option.some.injEq] at hc
      exact hc ▸ h
  | var | deref | loan | cycle | bot | field i => simp [Value.childAt] at hc

theorem Value.ClosedCycles.box {v : Value} (h : v.ClosedCycles) : (Value.box v).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | deref => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
  | var | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.unbox {v : Value} (h : (Value.box v).ClosedCycles) :
    v.ClosedCycles := h.child (e := .deref) trivial rfl

theorem Value.ClosedCycles.mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {p₀ p : BC.Value} {v : Value} (h : v.ClosedCycles) :
    (Value.mutBorrow ℓ α₀ α p₀ p v).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | deref => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
  | var | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.shrLoan {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v : Value} (h : v.ClosedCycles) : (Value.shrLoan vis ℓ α v).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
  | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.mutLoan {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {f : BC.Value} {ts : List BC.Value} : (Value.mutLoan vis ℓ α₀ α f ts).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.shrBorrow {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ : BC.Value} {α : Option Lifetime} :
    (Value.shrBorrow ℓ α₀ τ₀ α τ).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

private theorem Value.ClosedCycles.var {name : String} {v : Value}
    (h : v.ClosedCycles) : (Value.var name v).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | var => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
  | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.bot {v? : Option Value} {τ : BC.Value}
    (h : ∀ v, v? = some v → v.ClosedCycles) : (Value.bot v? τ).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases v? with
  | none => cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc
  | some v =>
      cases e with
      | bot =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact hc ▸ h v rfl
      | var | deref | loan | cycle | field i | ifThenElse => simp [Value.childAt] at hc

private theorem Value.ClosedCycles.deadMutBorrow {α : Option Lifetime} {p₀ p c₀ c : BC.Value} :
    (Value.deadMutBorrow α p₀ p c₀ c).ClosedCycles := by
  refine .of_children trivial ?_
  intro e w hc
  cases e with
  | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

private theorem Value.ClosedCycles.deadShrBorrow {α : Option Lifetime} {τ₀ τ : BC.Value} :
    (Value.deadShrBorrow α τ₀ τ).ClosedCycles := by
  refine .of_children trivial ?_
  intro e w hc
  cases e with
  | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

private theorem Value.ClosedCycles.fnPtr {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} :
    (Value.fnPtr f τs τ_fn τ_fn_0).ClosedCycles := by
  refine .of_children trivial ?_
  intro e w hc
  cases e with
  | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

private theorem Value.ClosedCycles.virtualMutLoan {α₀ α : Lifetime} {v : Value}
    {f : BC.Value} {ts : List BC.Value} (h : v.ClosedCycles) :
    (Value.virtualMutLoan α₀ α v f ts).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
  | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

private theorem Value.ClosedCycles.fakeMutLoan {α : Option Lifetime} {v : Value}
    (h : v.ClosedCycles) : (Value.fakeMutLoan α v).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
  | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.resLoan {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {v : Value}
    (h : v.ClosedCycles) : (Value.resLoan res ℓ α₀ α p v vis β₀ β f ts).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
  | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.resBorrow {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value} :
    (Value.resBorrow res ℓ α₀ α p ts β₀ β f₀ f).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.activatedResLoan {α β : Option Lifetime}
    {p c f : BC.Value} {v : Value} (h : v.ClosedCycles) :
    (Value.activatedResLoan α p c β f v).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
  | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.activatedResBorrow {α β : Option Lifetime}
    {p f : BC.Value} {v : Value} (h : v.ClosedCycles) :
    (Value.activatedResBorrow α p β f v).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | loan => simp only [Value.childAt, Option.some.injEq] at hc; exact hc ▸ h
  | var | deref | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.tuple {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].ClosedCycles) : (Value.tuple vs).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | field i =>
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hc
      exact he ▸ h i hi
  | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

theorem Value.ClosedCycles.adt {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {ts : List BC.Value} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].ClosedCycles) :
    (Value.adt T n cons αs ts vs).ClosedCycles := by
  refine .of_children trivial ?_
  intro e c hc
  cases e with
  | field i =>
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hc
      exact he ▸ h i hi
  | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

private theorem Value.ClosedCycles.cyclicMutBorrow_congr {ℓ : LoanId}
    {α β : Option Lifetime} {p₀ p c₀ c p'₀ p' c'₀ c' : BC.Value} {v : Value}
    (h : (Value.cyclicMutBorrow ℓ Α_c α p₀ p c₀ c v).ClosedCycles) :
    (Value.cyclicMutBorrow ℓ Α_c β p'₀ p' c'₀ c' v).ClosedCycles := by
  apply h.retag (w := .cyclicMutBorrow ℓ Α_c β p'₀ p' c'₀ c' v) trivial
  · intro e
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  · intro ℓ₀ _ β₀ p₀ p₁ c₀ c₁ inner he
    cases he
    exact ⟨β, p'₀, p', c'₀, c', v, rfl⟩
  · intros
    contradiction

private theorem Value.ClosedCycles.cyclicResLoan_congr {ℓ : LoanId} {β₀ β β' : Lifetime}
    {vis vis' : Bool} {f f' : BC.Value} {ts ts' : List BC.Value} {v : Value}
    (h : (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts v).ClosedCycles) :
    (Value.cyclicResLoan vis' ℓ Α_c β₀ β' f' ts' v).ClosedCycles := by
  apply h.retag (w := .cyclicResLoan vis' ℓ Α_c β₀ β' f' ts' v) trivial
  · intro e
    cases e with
    | var | deref | loan | cycle | bot | field i | ifThenElse => rfl
  · intros
    contradiction
  · intro vis₀ ℓ₀ _ β₀' β_l f_l ts_l inner he
    cases he
    exact ⟨vis', β', f', ts', v, rfl⟩

theorem Value.ClosedCycles.read_without_cycle {v w : Value} {P : PathElems}
    (h : v.ClosedCycles) (hr : Read v P w) (hsafe : v.CycleFreePath P) :
    w.ClosedCycles := by
  induction P generalizing v with
  | nil =>
      have he := hr.det (.base rfl rfl)
      exact he ▸ h
  | cons e P ih =>
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp hr
      exact ih (h.child hsafe.1 hc) hr (hsafe.2 c hc)

theorem Read.no_cycle_of_safe {v w : Value} {P : PathElems}
    (hr : Read v P w) (hsafe : v.CycleFreePath P) : PathElem.cycle ∉ P := by
  induction hr with
  | base hp hv => subst hp; simp
  | var hv hp hi ih | derefBox hv hp hi ih | derefMutBorrow hv hp hi ih
  | virtualMutLoan hv hp hi ih | fakeMutLoan hv hp hi ih | resLoan hv hp hi ih
  | activatedResLoan hv hp hi ih | activatedResBorrow hv hp hi ih
  | shrLoan hv hp hi ih | bot hv hp hi ih | ifThenElse hv hp hi ih =>
      subst hv; subst hp
      simpa using ih (hsafe.2 _ rfl)
  | cyclicMutBorrow hv hp hi ih | cyclicResLoan hv hp hi ih =>
      subst hv; subst hp
      exact hsafe.1.elim
  | fieldTuple hv hg hp hi ih | fieldAdt hv hg hp hi ih =>
      subst hv; subst hp
      simpa using ih (hsafe.2 _ hg)

private theorem append_path_nil (π : Path) : π ++ ([] : PathElems) = π := by
  cases π with
  | mk i P =>
      change (⟨i, P ++ []⟩ : Path) = ⟨i, P⟩
      rw [List.append_nil]

private theorem append_path_assoc (π : Path) (P Q : PathElems) :
    (π ++ P) ++ Q = π ++ (P ++ Q) := by
  cases π with
  | mk i R =>
      change (⟨i, (R ++ P) ++ Q⟩ : Path) = ⟨i, R ++ (P ++ Q)⟩
      rw [List.append_assoc]

private theorem lift_local_path {v c out : Value} {π π' : Path} {e : PathElem}
    (howner : v.notCycleOwner) (hc : v.childAt e = some c)
    (hi : ∃ Q, π' = (π ++ [e]) ++ Q ∧ Read c Q out ∧ c.CycleFreePath Q ∧ out.ClosedCycles) :
    ∃ Q, π' = π ++ Q ∧ Read v Q out ∧ v.CycleFreePath Q ∧ out.ClosedCycles := by
  obtain ⟨Q, hπ, hr, hs, ho⟩ := hi
  refine ⟨e :: Q, ?_, Read.cons_iff.mpr ⟨c, hc, hr⟩, ⟨howner, ?_⟩, ho⟩
  · simpa only [append_path_assoc, List.singleton_append] using hπ
  · intro c' hc'
    have he : c = c' := Option.some.inj (hc.symm.trans hc')
    exact he ▸ hs

/-- Restricted operational access cannot cross either cyclic owner boundary.
    At a closed local source, both possible cyclic environment-jump endpoints
    are impossible; shared jumps are excluded by the actual capability. -/
theorem PlaceEval.local_cycles {Γ : BC.LftCtx} {Ω : Env} {π π' : Path}
    {v out : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π v P k out π') (hclosed : v.ClosedCycles)
    (hk : k ≠ .immut ∧ ∀ α, k ≠ .deref α) :
    ∃ Q, π' = π ++ Q ∧ Read v Q out ∧ v.CycleFreePath Q ∧ out.ClosedCycles := by
  induction hp with
  | base hP hv =>
      subst hv
      exact ⟨[], (append_path_nil _).symm, .base rfl rfl, trivial, hclosed⟩
  | ifThenElse hv hi ih =>
      subst hv
      apply lift_local_path (e := .ifThenElse)
      · trivial
      · rfl
      · exact ih (hclosed.child (e := .ifThenElse) trivial rfl) hk
  | derefBox hv hP hi ih | derefMutBorrow hv hP hcap hi ih =>
      subst hv
      apply lift_local_path (e := .deref)
      · trivial
      · rfl
      · exact ih (hclosed.child (e := .deref) trivial rfl) hk
  | derefMutBorrowDerefCapa hv hP hcap hle hi ih =>
      exact (hk.2 _ hcap).elim
  | derefShrBorrow hv hr hcap hi ih =>
      rcases hcap with he | ⟨α, he, hle⟩
      · exact (hk.1 he).elim
      · exact (hk.2 α he).elim
  | enterVirtualMutLoan hv hcap hi ih =>
      rcases hcap with he | ⟨α, he⟩
      · exact (hk.1 he).elim
      · exact (hk.2 α he).elim
  | enterSharedLoan hv hcap hi ih | enterFakeMutLoan hv hi ih
  | enterReservedLoan hv hcap hi ih | enterActivatedResLoan hv hi ih
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      apply lift_local_path (e := .loan)
      · trivial
      · rfl
      · exact ih (hclosed.child (e := .loan) trivial rfl) hk
  | cyclicMutLoan hv hr hi ih | cyclicResBorrow hv hP hcap hr hi ih =>
      subst hv
      exact hclosed.root_not_target.elim
  | enterVirtualBottom hv hi ih =>
      subst hv
      apply lift_local_path (e := .bot)
      · trivial
      · rfl
      · exact ih (hclosed.child (e := .bot) trivial rfl) hk
  | fieldTuple hv hg hP hi ih | fieldAdt hv hg hP hi ih =>
      subst hv
      apply lift_local_path (e := .field _)
      · trivial
      · exact hg
      · exact ih (hclosed.child (e := .field _) trivial hg) hk

theorem Value.ClosedCycles.write {w nv out : Value} {P : PathElems}
    (h : w.ClosedCycles) (hn : nv.ClosedCycles) (hw : Write w P nv out)
    (hsafe : w.CycleFreePath P) : out.ClosedCycles := by
  induction hw with
  | base hp ho => subst ho; exact hn
  | ifThenElse hv hp ho hw ih =>
      subst_vars
      exact .ifThenElse (ih (h.child (e := .ifThenElse) trivial rfl) hn (hsafe.2 _ rfl))
  | var hv hp ho hw ih =>
      subst_vars
      exact .var (ih (h.child (e := .var) trivial rfl) hn (hsafe.2 _ rfl))
  | derefBox hv hp ho hw ih =>
      subst_vars
      exact .box (ih (h.child (e := .deref) trivial rfl) hn (hsafe.2 _ rfl))
  | derefMutBorrow hv hp ho hw ih =>
      subst_vars
      exact .mutBorrow (ih (h.child (e := .deref) trivial rfl) hn (hsafe.2 _ rfl))
  | cyclicMutBorrow hv hp ho hw ih =>
      subst_vars
      exact hsafe.1.elim
  | virtualMutLoan hv hp ho hw ih =>
      subst_vars
      exact .virtualMutLoan (ih (h.child (e := .loan) trivial rfl) hn (hsafe.2 _ rfl))
  | fakeMutLoan hv hp ho hw ih =>
      subst_vars
      exact .fakeMutLoan (ih (h.child (e := .loan) trivial rfl) hn (hsafe.2 _ rfl))
  | resLoan hv hp ho hw ih =>
      subst_vars
      exact .resLoan (ih (h.child (e := .loan) trivial rfl) hn (hsafe.2 _ rfl))
  | activatedResLoan hv hp ho hw ih =>
      subst_vars
      exact .activatedResLoan (ih (h.child (e := .loan) trivial rfl) hn (hsafe.2 _ rfl))
  | activatedResBorrow hv hp ho hw ih =>
      subst_vars
      exact .activatedResBorrow (ih (h.child (e := .loan) trivial rfl) hn (hsafe.2 _ rfl))
  | cyclicResLoan hv hp ho hw ih =>
      subst_vars
      exact hsafe.1.elim
  | shrLoan hv hp ho hw ih =>
      subst_vars
      exact .shrLoan (ih (h.child (e := .loan) trivial rfl) hn (hsafe.2 _ rfl))
  | bot hv hp ho hw ih =>
      subst_vars
      apply Value.ClosedCycles.bot
      intro c hc
      cases hc
      exact ih (h.child (e := .bot) trivial rfl) hn (hsafe.2 _ rfl)
  | @fieldTuple w nv out inner inner' vs i P Q hv hg hp ho hw ih =>
      subst_vars
      have hc : (Value.tuple vs).childAt (.field i) = some inner := hg
      have hi := ih (h.child trivial hc) hn (hsafe.2 _ hc)
      apply Value.ClosedCycles.tuple
      intro j hj
      simp only [List.length_set] at hj
      by_cases he : j = i
      · subst j
        simpa only [List.getElem_set_self] using hi
      · simp only [List.getElem_set, if_neg (Ne.symm he)]
        exact h.child (e := .field j) trivial (List.getElem?_eq_getElem hj)
  | @fieldAdt w nv out inner inner' T n cons αs ts vs i P Q hv hg hp ho hw ih =>
      subst_vars
      have hc : (Value.adt T n cons αs ts vs).childAt (.field i) = some inner := hg
      have hi := ih (h.child trivial hc) hn (hsafe.2 _ hc)
      apply Value.ClosedCycles.adt
      intro j hj
      simp only [List.length_set] at hj
      by_cases he : j = i
      · subst j
        simpa only [List.getElem_set_self] using hi
      · simp only [List.getElem_set, if_neg (Ne.symm he)]
        exact h.child (e := .field j) trivial (List.getElem?_eq_getElem hj)

/-! ### Cycle closure relative to enclosing cyclic mutable borrows

The retained content of a cyclic mutable borrow `ℓ` is not `Value.ClosedCycles` on its own:
its cyclic mutable loan `ℓ` is matched by the enclosing borrow. `Value.ClosedCyclesExcept L`
exempts the cyclic mutable loans `(ℓ, Α_c)` satisfying `L`, the pairs of the enclosing cyclic
mutable borrows. It is what `Subtype` preserves once `Subtype-CyclicMutableBorrow` rewrites the
content (RC-12 item 7). -/

/-- `Value.ClosedCycles` up to the cyclic mutable loans satisfying `L`. -/
def Value.ClosedCyclesExcept (L : LoanId → BC.LftSet → Prop) (v : Value) : Prop :=
  (∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
    Read v Q (.cyclicMutLoan vis ℓ Α_c α τ_f τs) → ¬ L ℓ Α_c →
    ∃ (Q_b : PathElems) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) (v_c : Value),
      Read v Q_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
      Q_b ++ [PathElem.cycle] <+: Q) ∧
  (∀ {Q : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
    Read v Q (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) →
    ∃ (Q_l : PathElems) (vis : Bool) (β_l : Lifetime) (τ_l : BC.Value)
      (τ_l_s : List BC.Value) (v_c : Value),
      Read v Q_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_l τ_l_s v_c) ∧
      Q_l ++ [PathElem.loan] <+: Q)

theorem Value.ClosedCycles.except {v : Value} (h : v.ClosedCycles)
    (L : LoanId → BC.LftSet → Prop) : v.ClosedCyclesExcept L :=
  ⟨fun hr _ => h.1 hr, h.2⟩

theorem Value.ClosedCyclesExcept.closed {v : Value}
    (h : v.ClosedCyclesExcept (fun _ _ => False)) : v.ClosedCycles :=
  ⟨fun hr => h.1 hr not_false, h.2⟩

theorem Value.ClosedCyclesExcept.of_children {L : LoanId → BC.LftSet → Prop} {v : Value}
    (hroot : v.notCycleTarget)
    (hc : ∀ e c, v.childAt e = some c → c.ClosedCyclesExcept L) : v.ClosedCyclesExcept L := by
  constructor
  · intro Q vis ℓ Α_c α f ts hr hℓ
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        rw [← he] at hroot
        exact hroot.elim
    | cons e Q =>
        obtain ⟨c, hchild, hr⟩ := Read.cons_iff.mp hr
        obtain ⟨P, β, p₀, p, cty₀, cty, inner, hb, hpre⟩ := (hc e c hchild).1 hr hℓ
        refine ⟨e :: P, β, p₀, p, cty₀, cty, inner,
          Read.cons_iff.mpr ⟨c, hchild, hb⟩, ?_⟩
        exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
  · intro Q ℓ Α_c β₀ β f₀ f p ts hr
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        rw [← he] at hroot
        exact hroot.elim
    | cons e Q =>
        obtain ⟨c, hchild, hr⟩ := Read.cons_iff.mp hr
        obtain ⟨P, vis, β_l, f_l, ts_l, inner, hl, hpre⟩ := (hc e c hchild).2 hr
        refine ⟨e :: P, vis, β_l, f_l, ts_l, inner,
          Read.cons_iff.mpr ⟨c, hchild, hl⟩, ?_⟩
        exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩

theorem Value.ClosedCyclesExcept.child {L : LoanId → BC.LftSet → Prop} {v c : Value}
    {e : PathElem} (h : v.ClosedCyclesExcept L) (howner : v.notCycleOwner)
    (hc : v.childAt e = some c) : c.ClosedCyclesExcept L := by
  constructor
  · intro Q vis ℓ Α_c α f ts hr hℓ
    obtain ⟨P, β, p₀, p, cty₀, cty, inner, hb, hpre⟩ :=
      h.1 (Read.cons_iff.mpr ⟨c, hc, hr⟩) hℓ
    cases P with
    | nil =>
        have he := hb.det (.base rfl rfl)
        rw [← he] at howner
        exact howner.elim
    | cons e' P =>
        obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp hpre
        obtain ⟨c', hc', hb⟩ := Read.cons_iff.mp hb
        have he : c' = c := Option.some.inj (hc'.symm.trans hc)
        subst c'
        exact ⟨P, β, p₀, p, cty₀, cty, inner, hb, htail⟩
  · intro Q ℓ Α_c β₀ β f₀ f p ts hr
    obtain ⟨P, vis, β_l, f_l, ts_l, inner, hl, hpre⟩ :=
      h.2 (Read.cons_iff.mpr ⟨c, hc, hr⟩)
    cases P with
    | nil =>
        have he := hl.det (.base rfl rfl)
        rw [← he] at howner
        exact howner.elim
    | cons e' P =>
        obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp hpre
        obtain ⟨c', hc', hl⟩ := Read.cons_iff.mp hl
        have he : c' = c := Option.some.inj (hc'.symm.trans hc)
        subst c'
        exact ⟨P, vis, β_l, f_l, ts_l, inner, hl, htail⟩

/-- A wrapper whose only child is `c`. -/
theorem Value.ClosedCyclesExcept.of_only_child {L : LoanId → BC.LftSet → Prop} {w c : Value}
    (hroot : w.notCycleTarget) (honly : ∀ {e c'}, w.childAt e = some c' → c' = c)
    (h : c.ClosedCyclesExcept L) : w.ClosedCyclesExcept L :=
  .of_children hroot fun _ _ hc => honly hc ▸ h

/-- The content of a cyclic mutable borrow `ℓ` is closed up to its pair. -/
theorem Value.ClosedCyclesExcept.cyclicMutBorrow_content {L : LoanId → BC.LftSet → Prop}
    {ℓ : LoanId} {α : Option Lifetime} {p₀ p c₀ c : BC.Value} {v : Value}
    (h : (Value.cyclicMutBorrow ℓ Α_c α p₀ p c₀ c v).ClosedCyclesExcept L) :
    v.ClosedCyclesExcept (fun ℓ' Α' => (ℓ' = ℓ ∧ Α' = Α_c) ∨ L ℓ' Α') := by
  constructor
  · intro Q vis ℓ' Α' α' f ts hr hℓ'
    obtain ⟨P, β, q₀, q, d₀, d, inner, hb, hpre⟩ :=
      h.1 (Read.cyclicMutBorrow rfl rfl hr) (fun hL => hℓ' (Or.inr hL))
    cases P with
    | nil =>
        have he := hb.det (.base rfl rfl)
        obtain ⟨rfl, rfl, -⟩ := Value.cyclicMutBorrow.inj he
        exact (hℓ' (Or.inl ⟨rfl, rfl⟩)).elim
    | cons e P =>
        obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp hpre
        obtain ⟨c', hc', hb⟩ := Read.cons_iff.mp hb
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst c'
        exact ⟨P, β, q₀, q, d₀, d, inner, hb, htail⟩
  · intro Q ℓ' Α' β₀ β f₀ f q ts hr
    obtain ⟨P, vis, β_l, f_l, ts_l, inner, hl, hpre⟩ :=
      h.2 (Read.cyclicMutBorrow rfl rfl hr)
    cases P with
    | nil =>
        have he := hl.det (.base rfl rfl)
        cases he
    | cons e P =>
        obtain ⟨rfl, htail⟩ := List.cons_prefix_cons.mp hpre
        obtain ⟨c', hc', hl⟩ := Read.cons_iff.mp hl
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst c'
        exact ⟨P, vis, β_l, f_l, ts_l, inner, hl, htail⟩

/-- A cyclic mutable borrow `ℓ` is closed if its content is closed up to its pair. -/
theorem Value.ClosedCyclesExcept.cyclicMutBorrow_of_content {L : LoanId → BC.LftSet → Prop}
    {ℓ : LoanId} {α : Option Lifetime} {p₀ p c₀ c : BC.Value} {v : Value}
    (h : v.ClosedCyclesExcept (fun ℓ' Α' => (ℓ' = ℓ ∧ Α' = Α_c) ∨ L ℓ' Α')) :
    (Value.cyclicMutBorrow ℓ Α_c α p₀ p c₀ c v).ClosedCyclesExcept L := by
  constructor
  · intro Q vis ℓ' Α' α' f ts hr hℓ'
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        cases he
    | cons e Q =>
        obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp hr
        cases e with
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hc'
            subst c'
            by_cases hpair : ℓ' = ℓ ∧ Α' = Α_c
            · obtain ⟨rfl, rfl⟩ := hpair
              exact ⟨[], α, p₀, p, c₀, c, v, .base rfl rfl, by simp⟩
            · obtain ⟨P, β, q₀, q, d₀, d, inner, hb, hpre⟩ :=
                h.1 hr (fun hL => hL.elim hpair hℓ')
              exact ⟨.cycle :: P, β, q₀, q, d₀, d, inner, Read.cyclicMutBorrow rfl rfl hb,
                List.cons_prefix_cons.mpr ⟨rfl, hpre⟩⟩
        | var | deref | loan | bot | field i | ifThenElse => simp [Value.childAt] at hc'
  · intro Q ℓ' Α' β₀ β f₀ f q ts hr
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        cases he
    | cons e Q =>
        obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp hr
        cases e with
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hc'
            subst c'
            obtain ⟨P, vis, β_l, f_l, ts_l, inner, hl, hpre⟩ := h.2 hr
            exact ⟨.cycle :: P, vis, β_l, f_l, ts_l, inner, Read.cyclicMutBorrow rfl rfl hl,
              List.cons_prefix_cons.mpr ⟨rfl, hpre⟩⟩
        | var | deref | loan | bot | field i | ifThenElse => simp [Value.childAt] at hc'

/-- A cyclic mutable loan is closed exactly up to its own pair. -/
theorem Value.ClosedCyclesExcept.cyclicMutLoan_pair {L : LoanId → BC.LftSet → Prop}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {f : BC.Value} {ts : List BC.Value}
    (h : (Value.cyclicMutLoan vis ℓ Α_c α f ts).ClosedCyclesExcept L) : L ℓ Α_c := by
  by_contra hL
  obtain ⟨P, β, p₀, p, c₀, c, inner, hr, hp⟩ := h.1 (.base rfl rfl) hL
  have hh := hp.length_le
  simp at hh

theorem Value.ClosedCyclesExcept.cyclicMutLoan {L : LoanId → BC.LftSet → Prop}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {f : BC.Value} {ts : List BC.Value}
    (hL : L ℓ Α_c) : (Value.cyclicMutLoan vis ℓ Α_c α f ts).ClosedCyclesExcept L := by
  constructor
  · intro Q vis' ℓ' Α' α' f' ts' hr hℓ'
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        obtain ⟨-, rfl, rfl, -⟩ := Value.cyclicMutLoan.inj he
        exact (hℓ' hL).elim
    | cons e Q =>
        obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc'
  · intro Q ℓ' Α' β₀ β f₀ f' p ts' hr
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        cases he
    | cons e Q =>
        obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hr
        cases e with
        | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at hc'

private theorem Value.ClosedCyclesExcept.cyclicResBorrow_elim
    {L : LoanId → BC.LftSet → Prop} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    (h : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).ClosedCyclesExcept L) : False := by
  obtain ⟨P, vis, β_l, f_l, ts_l, inner, hr, hp⟩ := h.2 (.base rfl rfl)
  have hh := hp.length_le
  simp at hh

private theorem Value.ClosedCyclesExcept.cyclicResLoan_congr
    {L : LoanId → BC.LftSet → Prop} {ℓ : LoanId} {β₀ β β' : Lifetime}
    {vis vis' : Bool} {f f' : BC.Value} {ts ts' : List BC.Value} {v : Value}
    (h : (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts v).ClosedCyclesExcept L) :
    (Value.cyclicResLoan vis' ℓ Α_c β₀ β' f' ts' v).ClosedCyclesExcept L := by
  have hreads : ∀ P t, Read (.cyclicResLoan vis ℓ Α_c β₀ β f ts v) (.loan :: P) t ↔
      Read (.cyclicResLoan vis' ℓ Α_c β₀ β' f' ts' v) (.loan :: P) t := by
    intro P t
    simp only [Read.cons_iff, Value.childAt]
  constructor
  · intro Q vis₁ ℓ₁ Α₁ α₁ f₁ ts₁ hr hℓ
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        cases he
    | cons e Q =>
        cases e with
        | loan =>
            obtain ⟨P, β₂, p₀, p, c₀, c, inner, hb, hpre⟩ := h.1 ((hreads Q _).mpr hr) hℓ
            cases P with
            | nil =>
                have he := hb.det (.base rfl rfl)
                cases he
            | cons e' P =>
                obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hpre
                exact ⟨.loan :: P, β₂, p₀, p, c₀, c, inner, (hreads P _).mp hb, hpre⟩
        | var | deref | cycle | bot | field i | ifThenElse =>
            obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hr
            simp [Value.childAt] at hc'
  · intro Q ℓ₁ Α₁ β₁ γ f₁ f₂ p ts₁ hr
    cases Q with
    | nil =>
        have he := hr.det (.base rfl rfl)
        cases he
    | cons e Q =>
        cases e with
        | loan =>
            obtain ⟨P, vis₂, β_l, f_l, ts_l, inner, hl, hpre⟩ := h.2 ((hreads Q _).mpr hr)
            cases P with
            | nil =>
                have he := hl.det (.base rfl rfl)
                obtain ⟨-, rfl, rfl, rfl, -⟩ := Value.cyclicResLoan.inj he
                exact ⟨[], vis', β', f', ts', v, .base rfl rfl, hpre⟩
            | cons e' P =>
                obtain ⟨rfl, -⟩ := List.cons_prefix_cons.mp hpre
                exact ⟨.loan :: P, vis₂, β_l, f_l, ts_l, inner, (hreads P _).mp hl, hpre⟩
        | var | deref | cycle | bot | field i | ifThenElse =>
            obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hr
            simp [Value.childAt] at hc'

/-- Both local ownership clauses survive every annotated subtype rule, relative to the pairs of
    the enclosing cyclic mutable borrows: `Subtype-CyclicMutableBorrow` rewrites the content
    (RC-12 item 7), which is closed up to its own pair. -/
theorem Subtype.closedCyclesExcept {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (hsub : Subtype D Δ Γ Α Λ v v') :
    ∀ L, v.ClosedCyclesExcept L → v'.ClosedCyclesExcept L := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Γ _ _ source target _ =>
      ∀ L, source.ClosedCyclesExcept L → target.ClosedCyclesExcept L)
    (motive_2 := fun Γ _ _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Γ Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ L h
    exact ih₁ L (ih₀ L h)
  case literalValue | symbolicElim =>
    intros
    subst_vars
    exact (Value.ClosedCycles.lit).except _
  case symbolicSubtype =>
    intros
    subst_vars
    exact (Value.ClosedCycles.lit).except _
  case ifThenElse =>
    intros
    subst_vars
    rename_i ih L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind)
      (ih L (h.child (e := .ifThenElse) trivial rfl))
  case mutBorrow =>
    intros
    subst_vars
    rename_i ih L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind)
      (ih L (h.child (e := .deref) trivial rfl))
  case deadMutBorrow =>
    intros
    subst_vars
    exact (Value.ClosedCycles.deadMutBorrow).except _
  case cyclicMutBorrow =>
    intros
    subst_vars
    rename_i ih L h
    exact .cyclicMutBorrow_of_content (ih _ h.cyclicMutBorrow_content)
  case shrBorrow =>
    intros
    subst_vars
    exact (Value.ClosedCycles.shrBorrow).except _
  case deadShrBorrow =>
    intros
    subst_vars
    exact (Value.ClosedCycles.deadShrBorrow).except _
  case fnPtr =>
    intros
    subst_vars
    exact (Value.ClosedCycles.fnPtr).except _
  case mutLoan =>
    intros
    subst_vars
    exact (Value.ClosedCycles.mutLoan).except _
  case cyclicMutLoan =>
    intros
    subst_vars
    rename_i L h
    exact .cyclicMutLoan h.cyclicMutLoan_pair
  case resLoan =>
    intros
    subst_vars
    rename_i ih ihf L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind)
      (ih L (h.child (e := .loan) trivial rfl))
  case resBorrow =>
    intros
    subst_vars
    exact (Value.ClosedCycles.resBorrow).except _
  case cyclicResLoan =>
    intros
    subst_vars
    rename_i L h
    exact h.cyclicResLoan_congr
  case cyclicResBorrow =>
    intros
    subst_vars
    rename_i L h
    exact h.cyclicResBorrow_elim.elim
  case activatedResLoan =>
    intros
    subst_vars
    rename_i ih L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind)
      (ih L (h.child (e := .loan) trivial rfl))
  case activatedResBorrow =>
    intros
    subst_vars
    rename_i ih L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind)
      (ih L (h.child (e := .loan) trivial rfl))
  case activatedResLoanLeft =>
    intros
    subst_vars
    rename_i ih L h
    exact ih L (h.child (e := .loan) trivial rfl)
  case activatedResBorrowLeft =>
    intros
    subst_vars
    rename_i ih L h
    exact ih L (h.child (e := .loan) trivial rfl)
  case activatedResLoanRight =>
    intros
    subst_vars
    rename_i L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind) h
  case activatedResBorrowRight =>
    intros
    subst_vars
    rename_i L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind) h
  case virtualMutLoan =>
    intros
    subst_vars
    rename_i ih ihf L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind)
      (ih L (h.child (e := .loan) trivial rfl))
  case fakeMutLoan =>
    intros
    subst_vars
    rename_i ih L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind)
      (ih L (h.child (e := .loan) trivial rfl))
  case virtualMutLoanDeadLeft =>
    intro Γ Α Λ source target inner α₀ α f ts vs hv hd hlen hfirst hlast hs ht ih L h
    subst source
    have hc := h.child (e := .loan) trivial rfl
    have hchain : ∀ i (hi : i < vs.length), vs[i].ClosedCyclesExcept L := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact hc
      | succ i ihi => intro hi; exact ih i (by omega) L (ihi (by omega))
    have htarget := hchain (f :: ts).length (by omega)
    rwa [hlast] at htarget
  case fakeMutLoanDeadLeft =>
    intros
    subst_vars
    rename_i ih L h
    exact ih L (h.child (e := .loan) trivial rfl)
  case shrLoan =>
    intros
    subst_vars
    rename_i ih L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind)
      (ih L (h.child (e := .loan) trivial rfl))
  case shrLoanDeadLeft =>
    intros
    subst_vars
    rename_i ih L h
    exact ih L (h.child (e := .loan) trivial rfl)
  case box =>
    intros
    subst_vars
    rename_i ih L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind)
      (ih L (h.child (e := .deref) trivial rfl))
  case tuple =>
    intro Γ Α Λ source target vs vs' hv hv' hlen hs ih L h
    subst source; subst target
    refine .of_children trivial ?_
    intro e c hc
    cases e with
    | field i =>
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hc
        exact he ▸ ih i (by omega) L
          (h.child (e := .field i) trivial (List.getElem?_eq_getElem (by omega)))
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  case adt =>
    intro Γ Α Λ source target T n cons cons' αs αs' ts ts' vs vs'
      hv hv' hshape hshape' hlenT hc ht hlen hs hf ih L h
    subst source; subst target
    refine .of_children trivial ?_
    intro e c hc
    cases e with
    | field i =>
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hc
        exact he ▸ ih i (by omega) L
          (h.child (e := .field i) trivial (List.getElem?_eq_getElem (by omega)))
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  case bot =>
    intros
    subst_vars
    rename_i ih ihf L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind) (ih L h)
  case botBotEmpty =>
    intros
    subst_vars
    exact (Value.ClosedCycles.bot (fun _ hw => by cases hw)).except _
  case botBotValue =>
    intros
    subst_vars
    rename_i ih ihf L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind)
      (ih L (h.child (e := .bot) trivial rfl))
  case virtualMutLoanRight =>
    intros
    subst_vars
    rename_i ih ihf L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind) (ih L h)
  case fakeMutLoanRight =>
    intros
    subst_vars
    rename_i ih L h
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind) (ih L h)
  case shrLoanRight =>
    intro Γ Α Λ v v' inner inner' vis ℓ α hv hv' hfresh hfreshv hh hi ih L h
    subst v; subst v'
    exact .of_only_child trivial (fun hc => by unfold Value.childAt at hc; grind) (ih L h)
  case var | lit | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | mutLoan | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow | box | adt | bot | fnPtr | ifThenElse => intros; trivial

/-- Both local ownership clauses survive every annotated subtype rule. -/
theorem Subtype.closedCycles {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (hsub : Subtype D Δ Γ Α Λ v v')
    (h : v.ClosedCycles) : v'.ClosedCycles :=
  (hsub.closedCyclesExcept _ (h.except _)).closed

end BorrowCheck.LLBCA

end
