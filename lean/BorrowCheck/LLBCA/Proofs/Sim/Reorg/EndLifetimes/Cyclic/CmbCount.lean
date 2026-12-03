module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

/-!
# The number of cyclic mutable borrows

`Env.cmbCount` counts the `CMB` and `CRB` occurrences of an
environment. It is the termination measure of the cycle-dissolution phase of
`Reorg-EndLifetimes`: a `ReorgEnd-CyclicMutableBorrow` step destroys one `CMB`
and writes back a value obtained from the destroyed borrow's retained value by
subtyping, and subtyping never *creates* a cyclic mutable borrow
(`Subtype.cmbCount_le`), so the count strictly decreases.
For disjoint reserved resolution, the CRL current moves into the new MB while
the leaf CRB disappears; `Env.cyclicResBorrow_step` proves the same decrease.

The accounting below mirrors the `Env.hardCount` block of `Pending.lean`
one-for-one, with the `Alpha` parameter dropped: both counts are "local charge
plus the charges of the children a `Read`/`Write` may descend into", which is
what makes the balance lemmas hold.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

mutual
/-- The number of old CMB and whole reserved CRB occurrences a value carries. -/
noncomputable def Value.cmbCount : Value → Nat
  | .lit _ _ => 0
  | .ifThenElse _ _ v _ _ => v.cmbCount
  | .var _ v => v.cmbCount
  | .tuple vs => Values.cmbCount vs
  | .mutLoan _ _ _ _ _ _ => 0
  | .mutBorrow _ _ _ _ _ v => v.cmbCount
  | .deadMutBorrow _ _ _ _ _ none => 0
  | .deadMutBorrow _ _ _ _ _ (some v) => v.cmbCount
  | .cyclicMutLoan _ _ _ _ _ _ => 0
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => 1 + v.cmbCount
  | .virtualMutLoan _ _ v _ _ => v.cmbCount
  | .fakeMutLoan _ v => v.cmbCount
  | .shrLoan _ _ _ v => v.cmbCount
  | .shrBorrow _ _ _ _ _ => 0
  | .deadShrBorrow _ _ _ none => 0
  | .deadShrBorrow _ _ _ (some v) => v.cmbCount
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v => v.cmbCount
  | .resBorrow .. => 0
  | .cyclicResBorrow .. => 1
  | .box v => v.cmbCount
  | .adt _ _ _ _ _ vs => Values.cmbCount vs
  | .variants _ _ _ vs _ => Values.cmbCount vs
  | .bot none _ => 0
  | .bot (some v) _ => v.cmbCount
  | .fnPtr .. => 0

/-- The number of cyclic mutable borrows a list of values carries. -/
noncomputable def Values.cmbCount : List Value → Nat
  | [] => 0
  | v :: vs => v.cmbCount + Values.cmbCount vs
end

/-- The number of cyclic mutable borrows an environment carries. -/
noncomputable def Env.cmbCount (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.cmbCount).sum

/-! ### Subtyping never creates a cyclic mutable borrow -/

private theorem Values.cmbCount_le_of_getElem :
    ∀ {vs vs' : List Value},
      vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length),
        (vs'[i]'hi').cmbCount ≤ (vs[i]'hi).cmbCount) →
      Values.cmbCount vs' ≤ Values.cmbCount vs := by
  intro vs
  induction vs with
  | nil =>
      intro vs' hlen _
      cases vs' with
      | nil => exact Nat.le_refl _
      | cons _ _ => simp at hlen
  | cons v vs ih =>
      intro vs' hlen hpoint
      cases vs' with
      | nil => simp at hlen
      | cons v' vs' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hhead := hpoint 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at hhead
          have htail := ih hlen (fun i hi hi' => by
            have := hpoint (i + 1) (by simpa using hi) (by simpa using hi')
            simpa using this)
          simp only [Values.cmbCount]
          omega

private theorem Values.cmbCount_chain_le {vl : List Value} (h0 : 0 < vl.length) :
    ∀ {n : Nat} (hn : n < vl.length),
      (∀ i (hi : i + 1 < vl.length) (hi' : i < vl.length),
        i < n → (vl[i + 1]'hi).cmbCount ≤ (vl[i]'hi').cmbCount) →
      (vl[n]'hn).cmbCount ≤ (vl[0]'h0).cmbCount := by
  intro n
  induction n with
  | zero =>
      intro _ _
      exact Nat.le_refl _
  | succ n ih =>
      intro hn hstep
      have hlt : n < vl.length := by omega
      have hhere := hstep n hn hlt (by omega)
      have hrest := ih hlt (fun i hi hi' hlt' => hstep i hi hi' (by omega))
      omega

/-- **W1a** — LLBCα subtyping never creates a cyclic mutable borrow.

    `Subtype-CyclicMutableBorrow` is the only rule whose target is a
    `.cyclicMutBorrow`, and its source is a `.cyclicMutBorrow` with the *same*
    retained value, so the count is preserved there; every other rule either
    keeps or drops sub-values. -/
private theorem Subtype.cmbCount_le {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.cmbCount ≤ v.cmbCount := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ _ v v' _ => v'.cmbCount ≤ v.cmbCount)
    (motive_2 := fun _ _ _ _ => True)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros
    subst_vars
    exact Nat.le_refl _
  case fnPtr => intros; trivial
  case ifThenElse =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case resLoan =>
    intros
    subst_vars
    rename_i ih ihf
    exact ih
  case activatedResLoan | activatedResBorrow | activatedResLoanLeft | activatedResBorrowLeft =>
    intros
    subst_vars
    assumption
  case resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoanRight | activatedResBorrowRight =>
    intros
    subst_vars
    exact Nat.le_refl _
  case resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow =>
    intros; trivial
  case refl =>
    intros
    subst_vars
    exact Nat.le_refl _
  case transRule =>
    intros
    exact Nat.le_trans (by assumption) (by assumption)
  case mutBorrow =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case cyclicMutBorrow =>
    intros
    subst_vars
    exact Nat.le_refl _
  case deadMutBorrow =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ v? hv hv'
    intros
    subst hv hv'
    cases v? with
    | none => exact Nat.le_refl _
    | some w => exact Nat.le_refl _
  case shrBorrow =>
    intros
    subst_vars
    exact Nat.le_refl _
  case deadShrBorrow =>
    intro _ _ _ _ _ _ _ _ _ v? hv hv'
    intros
    subst hv hv'
    cases v? with
    | none => exact Nat.le_refl _
    | some w => exact Nat.le_refl _
  case mutLoan =>
    intros
    subst_vars
    exact Nat.le_refl _
  case cyclicMutLoan =>
    intros
    subst_vars
    exact Nat.le_refl _
  case virtualMutLoan =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case fakeMutLoan =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case virtualMutLoanDeadLeft =>
    intro _ _ _ _ v_inner _ _ τ_f τ_seq vl hv _ hlen hfirst hlast _ _ ih
    subst hv
    have h0 : 0 < vl.length := by
      simp only [List.length_cons] at hlen
      omega
    have hn : (τ_f :: τ_seq).length < vl.length := by omega
    have hchain :
        (vl[(τ_f :: τ_seq).length]'hn).cmbCount ≤ (vl[0]'h0).cmbCount := by
      refine Values.cmbCount_chain_le h0 hn ?_
      intro i hi hi' hlt
      exact ih i (by simpa using hlt)
    rw [hfirst, hlast] at hchain
    simpa only [Value.cmbCount] using hchain
  case fakeMutLoanDeadLeft =>
    intros
    subst_vars
    simpa only [Value.cmbCount] using (by assumption : _ ≤ _)
  case shrLoan =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case shrLoanDeadLeft =>
    intros
    subst_vars
    simpa only [Value.cmbCount] using (by assumption : _ ≤ _)
  case box =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case tuple =>
    intro _ _ _ _ vs vs' hv hv' hlen _ ih
    subst_vars
    simp only [Value.cmbCount]
    exact Values.cmbCount_le_of_getElem hlen (fun i hi _ => ih i hi)
  case bot =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case mutBorrowDeadRight | shrBorrowDeadRight =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case botBotEmpty =>
    intros
    subst_vars
    exact Nat.le_refl _
  case botBotValue | deadMutBorrowValue | deadShrBorrowValue =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case virtualMutLoanRight =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case fakeMutLoanRight =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case shrLoanRight =>
    intros
    subst_vars
    simp only [Value.cmbCount]
    assumption
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ vs vs' hv hv'
      hshape hshape' hlenτ hcompat hfold hlen hfields htyped ih
    subst_vars
    simp only [Value.cmbCount]
    exact Values.cmbCount_le_of_getElem hlen (fun i hi _ => ih i hi)
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hv hv' hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
      hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hs ih
    subst_vars
    simp only [Value.cmbCount]
    exact Values.cmbCount_le_of_getElem hlen (fun i hi _ => ih i hi)
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hv hv' hT hn hV hnone hlen hs ih
    subst_vars
    simp only [Value.cmbCount]
    exact Values.cmbCount_le_of_getElem hlen (fun i hi _ => ih i hi)
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hv hv' hT hn hV hlen hs ih
    subst_vars
    simp only [Value.cmbCount]
    exact Values.cmbCount_le_of_getElem hlen (fun i hi _ => ih i hi)
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hv hv' hlenτ hcompat hlen hs hT hα hn hσ
      htyped ih
    subst_vars
    simp only [Value.cmbCount]
    exact Values.cmbCount_le_of_getElem hlen (fun i hi _ => ih i hi)
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial
  case variants => intros; trivial
  case ifThenElse => intros; trivial

/-- **W1b** — the same bound along a whole `subtypedValSequence`. -/
theorem subtypedValSequence.cmbCount_le {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId}
    {v v_f : Value} {τs : List BC.Ty}
    (hseq : subtypedValSequence D Δ Γ Α Λ v τs v_f) :
    v_f.cmbCount ≤ v.cmbCount := by
  induction τs generalizing v Λ with
  | nil =>
      simp only [subtypedValSequence] at hseq
      subst hseq
      exact Nat.le_refl _
  | cons τ τs ih =>
      obtain ⟨v', hstep, _, _, hrest⟩ := hseq
      exact Nat.le_trans (ih hrest) hstep.cmbCount_le

/-! ### Write accounting -/

private noncomputable def Value.cmbCountAt
    (v : Value) (P : PathElems) : Option Nat :=
  match P with
  | [] => some v.cmbCount
  | e :: P =>
      match v, e with
      | .ifThenElse _ _ v _ _, .ifThenElse => v.cmbCountAt P
      | .var _ v, .var => v.cmbCountAt P
      | .box v, .deref => v.cmbCountAt P
      | .mutBorrow _ _ _ _ _ v, .deref => v.cmbCountAt P
      | .cyclicMutBorrow _ _ _ _ _ _ _ v, .cycle => v.cmbCountAt P
      | .virtualMutLoan _ _ v _ _, .loan => v.cmbCountAt P
      | .fakeMutLoan _ v, .loan => v.cmbCountAt P
      | .resLoan _ _ _ _ _ v _ _ _ _ _, .loan => v.cmbCountAt P
      | .activatedResLoan _ _ _ _ _ v, .loan => v.cmbCountAt P
      | .activatedResBorrow _ _ _ _ v, .loan => v.cmbCountAt P
      | .cyclicResLoan _ _ _ _ _ _ _ v, .loan => v.cmbCountAt P
      | .bot (some v) _, .bot => v.cmbCountAt P
      | .deadMutBorrow _ _ _ _ _ (some v), .bot => v.cmbCountAt P
      | .deadShrBorrow _ _ _ (some v), .bot => v.cmbCountAt P
      | .shrLoan _ _ _ v, .loan => v.cmbCountAt P
      | .tuple vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.cmbCountAt P
      | .adt _ _ _ _ _ vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.cmbCountAt P
      | .variants _ _ _ vs _, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.cmbCountAt P
      | _, _ => none

private theorem Read.cmbCountAt
    {v old : Value} {P : PathElems}
    (h : Read v P old) :
    v.cmbCountAt P = some old.cmbCount := by
  induction h with
  | resLoan hv hP hi ih | activatedResLoan hv hP hi ih
  | activatedResBorrow hv hP hi ih | cyclicResLoan hv hP hi ih =>
      subst hv; subst hP
      exact ih
  | base hP hv =>
      subst hP
      subst hv
      simp [Value.cmbCountAt]
  | var hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | derefBox hv hP hinner ih
  | ifThenElse hv hP hinner ih
  | derefMutBorrow hv hP hinner ih
  | cyclicMutBorrow hv hP hinner ih
  | virtualMutLoan hv hP hinner ih
  | fakeMutLoan hv hP hinner ih
  | bot hv hP hinner ih
  | deadMutBorrow hv hP hinner ih
  | deadShrBorrow hv hP hinner ih
  | shrLoan hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | fieldTuple hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.cmbCountAt, hlookup]
      exact ih
  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.cmbCountAt, hlookup]
      exact ih
  | fieldVariants hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.cmbCountAt, hlookup]
      exact ih

private theorem Values.cmbCount_set_balance :
    ∀ {vs : List Value} {i : Nat} {old new : Value},
      vs[i]? = some old →
      Values.cmbCount (vs.set i new) + old.cmbCount =
        Values.cmbCount vs + new.cmbCount := by
  intro vs
  induction vs with
  | nil =>
      intro i
      simp
  | cons v vs ih =>
      intro i old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst v
          simp only [List.set_cons_zero, Values.cmbCount]
          ac_rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, Values.cmbCount]
          have hbalance := ih (new := new) hget
          omega

private theorem Write.cmbCount_balance
    {v new out : Value} {P : PathElems}
    (h : Write v P new out) :
    out.cmbCount + (v.cmbCountAt P).getD 0 =
      v.cmbCount + new.cmbCount := by
  induction h with
  | resLoan hv hP ho hi ih | activatedResLoan hv hP ho hi ih
  | activatedResBorrow hv hP ho hi ih | cyclicResLoan hv hP ho hi ih =>
      subst hv; subst hP; subst ho
      exact ih
  | base hP hout =>
      subst hP
      subst hout
      simp [Value.cmbCountAt, Nat.add_comm]
  | var hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.cmbCount, Value.cmbCountAt]
      omega
  | derefBox hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.cmbCount, Value.cmbCountAt]
      omega
  | @fieldTuple _ _ _ old replacement vs i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.cmbCount, Value.cmbCountAt, hlookup]
      have hlist := Values.cmbCount_set_balance
        (new := replacement) hlookup
      omega
  | @fieldAdt _ _ _ old replacement T n? cns αs τs vs i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.cmbCount, Value.cmbCountAt, hlookup]
      have hlist := Values.cmbCount_set_balance
        (new := replacement) hlookup
      omega
  | @fieldVariants _ _ _ old replacement T n? τs vs V i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.cmbCount, Value.cmbCountAt, hlookup]
      have hlist := Values.cmbCount_set_balance
        (new := replacement) hlookup
      omega

private theorem cmbCountSum_set_balance :
    ∀ {bindings : List (Binder × Value)}
      {i : Nat} {b : Binder} {old new : Value},
      bindings[i]? = some (b, old) →
      ((bindings.set i (b, new)).map fun p => p.2.cmbCount).sum +
          old.cmbCount =
        (bindings.map fun p => p.2.cmbCount).sum + new.cmbCount := by
  intro bindings
  induction bindings with
  | nil =>
      intro i
      simp
  | cons p ps ih =>
      intro i b old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst p
          simp
          omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, List.map_cons,
            List.sum_cons]
          have hbalance := ih (new := new) hget
          omega

/-- **W1c** — the write balance for `Env.cmbCount`, modelled on
    `Env.hardCount_write_balance`. -/
theorem Env.cmbCount_write_balance
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω') :
    Ω'.cmbCount + old.cmbCount = Ω.cmbCount + new.cmbCount := by
  cases hread with
  | base hlook hread =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          have hroot := Option.some.inj (hlook.symm.trans hlook')
          subst hroot
          subst Ω'
          obtain ⟨b, hget, hvalue⟩ := Option.map_eq_some_iff.mp hlook
          subst hvalue
          have hbind : Ω.bindings[π.pos]? = some (b.1, b.2) := hget
          have henv := cmbCountSum_set_balance (new := root') hbind
          have hvalue := hwrite.cmbCount_balance
          have hAt := hread.cmbCountAt
          rw [hAt] at hvalue
          simp only [Option.getD_some] at hvalue
          unfold Env.cmbCount
          rw [Env.bindings_update Ω π.pos root' hbind]
          omega

/-- Resolve the actual disjoint cyclic reservation using the borrow's return
    sequence. Only the legal step and its strict count decrease are claimed. -/
theorem Env.cyclicResBorrow_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Ty} {ts_l ts_b : List BC.Ty}
    {current out : Value}
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    {π_src : Path} {v_src : Value} {P_src : Projs} {Α_b : BC.LftSet}
    (hsrc : EnvRead Ω π_src v_src)
    (houter : OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b)
    (hs : subtypedValSequence D Δ Γ (BC.LftSet.filterLe Γ (some β₀) Α_b) Ω.loanSet
      current (p :: ts_b) out) :
    ∃ Ω₁ Ω₂,
      EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁ ∧
      EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) Ω₂ ∧
      DirectReorgEnd D Δ Γ Ω Ω₂ ∧ Ω₂.cmbCount < Ω.cmbCount := by
  obtain ⟨Ω₁, hwLoan⟩ := hloan.write_exists (new := .mutLoan vis ℓ β₀ β_l f_l ts_l)
  have hrBorrow := (EnvWrite.read_disjoint hwLoan hdisj).mpr hborrow
  obtain ⟨Ω₂, hwBorrow⟩ := hrBorrow.write_exists (new := .mutBorrow ℓ β₀ β_b f_b_0 f_b out)
  have hbLoan := Env.cmbCount_write_balance hloan hwLoan
  have hbBorrow := Env.cmbCount_write_balance hrBorrow hwBorrow
  have hle := hs.cmbCount_le
  simp only [Value.cmbCount] at hbLoan hbBorrow
  exact ⟨Ω₁, Ω₂, hwLoan, hwBorrow,
    .cyclicResBorrow hloan hborrow hdisj hsrc houter hs hwLoan hwBorrow, by omega⟩

end BorrowCheck.LLBCA

end
