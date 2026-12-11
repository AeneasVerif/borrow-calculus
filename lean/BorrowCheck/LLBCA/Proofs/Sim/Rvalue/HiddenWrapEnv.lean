module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.WrapClosedCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBCA.Proofs.Retarget

/-! # The hidden-loan wrap, environment-wide

Writing `SL false ℓ β cur` in place of the value `cur` stored at a path inserts
a single `.loan` edge and changes nothing else: every node keeps its kind and
its metadata, and the content of every enclosing node keeps its BC image
(a hidden shared loan is invisible to BC). This file transports the
cross-value obligations of `Env.WellFormed` through such a write, for an
arbitrary write path — including the content of dead and cyclic borrows,
which no `Subtype` rule can rebuild. -/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Value level -/

/-- Backward transport of a read through the wrap: a read of the result is the
    inserted loan, or a read of the source at the corresponding path, possibly
    with the wrap applied strictly below it. -/
theorem Write.hwrap_origin {root out cur w : Value} {P R : PathElems}
    {ℓ : LoanId} {β : Option Lifetime}
    (hcur : Read root P cur) (hwrite : Write root P (.shrLoan false ℓ β cur) out)
    (hr : Read out R w) :
    (R = P ∧ w = .shrLoan false ℓ β cur) ∨
    ∃ Q w₀, NestedPath P Q R ∧ Read root Q w₀ ∧
      (w = w₀ ∨ ∃ S, S ≠ [] ∧ Read w₀ S cur ∧
        Write w₀ S (.shrLoan false ℓ β cur) w) := by
  rcases write_read_cases hwrite hr with ⟨hdisj, hold⟩ |
    ⟨S, rfl, hnew⟩ | ⟨S, hp, hS, old, hold, hw⟩
  · exact .inr ⟨R, w, .outside hdisj.1 rfl, hold, .inl rfl⟩
  · cases S with
    | nil => exact .inl ⟨by simp, hnew.det (.base rfl rfl)⟩
    | cons e S =>
        obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hnew
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact .inr ⟨P ++ S, w, .inside rfl rfl, hcur.append hi, .inl rfl⟩
        | var | deref | bot | cycle | field _ | ifThenElse =>
            simp [Value.childAt] at hc
  · have hnot : ¬ P <+: R := by
      intro he
      have hlen := he.length_le
      rw [hp, List.length_append] at hlen
      exact hS (List.length_eq_zero_iff.mp (by omega))
    subst hp
    obtain ⟨mid, hleft, hright⟩ := hcur.split
    have hmid := hleft.det hold
    subst hmid
    exact .inr ⟨R, mid, .outside hnot rfl, hold, .inr ⟨S, hS, hright, hw⟩⟩

/-- Forward transport of a read through the wrap. -/
theorem Write.hwrap_forward {root out cur w : Value} {P Q : PathElems}
    {ℓ : LoanId} {β : Option Lifetime}
    (hcur : Read root P cur) (hwrite : Write root P (.shrLoan false ℓ β cur) out)
    (hr : Read root Q w) :
    ∃ R w', NestedPath P Q R ∧ Read out R w' ∧
      (w' = w ∨ ∃ S, S ≠ [] ∧ Read w S cur ∧
        Write w S (.shrLoan false ℓ β cur) w') := by
  classical
  by_cases hp : P <+: Q
  · obtain ⟨S, rfl⟩ := hp
    obtain ⟨mid, hleft, hright⟩ := hr.split
    have he := hleft.det hcur
    subst mid
    exact ⟨P ++ (.loan :: S), w, .inside rfl rfl,
      hwrite.readback.append (Read.cons_iff.mpr ⟨cur, rfl, hright⟩), Or.inl rfl⟩
  · by_cases hq : Q <+: P
    · obtain ⟨S, rfl⟩ := hq
      have hS : S ≠ [] := by
        rintro rfl
        exact hp (by simp)
      obtain ⟨mid, mid', hreadMid, hwriteMid, hwriteOuter⟩ := Write.split hwrite
      have he := hreadMid.det hr
      subst mid
      obtain ⟨mid, hleft, hright⟩ := hcur.split
      have he' := hleft.det hr
      subst mid
      exact ⟨Q, mid', .outside hp rfl, hwriteOuter.readback,
        Or.inr ⟨S, hS, hright, hwriteMid⟩⟩
    · exact ⟨Q, w, .outside hp rfl, (hwrite.read_disjoint_value ⟨hp, hq⟩).mpr hr,
        Or.inl rfl⟩

/-- A nonempty write leaves a node that has a child. -/
theorem Write.hwrap_target_hasChild {w w' new : Value} {S : PathElems}
    (hw : Write w S new w') (hS : S ≠ []) : ∃ e c, w'.childAt e = some c := by
  cases S with
  | nil => exact (hS rfl).elim
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hw.readback
      exact ⟨e, c, hc⟩

/-- A nonempty read starts at a node that has a child. -/
theorem Read.hwrap_source_hasChild {w r : Value} {S : PathElems}
    (hr : Read w S r) (hS : S ≠ []) : ∃ e c, w.childAt e = some c := by
  cases S with
  | nil => exact (hS rfl).elim
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      exact ⟨e, c, hc⟩

/-- A nonempty write keeps the loan identifier of the node it enters. -/
theorem Write.hwrap_loanId {w w' new : Value} {S : PathElems}
    (hw : Write w S new w') (hS : S ≠ []) : w'.loanId = w.loanId := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse | deadMutBorrow
    | deadShrBorrow =>
      subst_vars
      rfl

/-- A nonempty write keeps the mutable-borrow identifier of the node it
    enters. -/
theorem Write.hwrap_mutBorrowId {w w' new : Value} {S : PathElems}
    (hw : Write w S new w') (hS : S ≠ []) : w'.mutBorrowId = w.mutBorrowId := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse | deadMutBorrow
    | deadShrBorrow =>
      subst_vars
      rfl

/-! #### Node-by-node inversions of a nonempty wrap -/

section Inversions

variable {S : PathElems} {cur w w' c c' : Value} {ℓ' : LoanId} {βw : Option Lifetime}

theorem Write.hwrap_mutBorrow_source {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty}
    (hw : Write (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) S (.shrLoan false ℓ' βw cur) w')
    (hS : S ≠ []) : ∃ c', w' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | derefMutBorrow hv hp hout hi =>
      cases hv
      exact ⟨_, hout⟩
  | _ => simp_all

theorem Write.hwrap_mutBorrow_target {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty}
    (hw : Write w S (.shrLoan false ℓ' βw cur) (.mutBorrow ℓ α₀ α τ_p_0 τ_p c'))
    (hS : S ≠ []) : ∃ c, w = .mutBorrow ℓ α₀ α τ_p_0 τ_p c := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | derefMutBorrow hv hp hout hi =>
      cases hout
      exact ⟨_, hv⟩
  | _ => simp_all

theorem Write.hwrap_pinnedMutBorrow_source {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty}
    (hw : Write (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c) S (.shrLoan false ℓ' βw cur) w')
    (hS : S ≠ []) : ∃ c', w' = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c' := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | pinnedMutBorrow hv hp hout hi =>
      cases hv
      exact ⟨_, hout⟩
  | _ => simp_all

theorem Write.hwrap_cyclicMutBorrow_source {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hw : Write (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) S (.shrLoan false ℓ' βw cur) w')
    (hr : Read (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) S cur) (hS : S ≠ []) :
    ∃ c', w' = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c' ∧ c'.toBC = c.toBC := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | cyclicMutBorrow hv hp hout hi =>
      cases hv
      subst hp
      exact ⟨_, hout, hi.toBC_congr (hr.after_child rfl) (by simp only [Value.toBC])⟩
  | _ => simp_all

theorem Write.hwrap_cyclicMutBorrow_target {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hw : Write w S (.shrLoan false ℓ' βw cur) (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c'))
    (hr : Read w S cur) (hS : S ≠ []) :
    ∃ c, w = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c ∧ c'.toBC = c.toBC := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | cyclicMutBorrow hv hp hout hi =>
      cases hout
      subst hv hp
      exact ⟨_, rfl, hi.toBC_congr (hr.after_child rfl) (by simp only [Value.toBC])⟩
  | _ => simp_all

theorem Write.hwrap_resLoan_source {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    (hw : Write (.resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs) S
      (.shrLoan false ℓ' βw cur) w')
    (hS : S ≠ []) : ∃ c', w' = .resLoan res ℓ α₀ α τ_p c' vis β₀ β τ_f τs := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | resLoan hv hp hout hi =>
      cases hv
      exact ⟨_, hout⟩
  | _ => simp_all

theorem Write.hwrap_resLoan_target {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    (hw : Write w S (.shrLoan false ℓ' βw cur)
      (.resLoan res ℓ α₀ α τ_p c' vis β₀ β τ_f τs))
    (hS : S ≠ []) : ∃ c, w = .resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | resLoan hv hp hout hi =>
      cases hout
      exact ⟨_, hv⟩
  | _ => simp_all

theorem Write.hwrap_cyclicResLoan_source {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hw : Write (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) S (.shrLoan false ℓ' βw cur) w')
    (hr : Read (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) S cur) (hS : S ≠ []) :
    ∃ c', w' = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c' ∧ c'.toBC = c.toBC := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | cyclicResLoan hv hp hout hi =>
      cases hv
      subst hp
      exact ⟨_, hout, hi.toBC_congr (hr.after_child rfl) (by simp only [Value.toBC])⟩
  | _ => simp_all

theorem Write.hwrap_cyclicResLoan_target {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hw : Write w S (.shrLoan false ℓ' βw cur) (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c'))
    (hr : Read w S cur) (hS : S ≠ []) :
    ∃ c, w = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c ∧ c'.toBC = c.toBC := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | cyclicResLoan hv hp hout hi =>
      cases hout
      subst hv hp
      exact ⟨_, rfl, hi.toBC_congr (hr.after_child rfl) (by simp only [Value.toBC])⟩
  | _ => simp_all

theorem Write.hwrap_shrLoan_source {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hw : Write (.shrLoan vis ℓ α c) S (.shrLoan false ℓ' βw cur) w')
    (hr : Read (.shrLoan vis ℓ α c) S cur) (hS : S ≠ []) :
    ∃ S' c', w' = .shrLoan vis ℓ α c' ∧ Read c S' cur ∧
      Write c S' (.shrLoan false ℓ' βw cur) c' := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | shrLoan hv hp hout hi =>
      cases hv
      subst hp
      exact ⟨_, _, hout, hr.after_child rfl, hi⟩
  | _ => simp_all

theorem Write.hwrap_shrLoan_target {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hw : Write w S (.shrLoan false ℓ' βw cur) (.shrLoan vis ℓ α c'))
    (hr : Read w S cur) (hS : S ≠ []) :
    ∃ S' c, w = .shrLoan vis ℓ α c ∧ Read c S' cur ∧
      Write c S' (.shrLoan false ℓ' βw cur) c' := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | shrLoan hv hp hout hi =>
      cases hout
      subst hv hp
      exact ⟨_, _, rfl, hr.after_child rfl, hi⟩
  | _ => simp_all

theorem Write.hwrap_ifThenElse_target {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty}
    (hw : Write w S (.shrLoan false ℓ' βw cur) (.ifThenElse s b c' τ_i_0 τ))
    (hS : S ≠ []) : ∃ c, w = .ifThenElse s b c τ_i_0 τ := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | ifThenElse hv hp hout hi =>
      cases hout
      exact ⟨_, hv⟩
  | _ => simp_all

end Inversions

/-! #### Shared subtyping survives the wrap -/

section SharedSubtype

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {cur : Value} {ℓ' : LoanId}
  {βw : Option Lifetime}

private theorem hwrap_toBC {v v' : Value} {S : PathElems}
    (hr : Read v S cur) (hw : Write v S (.shrLoan false ℓ' βw cur) v') :
    v'.toBC = v.toBC :=
  hw.toBC_congr hr (by simp only [Value.toBC])

private theorem SharedSubtypeVT.hwrap_combine {Γ : BC.LftCtx} {c : Value} {τ : BC.Ty}
    (hc : SharedSubtypeVT D Δ Γ c τ)
    (ih : ∀ {S : PathElems} {c' : Value}, S ≠ [] → Read c S cur →
      Write c S (.shrLoan false ℓ' βw cur) c' → SharedSubtypeVT D Δ Γ c' τ)
    {S : PathElems} {c' : Value} (hr : Read c S cur)
    (hw : Write c S (.shrLoan false ℓ' βw cur) c') : SharedSubtypeVT D Δ Γ c' τ := by
  by_cases hS : S = []
  · subst hS
    cases hw with
    | base _ hout =>
        subst hout
        have he := hr.det (.base rfl rfl)
        subst he
        exact .shrLoanLeft rfl hc
    | _ => simp_all
  · exact ih hS hr hw

private theorem SharedSubtypeVT.hwrap_aux {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {S : PathElems} {v' : Value}, S ≠ [] → Read v S cur →
      Write v S (.shrLoan false ℓ' βw cur) v' → SharedSubtypeVT D Δ Γ v' τ := by
  induction h with
  | lit hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | fnPtr hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | var hv hτ hc =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | var hv' hp hout hi =>
          cases hv'
          exact .var hout hτ hc
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hv hτ hge hcompat hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | derefMutBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .mutBorrow hout hτ hge hcompat
            (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hτ hge hcompat hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | cyclicMutBorrow hv' hp hout hi =>
          cases hv'
          exact .cyclicMutBorrow hout hτ hge hcompat hsub
      | _ => simp only [reduceCtorEq] at *
  | pinnedMutBorrow hv hτ hge hcompat hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | pinnedMutBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .pinnedMutBorrow hout hτ hge hcompat
            (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrow hv hτ hge hcompat hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadMutBorrow hv' hp hout hi =>
          cases hv'
          exact .deadMutBorrow hout hτ hge hcompat hsub
      | _ => simp only [reduceCtorEq] at *
  | shrBorrow hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | deadShrBorrow hv hτ hge hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadShrBorrow hv' hp hout hi =>
          cases hv'
          exact .deadShrBorrow hout hτ hge hsub
      | _ => simp only [reduceCtorEq] at *
  | mutLoan hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hle hmem hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | virtualMutLoan hv' hp hout hi =>
          cases hv'
          exact .virtualMutLoan hout hle hmem hsub
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hτ hle hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | fakeMutLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .fakeMutLoan hout hτ hle (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoanSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | virtualMutLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .virtualMutLoanSkip hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoanSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | fakeMutLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .fakeMutLoanSkip hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hv hτ hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | shrLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .shrLoan hout hτ (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | resBorrow hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrow hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hτ hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResBorrow hout hτ (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrowSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResBorrowSkip hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | resBorrowRight hτ _ ih =>
      intro S v' hS hr hw
      exact .resBorrowRight hτ (ih hS hr hw)
  | resLoan hv hge hle hcompat hin hmem hsub ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | resLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .resLoan hout hge hle hcompat (hwrap_combine hin ih (hr.after_child rfl) hi)
            hmem hsub
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hle hmem hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | cyclicResLoan hv' hp hout hi =>
          cases hv'
          exact .cyclicResLoan hout hle hmem hsub
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hτ hdead hcompat hsub hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResLoan hout hτ hdead hcompat hsub
            (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoanSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResLoanSkip hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | resLoanDeadRight hτ hdead hc₁ hc₂ _ ih =>
      intro S v' hS hr hw
      exact .resLoanDeadRight hτ hdead hc₁ hc₂ (ih hS hr hw)
  | box hv hτ hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | derefBox hv' hp hout hi =>
          cases hv'
          subst hp
          exact .box hout hτ (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | @tuple Γ v τ vs τs hv hτ hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldTuple _ _ _ v_i v_i' vs₀ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .tuple rfl hτ (by simpa using hlen) (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact hwrap_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | botBot hv hτ hc =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | bot hv' hp hout hi =>
          cases hv'
          exact .botBot hout hτ hc
      | _ => simp only [reduceCtorEq] at *
  | botEnter hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | bot hv' hp hout hi =>
          cases hv'
          subst hp
          exact .botEnter hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | deadMutBorrowEnter hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadMutBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .deadMutBorrowEnter hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | deadShrBorrowEnter hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadShrBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .deadShrBorrowEnter hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | bot hτ hc =>
      intro S v' hS hr hw
      refine .bot hτ ?_
      simpa only [CompatType, hwrap_toBC hr hw] using hc
  | mutBorrowDeadRight hτ hd hc =>
      intro S v' hS hr hw
      refine .mutBorrowDeadRight hτ hd ?_
      simpa only [CompatType, hwrap_toBC hr hw] using hc
  | shrBorrowDeadRight hτ hd hc =>
      intro S v' hS hr hw
      refine .shrBorrowDeadRight hτ hd ?_
      simpa only [CompatType, hwrap_toBC hr hw] using hc
  | shrLoanLeft hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | shrLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .shrLoanLeft hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp only [reduceCtorEq] at *
  | mutLoanRight hτ _ ih =>
      intro S v' hS hr hw
      exact .mutLoanRight hτ (ih hS hr hw)
  | shrLoanRight hτ _ ih =>
      intro S v' hS hr hw
      exact .shrLoanRight hτ (ih hS hr hw)
  | adt hv hτ hD hlenα hlenτ hcompτ hn hη hf hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldAdt _ _ _ υ_f υ' _ _ _ _ _ υs _ _ _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .adt rfl hτ hD hlenα hlenτ hcompτ hn hη hf (by simpa using hlen)
            (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact hwrap_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | folded hv hne hs =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | fieldAdt hv' hget hp hout hi =>
          cases hv'
          subst hout
          exact .folded rfl hne hs
      | _ => simp only [reduceCtorEq] at *
  | cons hv hτ hlenτ hcompτ hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldAdt _ _ _ υ_f υ' _ _ _ _ _ υs _ _ _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .cons rfl hτ hlenτ hcompτ (by simpa using hlen) (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact hwrap_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | variants hv hτ hd hlenτ hcompτ hV' hlk hlen hall hσ hlenm hcm ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldVariants _ _ _ υ_f υ' _ _ _ υs _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .variants rfl hτ hd hlenτ hcompτ hV' hlk (by simpa using hlen)
            (fun j hj => ?_) hσ hlenm hcm
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact hwrap_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | consVariants hv hτ hd hlenτ hcompτ hV' hlk hlen hall hσ hlenm hcm ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldAdt _ _ _ υ_f υ' _ _ _ _ _ υs _ _ _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .consVariants rfl hτ hd hlenτ hcompτ hV' hlk (by simpa using hlen)
            (fun j hj => ?_) hσ hlenm hcm
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact hwrap_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | variantsAdt hv hτ hd hlenα hlenτ hcompτ hn hex hσ hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldVariants _ _ _ υ_f υ' _ _ _ υs _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .variantsAdt rfl hτ hd hlenα hlenτ hcompτ hn hex hσ (by simpa using hlen)
            (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact hwrap_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | variantsCons hv hτ hlenτ hcompτ hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldVariants _ _ _ υ_f υ' _ _ _ υs _ i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .variantsCons rfl hτ hlenτ hcompτ (by simpa using hlen) (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi'
            have ihj := @ih j hi'
            simp only [hgeti] at hin ihj
            exact hwrap_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj)
      | _ => simp only [reduceCtorEq] at *
  | symbolicElim hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | symbolicSubtype hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp only [reduceCtorEq] at *
  | ifThenElseTrue hv hτ hin hpin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | ifThenElse hv' hp hout hi =>
          cases hv'
          subst hp
          exact .ifThenElseTrue hout hτ (hwrap_combine hin ih (hr.after_child rfl) hi) hpin
      | _ => simp only [reduceCtorEq] at *
  | ifThenElseFalse hv hτ hpin hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | ifThenElse hv' hp hout hi =>
          cases hv'
          subst hp
          exact .ifThenElseFalse hout hτ hpin (hwrap_combine hin ih (hr.after_child rfl) hi)
      | deadMutBorrow hv' _ _ _ | deadShrBorrow hv' _ _ _ => cases hv'
      | _ => simp only [reduceCtorEq] at *

/-- Shared subtyping is insensitive to a hidden shared loan wrapped anywhere
    inside the value. -/
theorem SharedSubtypeVT.hwrap {Γ : BC.LftCtx} {v v' : Value} {τ : BC.Ty}
    {S : PathElems} (h : SharedSubtypeVT D Δ Γ v τ) (hr : Read v S cur)
    (hw : Write v S (.shrLoan false ℓ' βw cur) v') : SharedSubtypeVT D Δ Γ v' τ :=
  hwrap_combine h (fun hS hr hw => h.hwrap_aux hS hr hw) hr hw

end SharedSubtype

/-! ### Environment level -/

section EnvLevel

variable {Ω : Env} {i : Nat} {P : PathElems} {root cur out : Value} {ℓ' : LoanId}
  {βw : Option Lifetime}

/-- Backward transport of an environment read through the wrap. -/
theorem Env.hwrap_origin (hl : Ω.lookup i = some root) (hcur : Read root P cur)
    (hwrite : Write root P (.shrLoan false ℓ' βw cur) out) {ρ : Path} {w : Value}
    (hr : EnvRead (Ω.update i out) ρ w) :
    (ρ = ⟨i, P⟩ ∧ w = .shrLoan false ℓ' βw cur) ∨
    ∃ π w₀, Env.NestedPath i P π ρ ∧ EnvRead Ω π w₀ ∧
      (w = w₀ ∨ ∃ S, S ≠ [] ∧ Read w₀ S cur ∧
        Write w₀ S (.shrLoan false ℓ' βw cur) w) := by
  cases hr with
  | @base r hlook' hread =>
      by_cases hi : ρ.pos = i
      · rw [hi, Env.lookup_update_self hl] at hlook'
        cases hlook'
        rcases Write.hwrap_origin hcur hwrite hread with ⟨hR, hw⟩ | ⟨Q, w₀, hQ, hr₀, hrel⟩
        · refine .inl ⟨?_, hw⟩
          cases ρ
          cases hi
          cases hR
          rfl
        · exact .inr ⟨⟨i, Q⟩, w₀, ⟨hi.symm, fun _ => hQ, fun hn => (hn rfl).elim⟩,
            .base hl hr₀, hrel⟩
      · refine .inr ⟨ρ, w, .away ρ hi, .base ?_ hread, .inl rfl⟩
        simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

/-- Forward transport of an environment read through the wrap. -/
theorem Env.hwrap_forward (hl : Ω.lookup i = some root) (hcur : Read root P cur)
    (hwrite : Write root P (.shrLoan false ℓ' βw cur) out) {π : Path} {w : Value}
    (hr : EnvRead Ω π w) :
    ∃ ρ w', Env.NestedPath i P π ρ ∧ EnvRead (Ω.update i out) ρ w' ∧
      (w' = w ∨ ∃ S, S ≠ [] ∧ Read w S cur ∧
        Write w S (.shrLoan false ℓ' βw cur) w') := by
  cases hr with
  | @base r hlook' hread =>
      by_cases hi : π.pos = i
      · rw [hi, hl] at hlook'
        cases hlook'
        obtain ⟨R, w', hR, hr', hrel⟩ := Write.hwrap_forward hcur hwrite hread
        exact ⟨⟨i, R⟩, w', ⟨hi, fun _ => hR, fun hn => (hn hi).elim⟩,
          .base (Env.lookup_update_self hl) hr', hrel⟩
      · refine ⟨π, w, .away π hi, .base ?_ hread, .inl rfl⟩
        simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

variable (hl : Ω.lookup i = some root) (hcur : Read root P cur)
  (hwrite : Write root P (.shrLoan false ℓ' βw cur) out)
include hl hcur hwrite

/-- A childless node of the result is a node of the source. -/
theorem Env.hwrap_leaf_origin {ρ : Path} {w : Value}
    (hr : EnvRead (Ω.update i out) ρ w) (hleaf : ∀ e, w.childAt e = none) :
    ∃ π, Env.NestedPath i P π ρ ∧ EnvRead Ω π w := by
  rcases Env.hwrap_origin hl hcur hwrite hr with
    ⟨-, rfl⟩ | ⟨π, w₀, hπ, hr₀, rfl | ⟨S, hS, -, hw⟩⟩
  · have h := hleaf .loan
    simp [Value.childAt] at h
  · exact ⟨π, hπ, hr₀⟩
  · obtain ⟨e, c, hc⟩ := hw.hwrap_target_hasChild hS
    simp [hleaf e] at hc

/-- A childless node of the source is a node of the result. -/
theorem Env.hwrap_leaf_forward {π : Path} {w : Value}
    (hr : EnvRead Ω π w) (hleaf : ∀ e, w.childAt e = none) :
    ∃ ρ, Env.NestedPath i P π ρ ∧ EnvRead (Ω.update i out) ρ w := by
  obtain ⟨ρ, w', hρ, hr', rfl | ⟨S, hS, hrS, -⟩⟩ := Env.hwrap_forward hl hcur hwrite hr
  · exact ⟨ρ, hρ, hr'⟩
  · obtain ⟨e, c, hc⟩ := hrS.hwrap_source_hasChild hS
    simp [hleaf e] at hc

theorem Env.hwrap_mutBorrow_origin {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {c' : Value}
    (hr : EnvRead (Ω.update i out) ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p c')) :
    ∃ π c, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) := by
  rcases Env.hwrap_origin hl hcur hwrite hr with
    ⟨-, h⟩ | ⟨π, w₀, -, hr₀, h | ⟨S, hS, -, hw⟩⟩
  · cases h
  · subst h
    exact ⟨π, c', hr₀⟩
  · obtain ⟨c, rfl⟩ := hw.hwrap_mutBorrow_target hS
    exact ⟨π, c, hr₀⟩

theorem Env.hwrap_mutBorrow_forward {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p c)) :
    ∃ ρ c', EnvRead (Ω.update i out) ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') := by
  obtain ⟨ρ, w', -, hr', rfl | ⟨S, hS, -, hw⟩⟩ := Env.hwrap_forward hl hcur hwrite hr
  · exact ⟨ρ, c, hr'⟩
  · obtain ⟨c', rfl⟩ := hw.hwrap_mutBorrow_source hS
    exact ⟨ρ, c', hr'⟩

theorem Env.hwrap_pinnedMutBorrow_forward {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {c : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c)) :
    ∃ ρ c', EnvRead (Ω.update i out) ρ (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c') := by
  obtain ⟨ρ, w', -, hr', rfl | ⟨S, hS, -, hw⟩⟩ := Env.hwrap_forward hl hcur hwrite hr
  · exact ⟨ρ, c, hr'⟩
  · obtain ⟨c', rfl⟩ := hw.hwrap_pinnedMutBorrow_source hS
    exact ⟨ρ, c', hr'⟩

theorem Env.hwrap_cyclicMutBorrow_origin {ρ : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {c' : Value}
    (hr : EnvRead (Ω.update i out) ρ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c')) :
    ∃ π c, EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧ c'.toBC = c.toBC := by
  rcases Env.hwrap_origin hl hcur hwrite hr with
    ⟨-, h⟩ | ⟨π, w₀, -, hr₀, h | ⟨S, hS, hrS, hw⟩⟩
  · cases h
  · subst h
    exact ⟨π, c', hr₀, rfl⟩
  · obtain ⟨c, rfl, heq⟩ := hw.hwrap_cyclicMutBorrow_target hrS hS
    exact ⟨π, c, hr₀, heq⟩

theorem Env.hwrap_cyclicMutBorrow_forward {π : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {c : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c)) :
    ∃ ρ c', EnvRead (Ω.update i out) ρ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c') ∧
      c'.toBC = c.toBC := by
  obtain ⟨ρ, w', -, hr', rfl | ⟨S, hS, hrS, hw⟩⟩ := Env.hwrap_forward hl hcur hwrite hr
  · exact ⟨ρ, c, hr', rfl⟩
  · obtain ⟨c', rfl, heq⟩ := hw.hwrap_cyclicMutBorrow_source hrS hS
    exact ⟨ρ, c', hr', heq⟩

theorem Env.hwrap_resLoan_origin {ρ : Path} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {c' : Value}
    (hr : EnvRead (Ω.update i out) ρ (.resLoan res ℓ α₀ α τ_p c' vis β₀ β τ_f τs)) :
    ∃ π c, EnvRead Ω π (.resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs) := by
  rcases Env.hwrap_origin hl hcur hwrite hr with
    ⟨-, h⟩ | ⟨π, w₀, -, hr₀, h | ⟨S, hS, -, hw⟩⟩
  · cases h
  · subst h
    exact ⟨π, c', hr₀⟩
  · obtain ⟨c, rfl⟩ := hw.hwrap_resLoan_target hS
    exact ⟨π, c, hr₀⟩

theorem Env.hwrap_resLoan_forward {π : Path} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {c : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs)) :
    ∃ ρ c', EnvRead (Ω.update i out) ρ (.resLoan res ℓ α₀ α τ_p c' vis β₀ β τ_f τs) := by
  obtain ⟨ρ, w', -, hr', rfl | ⟨S, hS, -, hw⟩⟩ := Env.hwrap_forward hl hcur hwrite hr
  · exact ⟨ρ, c, hr'⟩
  · obtain ⟨c', rfl⟩ := hw.hwrap_resLoan_source hS
    exact ⟨ρ, c', hr'⟩

theorem Env.hwrap_cyclicResLoan_origin {ρ : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {c' : Value}
    (hr : EnvRead (Ω.update i out) ρ (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c')) :
    ∃ π c, EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) ∧ c'.toBC = c.toBC := by
  rcases Env.hwrap_origin hl hcur hwrite hr with
    ⟨-, h⟩ | ⟨π, w₀, -, hr₀, h | ⟨S, hS, hrS, hw⟩⟩
  · cases h
  · subst h
    exact ⟨π, c', hr₀, rfl⟩
  · obtain ⟨c, rfl, heq⟩ := hw.hwrap_cyclicResLoan_target hrS hS
    exact ⟨π, c, hr₀, heq⟩

theorem Env.hwrap_cyclicResLoan_forward {π : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {c : Value}
    (hr : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c)) :
    ∃ ρ c', EnvRead (Ω.update i out) ρ (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c') ∧
      c'.toBC = c.toBC := by
  obtain ⟨ρ, w', -, hr', rfl | ⟨S, hS, hrS, hw⟩⟩ := Env.hwrap_forward hl hcur hwrite hr
  · exact ⟨ρ, c, hr', rfl⟩
  · obtain ⟨c', rfl, heq⟩ := hw.hwrap_cyclicResLoan_source hrS hS
    exact ⟨ρ, c', hr', heq⟩

theorem Env.hwrap_shrLoan_forward {π : Path} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {c : Value}
    (hr : EnvRead Ω π (.shrLoan vis ℓ α c)) :
    ∃ ρ c', EnvRead (Ω.update i out) ρ (.shrLoan vis ℓ α c') ∧
      (c' = c ∨ ∃ S, Read c S cur ∧ Write c S (.shrLoan false ℓ' βw cur) c') := by
  obtain ⟨ρ, w', -, hr', rfl | ⟨S, hS, hrS, hw⟩⟩ := Env.hwrap_forward hl hcur hwrite hr
  · exact ⟨ρ, c, hr', .inl rfl⟩
  · obtain ⟨S', c', rfl, hrc, hwc⟩ := hw.hwrap_shrLoan_source hrS hS
    exact ⟨ρ, c', hr', .inr ⟨S', hrc, hwc⟩⟩

theorem Env.hwrap_ifThenElse_origin {ρ : Path} {s : SymbolicId} {b : Bool}
    {τ_i_0 τ : BC.Ty} {c' : Value}
    (hr : EnvRead (Ω.update i out) ρ (.ifThenElse s b c' τ_i_0 τ)) :
    ∃ π c, Env.NestedPath i P π ρ ∧ EnvRead Ω π (.ifThenElse s b c τ_i_0 τ) := by
  rcases Env.hwrap_origin hl hcur hwrite hr with
    ⟨-, h⟩ | ⟨π, w₀, hπ, hr₀, h | ⟨S, hS, -, hw⟩⟩
  · cases h
  · subst h
    exact ⟨π, c', hπ, hr₀⟩
  · obtain ⟨c, rfl⟩ := hw.hwrap_ifThenElse_target hS
    exact ⟨π, c, hπ, hr₀⟩

end EnvLevel

/-! ### Place evaluation through the wrap -/

/-- Correspondence of a walk position before and after writing `x` at
    `⟨i, P⟩` in place of `cur`: off the strict ancestors of the cut the value
    is unchanged and the path is nested; at the cut the new value is `x`;
    strictly above the cut the new value is the old one with `x` written below. -/
inductive HwCorr (i : Nat) (P : PathElems) (cur x : Value) :
    Path → Value → Path → Value → Prop where
  | same {π ρ : Path} {v : Value} : Env.NestedPath i P π ρ → Env.NotAboveCut i P π →
      HwCorr i P cur x π v ρ v
  | atCut {π ρ : Path} {v v₁ : Value} : π = ⟨i, P⟩ → ρ = ⟨i, P⟩ → v = cur → v₁ = x →
      HwCorr i P cur x π v ρ v₁
  | above {π ρ : Path} {v v₁ : Value} {Q S : PathElems} : π = ⟨i, Q⟩ → ρ = ⟨i, Q⟩ →
      S ≠ [] → P = Q ++ S → Write v S x v₁ → Read v S cur → HwCorr i P cur x π v ρ v₁

namespace HwCorr

variable {i : Nat} {P : PathElems} {cur x : Value}

theorem notAbove_of_prefix {Q : PathElems} (j : Nat) (h : P <+: Q) :
    Env.NotAboveCut i P ⟨j, Q⟩ := by
  rintro ⟨-, hpre, hne⟩
  exact hne (hpre.eq_of_length (Nat.le_antisymm hpre.length_le h.length_le))

theorem same_child {π ρ : Path} {c : Value} (hn : Env.NestedPath i P π ρ)
    (hna : Env.NotAboveCut i P π) (e : PathElem) :
    HwCorr i P cur x (π ++ [e]) c (ρ ++ [e]) c :=
  have h := Env.NestedPath.append ⟨hn, hna⟩ e
  .same h.1 h.2

theorem cut_inner :
    Env.NestedPath i P ⟨i, P⟩ ((⟨i, P⟩ : Path) ++ [PathElem.loan]) ∧ Env.NotAboveCut i P ⟨i, P⟩ :=
  ⟨⟨rfl, fun _ => .inside (Q := []) (by simp) (by simp), fun h => (h rfl).elim⟩,
    notAbove_of_prefix i (List.prefix_refl P)⟩

theorem cut_child {c : Value} (e : PathElem) :
    HwCorr i P cur x ((⟨i, P⟩ : Path) ++ [e]) c ((⟨i, P⟩ : Path) ++ [PathElem.loan] ++ [e]) c :=
  same_child cut_inner.1 cut_inner.2 e

theorem above_child {Q S Pi : PathElems} {e : PathElem} {v c c₁ : Value}
    (hP : P = Q ++ S) (hS : S = e :: Pi) (hrd : Read v S cur)
    (hc : v.childAt e = some c) (hw : Write c Pi x c₁) :
    HwCorr i P cur x ((⟨i, Q⟩ : Path) ++ [e]) c ((⟨i, Q⟩ : Path) ++ [e]) c₁ := by
  subst hS
  obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp hrd
  rw [hc] at hc'
  cases hc'
  cases Pi with
  | nil =>
      refine .atCut ?_ ?_ (hr.det (.base rfl rfl)).symm ?_
      · rw [hP]; rfl
      · rw [hP]; rfl
      · cases hw with
        | base _ ho => exact ho
        | _ => contradiction
  | cons e' Pi =>
      exact .above (Q := Q ++ [e]) (S := e' :: Pi) rfl rfl (by simp) (by simp [hP]) hw hr

theorem above_other {Q S Pi : PathElems} {e e₀ : PathElem} {c : Value}
    (hP : P = Q ++ S) (hS : S = e₀ :: Pi) (hne : e ≠ e₀) :
    HwCorr i P cur x ((⟨i, Q⟩ : Path) ++ [e]) c ((⟨i, Q⟩ : Path) ++ [e]) c := by
  subst hS hP
  refine .same ⟨rfl, fun _ => .outside ?_ rfl, fun _ => rfl⟩ ?_
  · intro h
    simp only [Path.append_projs] at h
    rw [List.prefix_append_right_inj, List.cons_prefix_cons] at h
    exact hne h.1.symm
  · rintro ⟨-, h, -⟩
    simp only [Path.append_projs] at h
    rw [List.prefix_append_right_inj, List.cons_prefix_cons] at h
    exact hne h.1

theorem above_base {Q S : PathElems} (hP : P = Q ++ S) (hS : S ≠ []) :
    Env.NestedPath i P ⟨i, Q⟩ ⟨i, Q⟩ := by
  refine ⟨rfl, fun _ => .outside ?_ rfl, fun _ => rfl⟩
  intro h
  have hlen : (Q ++ S).length ≤ Q.length := by rw [← hP]; exact h.length_le
  rw [List.length_append] at hlen
  exact hS (List.length_eq_zero_iff.mp (by omega))

end HwCorr

section HwWalk

variable {Ω : Env} {i : Nat} {P : PathElems} {root cur out : Value} {ℓ' : LoanId}
  {βw : Option Lifetime}

theorem EnvRead.hw_child {Ω₀ : Env} {π : Path} {v c : Value} {e : PathElem}
    (hr : EnvRead Ω₀ π v) (hc : v.childAt e = some c) : EnvRead Ω₀ (π ++ [e]) c :=
  EnvRead.append (π₀ := π.projs) hr (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

theorem HwCorr.fwd_elim {Γ : BC.LftCtx} {Ω₁ : Env} {π π_e ρ : Path} {v v₁ : Value}
    {Ps : Projs} {k : Capa} (hk : k ≠ .mut)
    (hc : HwCorr i P cur (.shrLoan false ℓ' βw cur) π v ρ v₁)
    (hsame : ∀ {ρ : Path}, Env.NestedPath i P π ρ → Env.NotAboveCut i P π →
      ∃ w₁ ρ_e, Env.NestedPath i P π_e ρ_e ∧ PlaceEval Γ Ω₁ ρ v Ps k w₁ ρ_e)
    (habove : ∀ {Q S : PathElems}, π = ⟨i, Q⟩ → S ≠ [] → P = Q ++ S →
      Write v S (.shrLoan false ℓ' βw cur) v₁ → Read v S cur →
      ∃ w₁ ρ_e, Env.NestedPath i P π_e ρ_e ∧ PlaceEval Γ Ω₁ π v₁ Ps k w₁ ρ_e) :
    ∃ w₁ ρ_e, Env.NestedPath i P π_e ρ_e ∧ PlaceEval Γ Ω₁ ρ v₁ Ps k w₁ ρ_e := by
  cases hc with
  | same hn hna => exact hsame hn hna
  | atCut hπ hρ hv hv₁ =>
      subst hπ hρ hv₁ hv
      obtain ⟨w₁, ρ_e, hn, hp⟩ := hsame HwCorr.cut_inner.1 HwCorr.cut_inner.2
      exact ⟨w₁, ρ_e, hn, .enterSharedLoan rfl hk hp⟩
  | above hπ hρ hS hP hw hr =>
      subst hπ hρ
      exact habove rfl hS hP hw hr

theorem HwCorr.shrLoan_fwd {Ω₁ : Env} {π ρ : Path} {vis : Bool} {ℓ : LoanId}
    {β : Option Lifetime} {vl u₁ : Value}
    (hc : HwCorr i P cur (.shrLoan false ℓ' βw cur) π (.shrLoan vis ℓ β vl) ρ u₁)
    (hr : EnvRead Ω₁ ρ u₁) :
    ∃ ρ'' vl₁, EnvRead Ω₁ ρ'' (.shrLoan vis ℓ β vl₁) ∧
      HwCorr i P cur (.shrLoan false ℓ' βw cur) (π ++ [PathElem.loan]) vl (ρ'' ++ [PathElem.loan]) vl₁ := by
  cases hc with
  | same hn hna => exact ⟨ρ, vl, hr, HwCorr.same_child hn hna _⟩
  | atCut hπ hρ hv hv₁ =>
      subst hπ hρ hv₁
      subst hv
      exact ⟨_, vl, EnvRead.hw_child hr rfl, HwCorr.cut_child _⟩
  | above hπ hρ hS hP hw hr' =>
      subst hπ hρ
      cases hw with
      | shrLoan h1 h2 h3 hw' =>
          cases h1
          subst h3
          exact ⟨_, _, hr, HwCorr.above_child hP h2 hr' rfl hw'⟩
      | base h1 _ => exact (hS h1).elim
      | _ => contradiction

theorem HwCorr.cmb_fwd {Ω₁ : Env} {π ρ : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {vc u₁ : Value}
    (hc : HwCorr i P cur (.shrLoan false ℓ' βw cur) π
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c vc) ρ u₁)
    (hr : EnvRead Ω₁ ρ u₁) :
    ∃ ρ'' vc₁, EnvRead Ω₁ ρ'' (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c vc₁) ∧
      HwCorr i P cur (.shrLoan false ℓ' βw cur) (π ++ [PathElem.cycle]) vc
        (ρ'' ++ [PathElem.cycle]) vc₁ := by
  cases hc with
  | same hn hna => exact ⟨ρ, vc, hr, HwCorr.same_child hn hna _⟩
  | atCut hπ hρ hv hv₁ =>
      subst hπ hρ hv₁
      subst hv
      exact ⟨_, vc, EnvRead.hw_child hr rfl, HwCorr.cut_child _⟩
  | above hπ hρ hS hP hw hr' =>
      subst hπ hρ
      cases hw with
      | cyclicMutBorrow h1 h2 h3 hw' =>
          cases h1
          subst h3
          exact ⟨_, _, hr, HwCorr.above_child hP h2 hr' rfl hw'⟩
      | base h1 _ => exact (hS h1).elim
      | _ => contradiction

theorem HwCorr.crl_fwd {Ω₁ : Env} {π ρ : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {vc u₁ : Value}
    (hc : HwCorr i P cur (.shrLoan false ℓ' βw cur) π
      (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs vc) ρ u₁)
    (hr : EnvRead Ω₁ ρ u₁) :
    ∃ ρ'' vc₁, EnvRead Ω₁ ρ'' (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs vc₁) ∧
      HwCorr i P cur (.shrLoan false ℓ' βw cur) (π ++ [PathElem.loan]) vc
        (ρ'' ++ [PathElem.loan]) vc₁ := by
  cases hc with
  | same hn hna => exact ⟨ρ, vc, hr, HwCorr.same_child hn hna _⟩
  | atCut hπ hρ hv hv₁ =>
      subst hπ hρ hv₁
      subst hv
      exact ⟨_, vc, EnvRead.hw_child hr rfl, HwCorr.cut_child _⟩
  | above hπ hρ hS hP hw hr' =>
      subst hπ hρ
      cases hw with
      | cyclicResLoan h1 h2 h3 hw' =>
          cases h1
          subst h3
          exact ⟨_, _, hr, HwCorr.above_child hP h2 hr' rfl hw'⟩
      | base h1 _ => exact (hS h1).elim
      | _ => contradiction

variable (hl : Ω.lookup i = some root) (hcur : Read root P cur)
  (hwrite : Write root P (.shrLoan false ℓ' βw cur) out)
include hl hcur hwrite

theorem Env.hwrap_corr_fwd {π : Path} {w : Value} (hr : EnvRead Ω π w) :
    ∃ ρ w', HwCorr i P cur (.shrLoan false ℓ' βw cur) π w ρ w' ∧
      EnvRead (Ω.update i out) ρ w' := by
  classical
  obtain ⟨j, Q⟩ := π
  cases hr with
  | @base r hlook' hread =>
      by_cases hi : j = i
      · subst hi
        obtain rfl : r = root := Option.some.inj (hlook'.symm.trans hl)
        have hl' := Env.lookup_update_self (t' := out) hl
        by_cases hp : P <+: Q
        · obtain ⟨S, rfl⟩ := hp
          obtain ⟨mid, hleft, hright⟩ := hread.split
          have he := hleft.det hcur
          subst mid
          exact ⟨⟨j, P ++ (.loan :: S)⟩, w,
            .same (Env.NestedPath.at (.inside rfl rfl))
              (HwCorr.notAbove_of_prefix j (List.prefix_append P S)),
            .base hl' (hwrite.readback.append (Read.cons_iff.mpr ⟨cur, rfl, hright⟩))⟩
        · by_cases hq : Q <+: P
          · obtain ⟨S, rfl⟩ := hq
            have hS : S ≠ [] := by
              rintro rfl
              exact hp (by simp)
            obtain ⟨mid, mid', hreadMid, hwriteMid, hwriteOuter⟩ := Write.split hwrite
            have he := hreadMid.det hread
            subst mid
            obtain ⟨mid, hleft, hright⟩ := hcur.split
            have he' := hleft.det hread
            subst mid
            exact ⟨⟨j, Q⟩, mid', .above rfl rfl hS rfl hwriteMid hright,
              .base hl' hwriteOuter.readback⟩
          · refine ⟨⟨j, Q⟩, w, .same (Env.NestedPath.at (.outside hp rfl)) ?_,
              .base hl' ((hwrite.read_disjoint_value ⟨hp, hq⟩).mpr hread)⟩
            rintro ⟨-, h, -⟩
            exact hq h
      · refine ⟨⟨j, Q⟩, w, .same (.away _ hi) (fun h => hi h.1), .base ?_ hread⟩
        simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

theorem Env.hwrap_corr_back {ρ : Path} {w' : Value} (hr : EnvRead (Ω.update i out) ρ w') :
    ∃ π w, HwCorr i P cur (.shrLoan false ℓ' βw cur) π w ρ w' ∧ EnvRead Ω π w := by
  obtain ⟨j, R⟩ := ρ
  cases hr with
  | @base r hlook' hread =>
      by_cases hi : j = i
      · subst hi
        obtain rfl : r = out :=
          Option.some.inj (hlook'.symm.trans (Env.lookup_update_self hl))
        rcases write_read_cases hwrite hread with ⟨hdisj, hold⟩ | ⟨S, rfl, hnew⟩ |
          ⟨S, hp, hS, mid, hold, hw⟩
        · refine ⟨⟨j, R⟩, w', .same (Env.NestedPath.at (.outside hdisj.1 rfl)) ?_,
            .base hl hold⟩
          rintro ⟨-, h, -⟩
          exact hdisj.2 h
        · cases S with
          | nil =>
              have he := hnew.det (.base rfl rfl)
              subst he
              exact ⟨⟨j, P⟩, cur, .atCut rfl (by simp) rfl rfl, .base hl hcur⟩
          | cons e S =>
              obtain ⟨c, hc, hi'⟩ := Read.cons_iff.mp hnew
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  exact ⟨⟨j, P ++ S⟩, w',
                    .same (Env.NestedPath.at (.inside rfl rfl))
                      (HwCorr.notAbove_of_prefix j (List.prefix_append P S)),
                    .base hl (hcur.append hi')⟩
              | var | deref | bot | cycle | field _ | ifThenElse =>
                  simp [Value.childAt] at hc
        · subst hp
          obtain ⟨mid', hleft, hright⟩ := hcur.split
          have hmid := hleft.det hold
          subst hmid
          exact ⟨⟨j, R⟩, mid', .above rfl rfl hS rfl hw hright, .base hl hold⟩
      · refine ⟨⟨j, R⟩, w', .same (.away _ hi) (fun h => hi h.1), .base ?_ hread⟩
        simpa only [Env.lookup_update_ne (Ne.symm hi)] using hlook'

theorem Env.hwrap_shrLoan_back {ρ : Path} {vis : Bool} {ℓ : LoanId} {β : Option Lifetime}
    {vl₁ : Value} (hr : EnvRead (Ω.update i out) ρ (.shrLoan vis ℓ β vl₁))
    (hnx : vis = true ∨ ℓ ≠ ℓ') :
    ∃ σ vl, EnvRead Ω σ (.shrLoan vis ℓ β vl) ∧
      HwCorr i P cur (.shrLoan false ℓ' βw cur) (σ ++ [PathElem.loan]) vl (ρ ++ [PathElem.loan]) vl₁ := by
  obtain ⟨σ, u, hc, hr₀⟩ := Env.hwrap_corr_back hl hcur hwrite hr
  cases hc with
  | same hn hna => exact ⟨σ, vl₁, hr₀, HwCorr.same_child hn hna _⟩
  | atCut _ _ _ hv₁ =>
      injection hv₁ with h1 h2
      rcases hnx with h | h
      · subst h
        cases h1
      · exact (h h2).elim
  | above hπ hρ hS hP hw hr' =>
      subst hπ hρ
      cases hw with
      | shrLoan h1 h2 h3 hw' =>
          subst h1
          cases h3
          exact ⟨_, _, hr₀, HwCorr.above_child hP h2 hr' rfl hw'⟩
      | base h1 _ => exact (hS h1).elim
      | _ => contradiction

theorem Env.hwrap_cmb_back {ρ : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {vc₁ : Value}
    (hr : EnvRead (Ω.update i out) ρ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c vc₁)) :
    ∃ σ vc, EnvRead Ω σ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c vc) ∧
      HwCorr i P cur (.shrLoan false ℓ' βw cur) (σ ++ [PathElem.cycle]) vc (ρ ++ [PathElem.cycle]) vc₁ := by
  obtain ⟨σ, u, hc, hr₀⟩ := Env.hwrap_corr_back hl hcur hwrite hr
  cases hc with
  | same hn hna => exact ⟨σ, vc₁, hr₀, HwCorr.same_child hn hna _⟩
  | atCut _ _ _ h => cases h
  | above hπ hρ hS hP hw hr' =>
      subst hπ hρ
      cases hw with
      | cyclicMutBorrow h1 h2 h3 hw' =>
          subst h1
          cases h3
          exact ⟨_, _, hr₀, HwCorr.above_child hP h2 hr' rfl hw'⟩
      | base h1 _ => exact (hS h1).elim
      | _ => contradiction

theorem Env.hwrap_crl_back {ρ : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {vc₁ : Value}
    (hr : EnvRead (Ω.update i out) ρ (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs vc₁)) :
    ∃ σ vc, EnvRead Ω σ (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs vc) ∧
      HwCorr i P cur (.shrLoan false ℓ' βw cur) (σ ++ [PathElem.loan]) vc (ρ ++ [PathElem.loan]) vc₁ := by
  obtain ⟨σ, u, hc, hr₀⟩ := Env.hwrap_corr_back hl hcur hwrite hr
  cases hc with
  | same hn hna => exact ⟨σ, vc₁, hr₀, HwCorr.same_child hn hna _⟩
  | atCut _ _ _ h => cases h
  | above hπ hρ hS hP hw hr' =>
      subst hπ hρ
      cases hw with
      | cyclicResLoan h1 h2 h3 hw' =>
          subst h1
          cases h3
          exact ⟨_, _, hr₀, HwCorr.above_child hP h2 hr' rfl hw'⟩
      | base h1 _ => exact (hS h1).elim
      | _ => contradiction

/-- Forward transport of a place evaluation through the wrap: the walk crosses
    the inserted hidden loan with `enterSharedLoan`. -/
theorem PlaceEval.hwrap_fwd {Γ : BC.LftCtx} {π π_e : Path} {v w : Value} {Ps : Projs}
    {k : Capa} (h : PlaceEval Γ Ω π v Ps k w π_e) :
    k ≠ .mut → ∀ {ρ : Path} {v₁ : Value}, HwCorr i P cur (.shrLoan false ℓ' βw cur) π v ρ v₁ →
      ∃ w₁ ρ_e, Env.NestedPath i P π_e ρ_e ∧
        PlaceEval Γ (Ω.update i out) ρ v₁ Ps k w₁ ρ_e := by
  induction h with
  | base hP hv =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn _ => ⟨_, _, hn, .base hP rfl⟩)
        (fun hπ hS hPeq _ _ => ?_)
      subst hπ
      exact ⟨_, _, HwCorr.above_base hPeq hS, .base hP rfl⟩
  | derefShrBorrow hv hrl hk' _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun _ _ => ?_) (fun _ hS _ hw _ => ?_)
      · obtain ⟨ρ', u₁, hc', hr'⟩ := Env.hwrap_corr_fwd hl hcur hwrite hrl
        obtain ⟨ρ'', vl₁, hrl', hcc⟩ := HwCorr.shrLoan_fwd hc' hr'
        obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk hcc
        exact ⟨w₁, ρ_e, hne, .derefShrBorrow rfl hrl' hk' hp⟩
      · cases hw with
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hv hrb _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun _ _ => ?_) (fun _ hS _ hw _ => ?_)
      · obtain ⟨ρ', u₁, hc', hr'⟩ := Env.hwrap_corr_fwd hl hcur hwrite hrb
        obtain ⟨ρ'', vc₁, hrb', hcc⟩ := HwCorr.cmb_fwd hc' hr'
        obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk hcc
        exact ⟨w₁, ρ_e, hne, .cyclicMutLoan rfl hrb' hp⟩
      · cases hw with
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrow hv hP hk' hrl _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun _ _ => ?_) (fun _ hS _ hw _ => ?_)
      · obtain ⟨ρ', u₁, hc', hr'⟩ := Env.hwrap_corr_fwd hl hcur hwrite hrl
        obtain ⟨ρ'', vc₁, hrl', hcc⟩ := HwCorr.crl_fwd hc' hr'
        obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk hcc
        exact ⟨w₁, ρ_e, hne, .cyclicResBorrow rfl hP hk' hrl' hp⟩
      · cases hw with
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .ifThenElse rfl hp⟩
      · subst hπ
        cases hw with
        | ifThenElse h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .ifThenElse rfl hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .derefBox rfl hP hp⟩
      · subst hπ
        cases hw with
        | derefBox h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .derefBox rfl hP hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hk' _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .derefMutBorrow rfl hP hk' hp⟩
      · subst hπ
        cases hw with
        | derefMutBorrow h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .derefMutBorrow rfl hP hk' hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | derefPinnedMutBorrow hv hP hk' _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .derefPinnedMutBorrow rfl hP hk' hp⟩
      · subst hπ
        cases hw with
        | pinnedMutBorrow h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .derefPinnedMutBorrow rfl hP hk' hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | derefMutBorrowDerefCapa hv hP hk' hle _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .derefMutBorrowDerefCapa rfl hP hk' hle hp⟩
      · subst hπ
        cases hw with
        | derefMutBorrow h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .derefMutBorrowDerefCapa rfl hP hk' hle hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterSharedLoan hv hk' _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .enterSharedLoan rfl hk' hp⟩
      · subst hπ
        cases hw with
        | shrLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .enterSharedLoan rfl hk' hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterVirtualMutLoan hv hk' _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .enterVirtualMutLoan rfl hk' hp⟩
      · subst hπ
        cases hw with
        | virtualMutLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .enterVirtualMutLoan rfl hk' hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterFakeMutLoan hv _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .enterFakeMutLoan rfl hp⟩
      · subst hπ
        cases hw with
        | fakeMutLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .enterFakeMutLoan rfl hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterVirtualBottom hv _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .enterVirtualBottom rfl hp⟩
      · subst hπ
        cases hw with
        | bot h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .enterVirtualBottom rfl hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterDeadMutBorrow hv _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .enterDeadMutBorrow rfl hp⟩
      · subst hπ
        cases hw with
        | deadMutBorrow h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .enterDeadMutBorrow rfl hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterDeadShrBorrow hv _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .enterDeadShrBorrow rfl hp⟩
      · subst hπ
        cases hw with
        | deadShrBorrow h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .enterDeadShrBorrow rfl hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterActivatedResBorrow hv _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .enterActivatedResBorrow rfl hp⟩
      · subst hπ
        cases hw with
        | activatedResBorrow h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .enterActivatedResBorrow rfl hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterReservedLoan hv hk' _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .enterReservedLoan rfl hk' hp⟩
      · subst hπ
        cases hw with
        | resLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .enterReservedLoan rfl hk' hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | enterActivatedResLoan hv _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .enterActivatedResLoan rfl hp⟩
      · subst hπ
        cases hw with
        | activatedResLoan h1 h2 h3 hw' =>
            cases h1
            subst h3
            obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h2 hr rfl hw')
            exact ⟨w₁, ρ_e, hne, .enterActivatedResLoan rfl hp⟩
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ _ _ vs j _ _ _ hv hg hP _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .fieldTuple rfl hg hP hp⟩
      · subst hπ
        cases hw with
        | @fieldTuple _ _ _ _ c₁ _ j' _ _ h1 h2 h3 h4 hw' =>
            cases h1
            subst h4
            by_cases hj : j = j'
            · subst hj
              rw [hg] at h2
              cases h2
              obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h3 hr hg hw')
              refine ⟨w₁, ρ_e, hne, .fieldTuple rfl ?_ hP hp⟩
              simp [(List.getElem?_eq_some_iff.mp hg).1]
            · obtain ⟨w₁, ρ_e, hne, hp⟩ :=
                ih hk (HwCorr.above_other hPeq h3 (by simpa using hj))
              refine ⟨w₁, ρ_e, hne, .fieldTuple rfl ?_ hP hp⟩
              rw [List.getElem?_set_ne (Ne.symm hj)]
              exact hg
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ υs _ _ _ f _ _ _ hv hg hP _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .fieldAdt rfl hg hP hp⟩
      · subst hπ
        cases hw with
        | @fieldAdt _ _ _ _ c₁ _ _ _ _ _ _ _ _ _ f' _ _ h1 h2 h3 h4 hw' =>
            cases h1
            subst h4
            by_cases hj : f = f'
            · subst hj
              rw [hg] at h2
              cases h2
              obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h3 hr hg hw')
              refine ⟨w₁, ρ_e, hne, .fieldAdt rfl ?_ hP hp⟩
              simp [(List.getElem?_eq_some_iff.mp hg).1]
            · obtain ⟨w₁, ρ_e, hne, hp⟩ :=
                ih hk (HwCorr.above_other hPeq h3 (by simpa using hj))
              refine ⟨w₁, ρ_e, hne, .fieldAdt rfl ?_ hP hp⟩
              rw [List.getElem?_set_ne (Ne.symm hj)]
              exact hg
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *
  | @fieldVariants _ _ _ _ _ _ _ _ υs _ f _ _ _ hv hg hP _ ih =>
      intro hk ρ v₁ hc
      subst hv
      refine HwCorr.fwd_elim hk hc (fun hn hna => ?_) (fun hπ hS hPeq hw hr => ?_)
      · obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.same_child hn hna _)
        exact ⟨w₁, ρ_e, hne, .fieldVariants rfl hg hP hp⟩
      · subst hπ
        cases hw with
        | @fieldVariants _ _ _ _ c₁ _ _ _ _ _ f' _ _ h1 h2 h3 h4 hw' =>
            cases h1
            subst h4
            by_cases hj : f = f'
            · subst hj
              rw [hg] at h2
              cases h2
              obtain ⟨w₁, ρ_e, hne, hp⟩ := ih hk (HwCorr.above_child hPeq h3 hr hg hw')
              refine ⟨w₁, ρ_e, hne, .fieldVariants rfl ?_ hP hp⟩
              simp [(List.getElem?_eq_some_iff.mp hg).1]
            · obtain ⟨w₁, ρ_e, hne, hp⟩ :=
                ih hk (HwCorr.above_other hPeq h3 (by simpa using hj))
              refine ⟨w₁, ρ_e, hne, .fieldVariants rfl ?_ hP hp⟩
              rw [List.getElem?_set_ne (Ne.symm hj)]
              exact hg
        | base h1 _ => exact (hS h1).elim
        | _ => simp only [reduceCtorEq] at *

/-- Backward transport of a place evaluation through the wrap: the walk drops
    the `enterSharedLoan` step through the inserted hidden loan. -/
theorem PlaceEval.hwrap_back {Γ : BC.LftCtx} {ρ ρ_e : Path} {v₁ w₁ : Value} {Ps : Projs}
    {k : Capa}
    (hfreshB : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
      {α : Option Lifetime} {τ : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ) → ℓ ≠ ℓ')
    (h : PlaceEval Γ (Ω.update i out) ρ v₁ Ps k w₁ ρ_e) :
    ∀ {π : Path} {v : Value}, HwCorr i P cur (.shrLoan false ℓ' βw cur) π v ρ v₁ → EnvRead Ω π v →
      ∃ w π_e, (Env.NestedPath i P π_e ρ_e ∨ (π_e = ⟨i, P⟩ ∧ ρ_e = ⟨i, P⟩)) ∧
        PlaceEval Γ Ω π v Ps k w π_e := by
  induction h with
  | base hP hv =>
      intro π v hc _
      subst hv
      cases hc with
      | same hn _ => exact ⟨_, _, .inl hn, .base hP rfl⟩
      | atCut hπ hρ _ _ => exact ⟨_, _, .inr ⟨hπ, hρ⟩, .base hP rfl⟩
      | above hπ hρ hS hPeq _ _ =>
          subst hπ hρ
          exact ⟨_, _, .inl (HwCorr.above_base hPeq hS), .base hP rfl⟩
  | derefShrBorrow hv hrl hk' _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same _ _ =>
          obtain ⟨σ, vl, hrl0, hcc⟩ :=
            Env.hwrap_shrLoan_back hl hcur hwrite hrl (.inr (hfreshB hrd))
          obtain ⟨w, π_e, hne, hp⟩ := ih hcc (EnvRead.hw_child hrl0 rfl)
          exact ⟨w, π_e, hne, .derefShrBorrow rfl hrl0 hk' hp⟩
      | atCut _ _ _ h => cases h
      | above _ _ hS _ hw _ =>
          cases hw with
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | cyclicMutLoan hv hrb _ ih =>
      intro π v hc _
      subst hv
      cases hc with
      | same _ _ =>
          obtain ⟨σ, vc, hrb0, hcc⟩ := Env.hwrap_cmb_back hl hcur hwrite hrb
          obtain ⟨w, π_e, hne, hp⟩ := ih hcc (EnvRead.hw_child hrb0 rfl)
          exact ⟨w, π_e, hne, .cyclicMutLoan rfl hrb0 hp⟩
      | atCut _ _ _ h => cases h
      | above _ _ hS _ hw _ =>
          cases hw with
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | cyclicResBorrow hv hP hk' hrl _ ih =>
      intro π v hc _
      subst hv
      cases hc with
      | same _ _ =>
          obtain ⟨σ, vc, hrl0, hcc⟩ := Env.hwrap_crl_back hl hcur hwrite hrl
          obtain ⟨w, π_e, hne, hp⟩ := ih hcc (EnvRead.hw_child hrl0 rfl)
          exact ⟨w, π_e, hne, .cyclicResBorrow rfl hP hk' hrl0 hp⟩
      | atCut _ _ _ h => cases h
      | above _ _ hS _ hw _ =>
          cases hw with
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .ifThenElse rfl hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | ifThenElse h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .ifThenElse rfl hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .derefBox rfl hP hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | derefBox h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .derefBox rfl hP hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hk' _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .derefMutBorrow rfl hP hk' hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | derefMutBorrow h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .derefMutBorrow rfl hP hk' hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | derefPinnedMutBorrow hv hP hk' _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .derefPinnedMutBorrow rfl hP hk' hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | pinnedMutBorrow h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .derefPinnedMutBorrow rfl hP hk' hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | derefMutBorrowDerefCapa hv hP hk' hle _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .derefMutBorrowDerefCapa rfl hP hk' hle hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | derefMutBorrow h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .derefMutBorrowDerefCapa rfl hP hk' hle hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | enterSharedLoan hv hk' _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .enterSharedLoan rfl hk' hp⟩
      | atCut hπ hρ hv' hv₁ =>
          subst hπ hρ
          injection hv₁ with _ _ _ h4
          subst h4 hv'
          exact ih (.same HwCorr.cut_inner.1 HwCorr.cut_inner.2) hrd
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | shrLoan h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .enterSharedLoan rfl hk' hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | enterVirtualMutLoan hv hk' _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .enterVirtualMutLoan rfl hk' hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | virtualMutLoan h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .enterVirtualMutLoan rfl hk' hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | enterFakeMutLoan hv _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .enterFakeMutLoan rfl hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | fakeMutLoan h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .enterFakeMutLoan rfl hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | enterVirtualBottom hv _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .enterVirtualBottom rfl hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | bot h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .enterVirtualBottom rfl hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | enterDeadMutBorrow hv _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .enterDeadMutBorrow rfl hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | deadMutBorrow h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .enterDeadMutBorrow rfl hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | enterDeadShrBorrow hv _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .enterDeadShrBorrow rfl hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | deadShrBorrow h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .enterDeadShrBorrow rfl hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | enterActivatedResBorrow hv _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .enterActivatedResBorrow rfl hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | activatedResBorrow h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .enterActivatedResBorrow rfl hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | enterReservedLoan hv hk' _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .enterReservedLoan rfl hk' hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | resLoan h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .enterReservedLoan rfl hk' hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | enterActivatedResLoan hv _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd rfl)
          exact ⟨w, π_e, hne, .enterActivatedResLoan rfl hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | activatedResLoan h1 h2 h3 hw' =>
              subst h1
              cases h3
              obtain ⟨w, π_e, hne, hp⟩ :=
                ih (HwCorr.above_child hPeq h2 hr rfl hw') (EnvRead.hw_child hrd rfl)
              exact ⟨w, π_e, hne, .enterActivatedResLoan rfl hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ _ _ vs j _ _ _ hv hg hP _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd hg)
          exact ⟨w, π_e, hne, .fieldTuple rfl hg hP hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | @fieldTuple _ _ _ _ c₁ _ j' _ _ h1 h2 h3 h4 hw' =>
              subst h1
              cases h4
              by_cases hj : j = j'
              · subst hj
                simp [(List.getElem?_eq_some_iff.mp h2).1] at hg
                subst hg
                obtain ⟨w, π_e, hne, hp⟩ :=
                  ih (HwCorr.above_child hPeq h3 hr h2 hw') (EnvRead.hw_child hrd h2)
                exact ⟨w, π_e, hne, .fieldTuple rfl h2 hP hp⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hg
                obtain ⟨w, π_e, hne, hp⟩ :=
                  ih (HwCorr.above_other hPeq h3 (by simpa using hj)) (EnvRead.hw_child hrd hg)
                exact ⟨w, π_e, hne, .fieldTuple rfl hg hP hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ υs _ _ _ f _ _ _ hv hg hP _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd hg)
          exact ⟨w, π_e, hne, .fieldAdt rfl hg hP hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | @fieldAdt _ _ _ _ c₁ _ _ _ _ _ _ _ _ _ f' _ _ h1 h2 h3 h4 hw' =>
              subst h1
              cases h4
              by_cases hj : f = f'
              · subst hj
                simp [(List.getElem?_eq_some_iff.mp h2).1] at hg
                subst hg
                obtain ⟨w, π_e, hne, hp⟩ :=
                  ih (HwCorr.above_child hPeq h3 hr h2 hw') (EnvRead.hw_child hrd h2)
                exact ⟨w, π_e, hne, .fieldAdt rfl h2 hP hp⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hg
                obtain ⟨w, π_e, hne, hp⟩ :=
                  ih (HwCorr.above_other hPeq h3 (by simpa using hj)) (EnvRead.hw_child hrd hg)
                exact ⟨w, π_e, hne, .fieldAdt rfl hg hP hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *
  | @fieldVariants _ _ _ _ _ _ _ _ υs _ f _ _ _ hv hg hP _ ih =>
      intro π v hc hrd
      subst hv
      cases hc with
      | same hn hna =>
          obtain ⟨w, π_e, hne, hp⟩ :=
            ih (HwCorr.same_child hn hna _) (EnvRead.hw_child hrd hg)
          exact ⟨w, π_e, hne, .fieldVariants rfl hg hP hp⟩
      | atCut _ _ _ h => cases h
      | above hπ hρ hS hPeq hw hr =>
          subst hπ hρ
          cases hw with
          | @fieldVariants _ _ _ _ c₁ _ _ _ _ _ f' _ _ h1 h2 h3 h4 hw' =>
              subst h1
              cases h4
              by_cases hj : f = f'
              · subst hj
                simp [(List.getElem?_eq_some_iff.mp h2).1] at hg
                subst hg
                obtain ⟨w, π_e, hne, hp⟩ :=
                  ih (HwCorr.above_child hPeq h3 hr h2 hw') (EnvRead.hw_child hrd h2)
                exact ⟨w, π_e, hne, .fieldVariants rfl h2 hP hp⟩
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hg
                obtain ⟨w, π_e, hne, hp⟩ :=
                  ih (HwCorr.above_other hPeq h3 (by simpa using hj)) (EnvRead.hw_child hrd hg)
                exact ⟨w, π_e, hne, .fieldVariants rfl hg hP hp⟩
          | base h1 _ => exact (hS h1).elim
          | _ => simp only [reduceCtorEq] at *

end HwWalk

private theorem Value.hwrap_loanId_mem {v : Value} {ℓ : LoanId}
    (h : v.loanId = some ℓ) : ℓ ∈ v.loanSet := by
  rcases Value.loanId_eq_some_iff.mp h with
    ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, c, rfl⟩ |
    ⟨res, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, c, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

theorem HasType.hwrap_congr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v v' : Value} {τ : BC.Ty} (heq : v'.toBC = v.toBC)
    (h : HasType D Δ Γ Α v τ) : HasType D Δ Γ Α v' τ := by
  unfold HasType at *
  rw [heq]
  exact h

theorem CompatType.hwrap_congr {D : BC.DeclCtx} {v v' : Value} {τ : BC.Ty}
    (heq : v'.toBC = v.toBC) (h : CompatType D v τ) : CompatType D v' τ := by
  unfold CompatType at *
  rw [heq]
  exact h

/-- **Well-formedness survives the hidden-loan wrap**, wherever the wrapped
    value sits — including inside the retained content of dead and cyclic
    borrows. The caller supplies the binding-local facts (`hwfOut`, `halOut`);
    every cross-value obligation of `Env.WellFormed` is transported here. -/
theorem Env.WellFormedAndLive.hwrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : Binder} {P : PathElems} {root cur out : Value}
    {ℓ' : LoanId} {βw : Option Lifetime}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hcur : Read root P cur)
    (hwrite : Write root P (.shrLoan false ℓ' βw cur) out)
    (hfresh : ℓ' ∉ Ω.loanSet)
    (hwfOut : out.WellFormed D Δ (Env.hctx Γ Ω) ∅)
    (halOut : out.AllValidLifetimes (Γ.extend Ω.hidden [])) :
    Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by
    unfold Env.lookup
    rw [hget]
    rfl
  have hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    id (EnvWrite.hctx_eq (π := ⟨i, P⟩) (.base hl hwrite rfl) (.base hl hcur)
      (by simp only [Value.folds]))
  have hhid : Γ.extend (Ω.update i out).hidden [] = Γ.extend Ω.hidden [] := by
    rw [EnvWrite.hidden_eq (π := ⟨i, P⟩) (.base hl hwrite rfl) (.base hl hcur)
      (by simp only [Value.hidden])]
  have hmem : ∀ {p}, p ∈ (Ω.update i out).bindings → p ∈ Ω.bindings ∨ p = (b, out) := by
    intro p hp
    rw [Env.bindings_update _ _ _ hget] at hp
    exact List.mem_or_eq_of_mem_set hp
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMbH := ?_
      mbToMlH := ?_
      cmlToCmbH := ?_
      cmbToCmlH := ?_
      rlToRbH := ?_
      rbToRlH := ?_
      crlToCrbH := ?_
      crbToCrlH := ?_
      loanUnique := ?_
      borrowUnique := ?_
      sbToSlH := ?_
      symbolicAgreement := ?_
      symbolicConditionalAgreement := ?_
      conditionalAgreement := ?_
      allLive := ?_ }
  · rw [hW]
    intro p hp
    rcases hmem hp with h | rfl
    · exact hwf.bindingsWf p h
    · exact hwfOut
  · rw [hW]
    intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hb, hrel⟩ := hwf.mlToMbH hr₀
    rcases hb with hb | ⟨τ_c, hb⟩
    · obtain ⟨ρ, c', hb'⟩ := Env.hwrap_mutBorrow_forward hl hcur hwrite hb
      exact ⟨ρ, α_b₀, α_b, τ_p_0, τ_p, c', .inl hb', hrel⟩
    · obtain ⟨ρ, c', hb'⟩ := Env.hwrap_pinnedMutBorrow_forward hl hcur hwrite hb
      exact ⟨ρ, α_b₀, α_b, τ_p_0, τ_p, c', .inr ⟨τ_c, hb'⟩, hrel⟩
  · rw [hW]
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hr
    obtain ⟨π, c, hr₀⟩ := Env.hwrap_mutBorrow_origin hl hcur hwrite hr
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl', hrel⟩ := hwf.mbToMlH hr₀
    obtain ⟨ρ, -, hl''⟩ := Env.hwrap_leaf_forward hl hcur hwrite hl'
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    exact ⟨ρ, vis, α_l₀, α_l, τ_f, τs, hl'', hrel⟩
  · rw [hW]
    intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hty⟩ := hwf.cmlToCmbH hr₀
    obtain ⟨ρ, c', hb', heq⟩ := Env.hwrap_cyclicMutBorrow_forward hl hcur hwrite hb
    exact ⟨ρ, β, τ_p_0, τ_p, τ_c_0, τ_c, c', hb', hty.hwrap_congr heq⟩
  · rw [hW]
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨π, c, hr₀, heq⟩ := Env.hwrap_cyclicMutBorrow_origin hl hcur hwrite hr
    obtain ⟨π_l, vis, α, τ_f, τs, hl', hty⟩ := hwf.cmbToCmlH hr₀
    obtain ⟨ρ, -, hl''⟩ := Env.hwrap_leaf_forward hl hcur hwrite hl'
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    exact ⟨ρ, vis, α, τ_f, τs, hl'', hty.hwrap_congr heq⟩
  · rw [hW]
    intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨π, c, hr₀⟩ := Env.hwrap_resLoan_origin hl hcur hwrite hr
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b₀, τ_f_b, τ_s_b, hb, h₁, h₂⟩ := hwf.rlToRbH hr₀
    obtain ⟨ρ, -, hb'⟩ := Env.hwrap_leaf_forward hl hcur hwrite hb
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    exact ⟨ρ, res_b, α_b, β_b, τ_p_b, τ_f_b₀, τ_f_b, τ_s_b, hb', h₁, h₂⟩
  · rw [hW]
    intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b₀ τ_f_b τ_s_b hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hl', h₁, h₂⟩ :=
      hwf.rbToRlH hr₀
    obtain ⟨ρ, c', hl''⟩ := Env.hwrap_resLoan_forward hl hcur hwrite hl'
    exact ⟨ρ, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, c', hl'', h₁, h₂⟩
  · rw [hW]
    intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨π, c, hr₀, heq⟩ := Env.hwrap_cyclicResLoan_origin hl hcur hwrite hr
    obtain ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hb, hty, hsub⟩ := hwf.crlToCrbH hr₀
    obtain ⟨ρ, -, hb'⟩ := Env.hwrap_leaf_forward hl hcur hwrite hb
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    exact ⟨ρ, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hb', hty.hwrap_congr heq, hsub⟩
  · rw [hW]
    intro π_b ℓ Α_c β₀ β_b τ_f_b₀ τ_f_b τ_p τ_s_b hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hl', hty, hsub⟩ := hwf.crbToCrlH hr₀
    obtain ⟨ρ, c', hl'', heq⟩ := Env.hwrap_cyclicResLoan_forward hl hcur hwrite hl'
    exact ⟨ρ, vis, β_l, τ_f_l, τ_s_l, c', hl'', hty.hwrap_congr heq, hsub⟩
  · intro π π' ℓ v v' hr hr' hv hv'
    have hside : ∀ {ρ : Path} {w : Value}, EnvRead (Ω.update i out) ρ w →
        w.loanId = some ℓ →
        (ρ = ⟨i, P⟩ ∧ ℓ = ℓ') ∨
        ∃ π₀ w₀, Env.NestedPath i P π₀ ρ ∧ EnvRead Ω π₀ w₀ ∧ w₀.loanId = some ℓ := by
      intro ρ w hr hw
      rcases Env.hwrap_origin hl hcur hwrite hr with
        ⟨hρ, rfl⟩ | ⟨π₀, w₀, hπ, hr₀, rfl | ⟨S, hS, -, hwS⟩⟩
      · simp only [Value.loanId, Option.some.injEq] at hw
        exact .inl ⟨hρ, hw.symm⟩
      · exact .inr ⟨π₀, w, hπ, hr₀, hw⟩
      · exact .inr ⟨π₀, w₀, hπ, hr₀, (hwS.hwrap_loanId hS).symm.trans hw⟩
    have hnot : ∀ {π₀ : Path} {w₀ : Value}, EnvRead Ω π₀ w₀ → w₀.loanId = some ℓ' →
        False := fun hr₀ hw₀ => hfresh (hr₀.loanSet_subset (Value.hwrap_loanId_mem hw₀))
    rcases hside hr hv with ⟨rfl, rfl⟩ | ⟨π₀, w₀, hπ, hr₀, hw₀⟩
    · rcases hside hr' hv' with ⟨rfl, -⟩ | ⟨π₀', w₀', -, hr₀', hw₀'⟩
      · rfl
      · exact (hnot hr₀' hw₀').elim
    · rcases hside hr' hv' with ⟨-, rfl⟩ | ⟨π₀', w₀', hπ', hr₀', hw₀'⟩
      · exact (hnot hr₀ hw₀).elim
      · have he := hwf.loanUnique hr₀ hr₀' hw₀ hw₀'
        subst he
        exact hπ'.functional hπ
  · intro π π' ℓ v v' hr hr' hv hv'
    have hside : ∀ {ρ : Path} {w : Value}, EnvRead (Ω.update i out) ρ w →
        w.mutBorrowId = some ℓ →
        ∃ π₀ w₀, Env.NestedPath i P π₀ ρ ∧ EnvRead Ω π₀ w₀ ∧
          w₀.mutBorrowId = some ℓ := by
      intro ρ w hr hw
      rcases Env.hwrap_origin hl hcur hwrite hr with
        ⟨-, rfl⟩ | ⟨π₀, w₀, hπ, hr₀, rfl | ⟨S, hS, -, hwS⟩⟩
      · simp [Value.mutBorrowId] at hw
      · exact ⟨π₀, w, hπ, hr₀, hw⟩
      · exact ⟨π₀, w₀, hπ, hr₀, (hwS.hwrap_mutBorrowId hS).symm.trans hw⟩
    obtain ⟨π₀, w₀, hπ, hr₀, hw₀⟩ := hside hr hv
    obtain ⟨π₀', w₀', hπ', hr₀', hw₀'⟩ := hside hr' hv'
    have he := hwf.borrowUnique hr₀ hr₀' hw₀ hw₀'
    subst he
    exact hπ'.functional hπ
  · rw [hW]
    intro π_b ℓ α₀ τ₀ α τ hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    obtain ⟨π_l, vis, β, v_l, hl', hle, hss⟩ := hwf.sbToSlH hr₀
    obtain ⟨ρ, c', hl'', hrel⟩ := Env.hwrap_shrLoan_forward hl hcur hwrite hl'
    refine ⟨ρ, vis, β, c', hl'', hle, ?_⟩
    rcases hrel with rfl | ⟨S, hrS, hwS⟩
    · exact hss
    · exact hss.hwrap hrS hwS
  · intro π π' s vis vis' v_lit v'_lit hr hr'
    obtain ⟨π₀, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    obtain ⟨π₀', -, hr₀'⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr'
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    exact hwf.symbolicAgreement hr₀ hr₀'
  · intro π π' s v_lit vis b v τ_i_0 τ hr hr'
    obtain ⟨π₀, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    obtain ⟨π₀', c, -, hr₀'⟩ := Env.hwrap_ifThenElse_origin hl hcur hwrite hr'
    exact hwf.symbolicConditionalAgreement hr₀ hr₀'
  · intro π π' s b b' v v' τ_i_0 τ τ'_i_0 τ' hr hr'
    obtain ⟨π₀, c, -, hr₀⟩ := Env.hwrap_ifThenElse_origin hl hcur hwrite hr
    obtain ⟨π₀', c', -, hr₀'⟩ := Env.hwrap_ifThenElse_origin hl hcur hwrite hr'
    exact hwf.conditionalAgreement hr₀ hr₀'
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hhid]
    intro p hp
    rcases hmem hp with h | rfl
    · exact Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive p h)
    · exact halOut

end BorrowCheck.LLBCA

end
