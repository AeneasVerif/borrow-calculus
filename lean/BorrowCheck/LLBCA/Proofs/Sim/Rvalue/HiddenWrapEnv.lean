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
  | _ =>
      subst_vars
      rfl

/-- A nonempty write keeps the mutable-borrow identifier of the node it
    enters. -/
theorem Write.hwrap_mutBorrowId {w w' new : Value} {S : PathElems}
    (hw : Write w S new w') (hS : S ≠ []) : w'.mutBorrowId = w.mutBorrowId := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | _ =>
      subst_vars
      rfl

/-! #### Node-by-node inversions of a nonempty wrap -/

section Inversions

variable {S : PathElems} {cur w w' c c' : Value} {ℓ' : LoanId} {βw : Option Lifetime}

theorem Write.hwrap_mutBorrow_source {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value}
    (hw : Write (.mutBorrow ℓ α₀ α τ_p c) S (.shrLoan false ℓ' βw cur) w')
    (hS : S ≠ []) : ∃ c', w' = .mutBorrow ℓ α₀ α τ_p c' := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | derefMutBorrow hv hp hout hi =>
      cases hv
      exact ⟨_, hout⟩
  | _ => simp_all

theorem Write.hwrap_mutBorrow_target {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value}
    (hw : Write w S (.shrLoan false ℓ' βw cur) (.mutBorrow ℓ α₀ α τ_p c'))
    (hS : S ≠ []) : ∃ c, w = .mutBorrow ℓ α₀ α τ_p c := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | derefMutBorrow hv hp hout hi =>
      cases hout
      exact ⟨_, hv⟩
  | _ => simp_all

theorem Write.hwrap_cyclicMutBorrow_source {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value}
    (hw : Write (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) S (.shrLoan false ℓ' βw cur) w')
    (hr : Read (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) S cur) (hS : S ≠ []) :
    ∃ c', w' = .cyclicMutBorrow ℓ Α_c β τ_p τ_c c' ∧ c'.toBC = c.toBC := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | cyclicMutBorrow hv hp hout hi =>
      cases hv
      subst hp
      exact ⟨_, hout, hi.toBC_congr (hr.after_child rfl) (by simp only [Value.toBC])⟩
  | _ => simp_all

theorem Write.hwrap_cyclicMutBorrow_target {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value}
    (hw : Write w S (.shrLoan false ℓ' βw cur) (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c'))
    (hr : Read w S cur) (hS : S ≠ []) :
    ∃ c, w = .cyclicMutBorrow ℓ Α_c β τ_p τ_c c ∧ c'.toBC = c.toBC := by
  cases hw with
  | base hS' _ => exact (hS hS').elim
  | cyclicMutBorrow hv hp hout hi =>
      cases hout
      subst hv hp
      exact ⟨_, rfl, hi.toBC_congr (hr.after_child rfl) (by simp only [Value.toBC])⟩
  | _ => simp_all

theorem Write.hwrap_resLoan_source {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value}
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
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value}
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
    {τ_f : BC.Value} {τs : List BC.Value}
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
    {τ_f : BC.Value} {τs : List BC.Value}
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

theorem Write.hwrap_ifThenElse_target {s : SymbolId} {b : Bool} {τ : BC.Value}
    (hw : Write w S (.shrLoan false ℓ' βw cur) (.ifThenElse s b c' τ))
    (hS : S ≠ []) : ∃ c, w = .ifThenElse s b c τ := by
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

private theorem SharedSubtypeVT.hwrap_combine {Γ : BC.LftCtx} {c : Value} {τ : BC.Value}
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

private theorem SharedSubtypeVT.hwrap_aux {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {S : PathElems} {v' : Value}, S ≠ [] → Read v S cur →
      Write v S (.shrLoan false ℓ' βw cur) v' → SharedSubtypeVT D Δ Γ v' τ := by
  induction h with
  | lit hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp_all
  | var hv hτ hc =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | var hv' hp hout hi =>
          cases hv'
          exact .var hout hτ hc
      | _ => simp_all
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
      | _ => simp_all
  | cyclicMutBorrow hv hτ hge hcompat hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | cyclicMutBorrow hv' hp hout hi =>
          cases hv'
          exact .cyclicMutBorrow hout hτ hge hcompat hsub
      | _ => simp_all
  | deadMutBorrow hv hτ hge hcompat hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadMutBorrow hv' hp hout hi =>
          cases hv'
          exact .deadMutBorrow hout hτ hge hcompat hsub
      | _ => simp_all
  | deadMutBorrowSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadMutBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .deadMutBorrowSkip hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all
  | shrBorrow hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp_all
  | deadShrBorrow hv hτ hge hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadShrBorrow hv' hp hout hi =>
          cases hv'
          exact .deadShrBorrow hout hτ hge hsub
      | _ => simp_all
  | deadShrBorrowSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | deadShrBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .deadShrBorrowSkip hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all
  | mutLoan hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp_all
  | virtualMutLoan hv hle hmem hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | virtualMutLoan hv' hp hout hi =>
          cases hv'
          exact .virtualMutLoan hout hle hmem hsub
      | _ => simp_all
  | cyclicMutLoan hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp_all
  | fakeMutLoan hv hτ hle hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | fakeMutLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .fakeMutLoan hout hτ hle (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all
  | virtualMutLoanSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | virtualMutLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .virtualMutLoanSkip hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all
  | fakeMutLoanSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | fakeMutLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .fakeMutLoanSkip hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all
  | shrLoan hv hτ hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | shrLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .shrLoan hout hτ (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all
  | resBorrow hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp_all
  | cyclicResBorrow hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp_all
  | activatedResBorrow hv hτ hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResBorrow hout hτ (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all
  | activatedResBorrowSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResBorrow hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResBorrowSkip hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all
  | resBorrowDeadRight hτ _ ih =>
      intro S v' hS hr hw
      exact .resBorrowDeadRight hτ (ih hS hr hw)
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
      | _ => simp_all
  | cyclicResLoan hv hle hmem hsub =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | cyclicResLoan hv' hp hout hi =>
          cases hv'
          exact .cyclicResLoan hout hle hmem hsub
      | _ => simp_all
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
      | _ => simp_all
  | activatedResLoanSkip hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | activatedResLoan hv' hp hout hi =>
          cases hv'
          subst hp
          exact .activatedResLoanSkip hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all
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
      | _ => simp_all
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
      | _ => simp_all
  | botBot hv hτ hc =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | bot hv' hp hout hi =>
          cases hv'
          exact .botBot hout hτ hc
      | _ => simp_all
  | botEnter hv hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | bot hv' hp hout hi =>
          cases hv'
          subst hp
          exact .botEnter hout (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all
  | bot hτ hc =>
      intro S v' hS hr hw
      refine .bot hτ ?_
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
      | _ => simp_all
  | mutLoanRight hτ _ ih =>
      intro S v' hS hr hw
      exact .mutLoanRight hτ (ih hS hr hw)
  | shrLoanRight hτ _ ih =>
      intro S v' hS hr hw
      exact .shrLoanRight hτ (ih hS hr hw)
  | mutBorrowDeadRight hτ hdead hc =>
      intro S v' hS hr hw
      refine .mutBorrowDeadRight hτ hdead ?_
      simpa only [CompatType, hwrap_toBC hr hw] using hc
  | shrBorrowDeadRight hτ hdead hc =>
      intro S v' hS hr hw
      refine .shrBorrowDeadRight hτ hdead ?_
      simpa only [CompatType, hwrap_toBC hr hw] using hc
  | adt hv hτ hD hlenα hlenτ hcompτ hn hf hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldAdt _ _ _ υ_f υ' _ _ _ _ _ υs i _ Pi hv' hget hp hout hi =>
          cases hv'
          subst hp hout
          obtain ⟨hi', hgeti⟩ := List.getElem?_eq_some_iff.mp hget
          refine .adt rfl hτ hD hlenα hlenτ hcompτ hn hf (by simpa using hlen)
            (fun j hj hj' => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            have hin := hall j hi' hj'
            have ihj := @ih j hi' hj'
            simp only [hgeti] at hin ihj
            exact hwrap_combine hin ihj
              (hr.after_child (by simp [Value.childAt, hget])) hi
          · simp only [List.getElem_set_ne (fun h => hji h.symm)]
            exact hall j (by simpa using hj) hj'
      | _ => simp_all
  | cons hv hτ hlenτ hcompτ hlen hall ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | @fieldAdt _ _ _ υ_f υ' _ _ _ _ _ υs i _ Pi hv' hget hp hout hi =>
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
      | _ => simp_all
  | symbolicElim hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp_all
  | symbolicSubtype hv =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | _ => simp_all
  | ifThenElseTrue hv hτ hin hc hwfτ ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | ifThenElse hv' hp hout hi =>
          cases hv'
          subst hp
          exact .ifThenElseTrue hout hτ (hwrap_combine hin ih (hr.after_child rfl) hi) hc hwfτ
      | _ => simp_all
  | ifThenElseFalse hv hτ hc hwfτ hin ih =>
      intro S v' hS hr hw
      subst hv
      cases hw with
      | base hS' _ => exact (hS hS').elim
      | ifThenElse hv' hp hout hi =>
          cases hv'
          subst hp
          exact .ifThenElseFalse hout hτ hc hwfτ (hwrap_combine hin ih (hr.after_child rfl) hi)
      | _ => simp_all

/-- Shared subtyping is insensitive to a hidden shared loan wrapped anywhere
    inside the value. -/
theorem SharedSubtypeVT.hwrap {Γ : BC.LftCtx} {v v' : Value} {τ : BC.Value}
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
    {α : Option Lifetime} {τ_p : BC.Value} {c' : Value}
    (hr : EnvRead (Ω.update i out) ρ (.mutBorrow ℓ α₀ α τ_p c')) :
    ∃ π c, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p c) := by
  rcases Env.hwrap_origin hl hcur hwrite hr with
    ⟨-, h⟩ | ⟨π, w₀, -, hr₀, h | ⟨S, hS, -, hw⟩⟩
  · cases h
  · subst h
    exact ⟨π, c', hr₀⟩
  · obtain ⟨c, rfl⟩ := hw.hwrap_mutBorrow_target hS
    exact ⟨π, c, hr₀⟩

theorem Env.hwrap_mutBorrow_forward {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p c)) :
    ∃ ρ c', EnvRead (Ω.update i out) ρ (.mutBorrow ℓ α₀ α τ_p c') := by
  obtain ⟨ρ, w', -, hr', rfl | ⟨S, hS, -, hw⟩⟩ := Env.hwrap_forward hl hcur hwrite hr
  · exact ⟨ρ, c, hr'⟩
  · obtain ⟨c', rfl⟩ := hw.hwrap_mutBorrow_source hS
    exact ⟨ρ, c', hr'⟩

theorem Env.hwrap_cyclicMutBorrow_origin {ρ : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {c' : Value}
    (hr : EnvRead (Ω.update i out) ρ (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c')) :
    ∃ π c, EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) ∧ c'.toBC = c.toBC := by
  rcases Env.hwrap_origin hl hcur hwrite hr with
    ⟨-, h⟩ | ⟨π, w₀, -, hr₀, h | ⟨S, hS, hrS, hw⟩⟩
  · cases h
  · subst h
    exact ⟨π, c', hr₀, rfl⟩
  · obtain ⟨c, rfl, heq⟩ := hw.hwrap_cyclicMutBorrow_target hrS hS
    exact ⟨π, c, hr₀, heq⟩

theorem Env.hwrap_cyclicMutBorrow_forward {π : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {c : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c)) :
    ∃ ρ c', EnvRead (Ω.update i out) ρ (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c') ∧
      c'.toBC = c.toBC := by
  obtain ⟨ρ, w', -, hr', rfl | ⟨S, hS, hrS, hw⟩⟩ := Env.hwrap_forward hl hcur hwrite hr
  · exact ⟨ρ, c, hr', rfl⟩
  · obtain ⟨c', rfl, heq⟩ := hw.hwrap_cyclicMutBorrow_source hrS hS
    exact ⟨ρ, c', hr', heq⟩

theorem Env.hwrap_resLoan_origin {ρ : Path} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    {τs : List BC.Value} {c' : Value}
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
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    {τs : List BC.Value} {c : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs)) :
    ∃ ρ c', EnvRead (Ω.update i out) ρ (.resLoan res ℓ α₀ α τ_p c' vis β₀ β τ_f τs) := by
  obtain ⟨ρ, w', -, hr', rfl | ⟨S, hS, -, hw⟩⟩ := Env.hwrap_forward hl hcur hwrite hr
  · exact ⟨ρ, c, hr'⟩
  · obtain ⟨c', rfl⟩ := hw.hwrap_resLoan_source hS
    exact ⟨ρ, c', hr'⟩

theorem Env.hwrap_cyclicResLoan_origin {ρ : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {c' : Value}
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
    {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {c : Value}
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

theorem Env.hwrap_ifThenElse_origin {ρ : Path} {s : SymbolId} {b : Bool}
    {τ : BC.Value} {c' : Value}
    (hr : EnvRead (Ω.update i out) ρ (.ifThenElse s b c' τ)) :
    ∃ π c, Env.NestedPath i P π ρ ∧ EnvRead Ω π (.ifThenElse s b c τ) := by
  rcases Env.hwrap_origin hl hcur hwrite hr with
    ⟨-, h⟩ | ⟨π, w₀, hπ, hr₀, h | ⟨S, hS, -, hw⟩⟩
  · cases h
  · subst h
    exact ⟨π, c', hπ, hr₀⟩
  · obtain ⟨c, rfl⟩ := hw.hwrap_ifThenElse_target hS
    exact ⟨π, c, hπ, hr₀⟩

end EnvLevel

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
    {Α : BC.LftSet} {v v' : Value} {τ : BC.Value} (heq : v'.toBC = v.toBC)
    (h : HasType D Δ Γ Α v τ) : HasType D Δ Γ Α v' τ := by
  unfold HasType at *
  rw [heq]
  exact h

theorem CompatType.hwrap_congr {D : BC.DeclCtx} {v v' : Value} {τ : BC.Value}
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
    (hwfOut : out.WellFormed D Δ Γ ∅) (halOut : out.AllValidLifetimes Γ) :
    Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by
    unfold Env.lookup
    rw [hget]
    rfl
  have hmem : ∀ {p}, p ∈ (Ω.update i out).bindings → p ∈ Ω.bindings ∨ p = (b, out) := by
    intro p hp
    rw [Env.bindings_update _ _ _ hget] at hp
    exact List.mem_or_eq_of_mem_set hp
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      -- TODO(proof): transport `Env.CyclicSetJustified` across the hidden-loan
      -- wrap. The anchors and the visible justifying shared loans relocate by
      -- `Env.hwrap_leaf_forward` / `Env.hwrap_shrLoan_forward`, but the place
      -- evaluation from inside the shared loan needs a `PlaceEval` relocation
      -- along `Env.NestedPath` that crosses the inserted hidden `SL` with
      -- `enterSharedLoan` (allowed since the capability is `deref`). The same
      -- missing lemma blocks `wf_reservedBorrow_relocate`. No rule or
      -- invariant change is involved.
      cyclicSetJustified := sorry
      -- TODO(proof): the converse for `cyclicSetComplete`: a walk of the
      -- wrapped environment comes back to one of `Ω` by dropping the
      -- `enterSharedLoan` step through the inserted hidden `SL` (paths related
      -- by `Env.NestedPath`), ending at the origin anchor
      -- (`Env.hwrap_leaf_origin`). Only this proof lemma is missing.
      cyclicSetComplete := sorry
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      symbolicAgreement := ?_
      symbolicConditionalAgreement := ?_
      conditionalAgreement := ?_
      allLive := ?_ }
  · intro p hp
    rcases hmem hp with h | rfl
    · exact hwf.bindingsWf p h
    · exact hwfOut
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hb, hrel⟩ := hwf.mlToMb hr₀
    obtain ⟨ρ, c', hb'⟩ := Env.hwrap_mutBorrow_forward hl hcur hwrite hb
    exact ⟨ρ, α_b₀, α_b, τ_p, c', hb', hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hr
    obtain ⟨π, c, hr₀⟩ := Env.hwrap_mutBorrow_origin hl hcur hwrite hr
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl', hrel⟩ := hwf.mbToMl hr₀
    obtain ⟨ρ, -, hl''⟩ := Env.hwrap_leaf_forward hl hcur hwrite hl'
      (fun e => by cases e with | _ => rfl)
    exact ⟨ρ, vis, α_l₀, α_l, τ_f, τs, hl'', hrel⟩
  · intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hb, hty⟩ := hwf.cmlToCmb hr₀
    obtain ⟨ρ, c', hb', heq⟩ := Env.hwrap_cyclicMutBorrow_forward hl hcur hwrite hb
    exact ⟨ρ, β, τ_p, τ_c, c', hb', hty.hwrap_congr heq⟩
  · intro π_b ℓ Α_c β τ_p τ_c v_c hr
    obtain ⟨π, c, hr₀, heq⟩ := Env.hwrap_cyclicMutBorrow_origin hl hcur hwrite hr
    obtain ⟨π_l, vis, α, τ_f, τs, hl', hty⟩ := hwf.cmbToCml hr₀
    obtain ⟨ρ, -, hl''⟩ := Env.hwrap_leaf_forward hl hcur hwrite hl'
      (fun e => by cases e with | _ => rfl)
    exact ⟨ρ, vis, α, τ_f, τs, hl'', hty.hwrap_congr heq⟩
  · intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨π, c, hr₀⟩ := Env.hwrap_resLoan_origin hl hcur hwrite hr
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b, τ_s_b, hb, h₁, h₂⟩ := hwf.rlToRb hr₀
    obtain ⟨ρ, -, hb'⟩ := Env.hwrap_leaf_forward hl hcur hwrite hb
      (fun e => by cases e with | _ => rfl)
    exact ⟨ρ, res_b, α_b, β_b, τ_p_b, τ_f_b, τ_s_b, hb', h₁, h₂⟩
  · intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b τ_s_b hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hl', h₁, h₂⟩ :=
      hwf.rbToRl hr₀
    obtain ⟨ρ, c', hl''⟩ := Env.hwrap_resLoan_forward hl hcur hwrite hl'
    exact ⟨ρ, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, c', hl'', h₁, h₂⟩
  · intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨π, c, hr₀, heq⟩ := Env.hwrap_cyclicResLoan_origin hl hcur hwrite hr
    obtain ⟨π_b, β_b, τ_f_b, τ_p, τ_s_b, hb, hty, hsub⟩ := hwf.crlToCrb hr₀
    obtain ⟨ρ, -, hb'⟩ := Env.hwrap_leaf_forward hl hcur hwrite hb
      (fun e => by cases e with | _ => rfl)
    exact ⟨ρ, β_b, τ_f_b, τ_p, τ_s_b, hb', hty.hwrap_congr heq, hsub⟩
  · intro π_b ℓ Α_c β₀ β_b τ_f_b τ_p τ_s_b hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hl', hty, hsub⟩ := hwf.crbToCrl hr₀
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
  · intro π_b ℓ α₀ τ₀ α τ hr
    obtain ⟨π, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π_l, vis, β, v_l, hl', hle, hss⟩ := hwf.sbToSl hr₀
    obtain ⟨ρ, c', hl'', hrel⟩ := Env.hwrap_shrLoan_forward hl hcur hwrite hl'
    refine ⟨ρ, vis, β, c', hl'', hle, ?_⟩
    rcases hrel with rfl | ⟨S, hrS, hwS⟩
    · exact hss
    · exact hss.hwrap hrS hwS
  · intro π π' s vis vis' v_lit v'_lit hr hr'
    obtain ⟨π₀, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π₀', -, hr₀'⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr'
      (fun e => by cases e with | _ => rfl)
    exact hwf.symbolicAgreement hr₀ hr₀'
  · intro π π' s v_lit vis b v τ hr hr'
    obtain ⟨π₀, -, hr₀⟩ := Env.hwrap_leaf_origin hl hcur hwrite hr
      (fun e => by cases e with | _ => rfl)
    obtain ⟨π₀', c, -, hr₀'⟩ := Env.hwrap_ifThenElse_origin hl hcur hwrite hr'
    exact hwf.symbolicConditionalAgreement hr₀ hr₀'
  · intro π π' s b b' v v' τ τ' hr hr'
    obtain ⟨π₀, c, -, hr₀⟩ := Env.hwrap_ifThenElse_origin hl hcur hwrite hr
    obtain ⟨π₀', c', -, hr₀'⟩ := Env.hwrap_ifThenElse_origin hl hcur hwrite hr'
    exact hwf.conditionalAgreement hr₀ hr₀'
  · intro p hp
    rcases hmem hp with h | rfl
    · exact hwf.allLive p h
    · exact halOut

end BorrowCheck.LLBCA

end
