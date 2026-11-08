module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem exists_freshLoanSet (Λ : Finset LoanId) : ∃ ℓ, ℓ ∉ Λ := by
  let n := (Λ.toList.map LLBC.LoanId.id).foldr Nat.max 0 + 1
  refine ⟨⟨n⟩, ?_⟩
  intro hmem
  have hid : n ∈ Λ.toList.map LLBC.LoanId.id :=
    List.mem_map.mpr ⟨⟨n⟩, by simpa using hmem, rfl⟩
  have hle : ∀ (xs : List Nat) (k : Nat),
      k ∈ xs → k ≤ xs.foldr Nat.max 0 := by
    intro xs
    induction xs with
    | nil =>
        intro k hk
        simp at hk
    | cons x xs ih =>
        intro k hk
        rcases List.mem_cons.mp hk with hk | hk
        · subst hk
          exact Nat.le_max_left _ _
        · exact le_trans (ih k hk) (Nat.le_max_right _ _)
  exact (Nat.not_succ_le_self _) (hle _ n hid)

abbrev Value.FieldsLive (Γ : LftCtx) (v : Value) : Prop :=
  Value.AllValidLifetimes Γ v

abbrev BCValueFieldsLive (Γ : LftCtx) (τ : BC.Value) : Prop :=
  BC.Value.AllValidLifetimes Γ τ

private theorem BC.Value.AllValidLifetimes.fieldsLive {Γ : LftCtx} {τ : BC.Value}
    (h : τ.AllValidLifetimes Γ) : BCValueFieldsLive Γ τ := by
  exact h

private theorem Value.AllValidLifetimes.fieldsLive {Γ : LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : v.FieldsLive Γ :=
  h

def Value.Retargets (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (Ω : Env) (Λ : Finset LoanId)
    (source : Value) (targetTy : BC.Value) (allowDead : Bool := false) : Prop :=
  ∃ target : Value,
    Subtype D Δ Γ Α Λ source target ∧
    target.toBC = targetTy ∧
    Value.AllValidLifetimes Γ target ∧
    Value.WellFormed D Δ Γ Α target allowDead ∧
    target.MutLoanLinked D Δ Γ ∧
    target.MutBorrowLinked D Δ Γ Ω ∧
    target.SharedBorrowLinked D Δ Γ Ω

def Value.CoreRetargets (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Α : BC.LftSet) (Ω : Env)
    (Λ : Finset LoanId) (source : Value) (targetTy : BC.Value)
    (allowDead : Bool := false) : Prop :=
  ∃ target : Value,
    Subtype D Δ Γ Α Λ source target ∧
    target.toBC = targetTy ∧
    target.FieldsLive Γ ∧
    Value.WellFormed D Δ Γ Α target allowDead ∧
    target.MutLoanLinked D Δ Γ ∧
    target.MutBorrowLinked D Δ Γ Ω ∧
    target.SharedBorrowLinked D Δ Γ Ω

theorem Env.WellFormedAndLive.wellTyped_of_envRead_wfCtx {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormedAndLive D Δ Γ Ω allowDead) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, Value.WellFormed D Δ (Env.wfCtx Γ Ω) Α v true :=
  h.toWellFormed.readValue_wfCtx hread

/-- `wellTyped_of_envRead_wfCtx` in `Γ ∪ {hidden(Ω), ∅}`. Read off the body of `Env.wfCtx`
    (`Env.wfCtx_eq_extend`). -/
theorem Env.WellFormedAndLive.wellTyped_of_envRead {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormedAndLive D Δ Γ Ω allowDead) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ Α : BC.LftSet, Value.WellFormed D Δ (Γ.extend Ω.hidden []) Α v true :=
  Env.wfCtx_eq_extend Γ Ω ▸ h.wellTyped_of_envRead_wfCtx hread

theorem Env.WellFormedAndLive.allLive_of_envRead {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormedAndLive D Δ Γ Ω allowDead) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) : Value.AllValidLifetimes (Γ.extend Ω.hidden []) v :=
  h.allLive_read hread

theorem EnvRead.loanSet_subset {Ω : Env} {ρ : Path} {v : Value}
    (h : EnvRead Ω ρ v) : v.loanSet ⊆ Ω.loanSet := by
  intro ℓ hmem
  have hmem' : ℓ ∈ v.loans := by
    simpa [Value.loanSet] using hmem
  cases h with
  | base hlook hread =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have henv : ℓ ∈ Ω.loans :=
        List.mem_flatMap.mpr
          ⟨(b_mem, _), h_mem, hread.loans_subset ℓ hmem'⟩
      simpa [Env.loanSet] using henv

theorem Value.WellFormed.mutLoanLinked {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed := by assumption) :
    v.MutLoanLinked D Δ Γ := by
  intro Q vis ℓ α₀ α τ_f τs hread
  obtain ⟨Α', hloan⟩ := h.read hread
  exact ⟨hloan.1, Α', hloan.2.2.1⟩

/-- The mutable borrows read in a well-formed environment are linked in `Env.wfCtx Γ Ω`, where
    the invariant states the links. -/
theorem Env.WellFormedAndLive.mutBorrowLinked_wfCtx_of_envRead {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.MutBorrowLinked D Δ (Env.wfCtx Γ Ω) Ω := by
  intro Q ℓ α_b₀ α_b τ_p_0 τ_p v_c hr
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan, hrelated⟩ :=
    h.mbToMlH (hread.append hr)
  exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan, hrelated⟩

/-- The shared borrows read in a well-formed environment are linked in `Env.wfCtx Γ Ω`, where
    the invariant states the links. -/
theorem Env.WellFormedAndLive.sharedBorrowLinked_wfCtx_of_envRead {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked D Δ (Env.wfCtx Γ Ω) Ω := by
  intro Q ℓ α₀ τ₀ α τ hr
  obtain ⟨π_l, vis, β, v_l, hloan, hle, hshared⟩ :=
    h.sbToSlH (hread.append hr)
  exact ⟨π_l, vis, β, v_l, hloan, hle, hshared⟩

/-- `mutBorrowLinked_wfCtx_of_envRead` in a context `Γ'` that `Env.wfCtx Γ Ω` derives. -/
theorem Env.WellFormedAndLive.mutBorrowLinked_of_envRead_le {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.wfCtx Γ Ω) Γ')
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.MutBorrowLinked D Δ Γ' Ω := by
  intro Q ℓ α_b₀ α_b τ_p_0 τ_p v_c hr
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan, hrelated⟩ :=
    h.mbToMl_le hcl (hread.append hr)
  exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan, hrelated⟩

/-- `sharedBorrowLinked_wfCtx_of_envRead` in a context `Γ'` that `Env.wfCtx Γ Ω` derives. -/
theorem Env.WellFormedAndLive.sharedBorrowLinked_of_envRead_le {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {Γ' : LftCtx} (hcl : BC.Ctx.Le (Env.wfCtx Γ Ω) Γ')
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked D Δ Γ' Ω := by
  intro Q ℓ α₀ τ₀ α τ hr
  obtain ⟨π_l, vis, β, v_l, hloan, hle, hshared⟩ :=
    h.sbToSl_le hcl (hread.append hr)
  exact ⟨π_l, vis, β, v_l, hloan, hle, hshared⟩

/-- `mutBorrowLinked_of_envRead_le` in `Γ`, through `Env.wfCtx_le_self`. -/
theorem Env.WellFormedAndLive.mutBorrowLinked_of_envRead {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.MutBorrowLinked D Δ Γ Ω :=
  h.mutBorrowLinked_of_envRead_le (Env.wfCtx_le_self Γ Ω) hread

/-- `sharedBorrowLinked_of_envRead_le` in `Γ`, through `Env.wfCtx_le_self`. -/
theorem Env.WellFormedAndLive.sharedBorrowLinked_of_envRead {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked D Δ Γ Ω :=
  h.sharedBorrowLinked_of_envRead_le (Env.wfCtx_le_self Γ Ω) hread

/-- `mutBorrowLinked_wfCtx_of_envRead` in `Γ ∪ {hidden(Ω), ∅}`. Read off the body of `Env.wfCtx`
    (`Env.wfCtx_eq_extend`). -/
theorem Env.WellFormedAndLive.mutBorrowLinkedH_of_envRead {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.MutBorrowLinked D Δ (Γ.extend Ω.hidden []) Ω :=
  Env.wfCtx_eq_extend Γ Ω ▸ h.mutBorrowLinked_wfCtx_of_envRead hread

/-- `sharedBorrowLinked_wfCtx_of_envRead` in `Γ ∪ {hidden(Ω), ∅}`. Read off the body of
    `Env.wfCtx` (`Env.wfCtx_eq_extend`). -/
theorem Env.WellFormedAndLive.sharedBorrowLinkedH_of_envRead {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked D Δ (Γ.extend Ω.hidden []) Ω :=
  Env.wfCtx_eq_extend Γ Ω ▸ h.sharedBorrowLinked_wfCtx_of_envRead hread

end BorrowCheck.LLBCA

end
