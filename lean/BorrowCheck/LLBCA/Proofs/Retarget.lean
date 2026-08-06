import BorrowCheck.LLBCA.Proofs.Subtyping.WellFormed
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Sim.Place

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
  BC.Value.AllLive Γ τ

theorem BC.Value.AllLive.fieldsLive {Γ : LftCtx} {τ : BC.Value}
    (h : τ.AllLive Γ) : BCValueFieldsLive Γ τ := by
  exact h

theorem ToBC.fieldsLive {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (hto : ToBC v τ) (h : v.FieldsLive Γ) :
    BCValueFieldsLive Γ τ :=
  toBC_allLive h hto

theorem Value.AllLive.fieldsLive {Γ : LftCtx} {v : Value}
    (h : v.AllLive Γ) : v.FieldsLive Γ :=
  h

def Value.Retargets (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (source : Value) (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Subtype Γ Λ source target ∧
    ToBC target targetTy ∧
    Value.AllLive Γ target ∧
    Value.WellFormed Γ target ∧
    target.MutLoanLinked Γ ∧
    target.MutBorrowLinked Γ Ω ∧
    target.SharedBorrowLinked Γ Ω

def Value.CoreRetargets (Γ : LftCtx) (Ω : Env)
    (Λ : Finset LoanId) (source : Value) (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Subtype Γ Λ source target ∧
    ToBC target targetTy ∧
    target.FieldsLive Γ ∧
    Value.WellFormed Γ target ∧
    target.MutLoanLinked Γ ∧
    target.MutBorrowLinked Γ Ω ∧
    target.SharedBorrowLinked Γ Ω

theorem Env.WellFormedAndLive.wellTyped_of_envRead
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive Γ Ω) {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) : Value.WellFormed Γ v := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hv⟩ := Option.map_eq_some_iff.mp hlook
      have hroot := h.bindingsWf p (List.mem_of_getElem? hp)
      rw [hv] at hroot
      exact hroot.read hinner

theorem Env.WellFormedAndLive.allLive_of_envRead
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive Γ Ω) {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) : Value.AllLive Γ v :=
  h.allLive_read hread

theorem EnvRead.loanSet_subset {Ω : Env} {ρ : BC.Path} {v : Value}
    (h : EnvRead Ω ρ v) : v.loanSet ⊆ Ω.loanSet := by
  intro ℓ hmem
  have hmem' : ℓ ∈ v.loans := by
    simpa [Value.loanSet] using hmem
  cases h with
  | base hlook hread =>
      obtain ⟨p, hp, hv⟩ := Option.map_eq_some_iff.mp hlook
      have hroot : ℓ ∈ p.2.loans := by
        rw [hv]
        exact hread.loans_subset ℓ hmem'
      have henv : ℓ ∈ Ω.loans :=
        List.mem_flatMap.mpr
          ⟨p, List.mem_of_getElem? hp, hroot⟩
      simpa [Env.loanSet] using henv

theorem Value.WellFormed.mutLoanLinked
    {Γ : LftCtx} {v : Value} (h : v.WellFormed Γ) :
    v.MutLoanLinked Γ := by
  intro Q ℓ α₀ α τ_f τs hread
  exact h.read hread

theorem Env.WellFormedAndLive.mutBorrowLinked_of_envRead
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive Γ Ω) {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.MutBorrowLinked Γ Ω := by
  intro Q ℓ α_b₀ α_b τ_p v_c hr
  obtain ⟨π_l, α_l₀, α_l, τ_f, τs, hloan, _, hrelated⟩ :=
    h.mbToMl (hread.append hr)
  exact ⟨π_l, α_l₀, α_l, τ_f, τs, hloan, hrelated⟩

theorem Env.WellFormedAndLive.sharedBorrowLinked_of_envRead
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive Γ Ω) {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked Γ Ω := by
  intro Q ℓ P α₀ τ₀ α τ hr
  obtain ⟨π_l, π', β, v_l, v', hloan, _, hle, hpe, hshared⟩ :=
    h.sbToSl (hread.append hr)
  exact ⟨π_l, π', β, v_l, v', hloan, hle, hpe, hshared⟩

end BorrowCheck.LLBCA

/-
ARCHIVED PRE-REPAIR PROOF BODY

import BorrowCheck.LLBCA.Proofs.Subtyping.WellFormed
import BorrowCheck.LLBCA.Proofs.Sim.Invariant
import BorrowCheck.LLBCA.Proofs.Sim.MoveReloc

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem exists_freshLoanSet (Λ : Finset LoanId) : ∃ ℓ, ℓ ∉ Λ := by
  let n := (Λ.toList.map LLBC.LoanId.id).foldr Nat.max 0 + 1
  refine ⟨⟨n⟩, ?_⟩
  intro hmem
  have hid : n ∈ Λ.toList.map LLBC.LoanId.id := by
    exact List.mem_map.mpr ⟨⟨n⟩, by simpa using hmem, rfl⟩
  have hle : ∀ (xs : List Nat) (k : Nat), k ∈ xs → k ≤ xs.foldr Nat.max 0 := by
    intro xs
    induction xs with
    | nil => intro k hk; simp at hk
    | cons x xs ih =>
        intro k hk
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Nat.le_max_left _ _
        · exact le_trans (ih k hk) (Nat.le_max_right _ _)
  exact (Nat.not_succ_le_self _) (hle _ n hid)

structure Value.RetargetResult (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (source : Value) (targetTy : BC.Value) where
  target : Value
  sub : Subtype Γ Ω Λ source target
  toBC : ToBC target targetTy
  allLive : Value.AllLive Γ target
  wellFormed : Value.WellFormed Γ Ω target
  vmlLinked : target.VmlLinked Γ
  vmlTyped : target.VmlTyped Γ Ω
  mutLoanLinked : target.MutLoanLinked Γ

def Value.Retargets (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (source : Value) (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Subtype Γ Ω Λ source target ∧
    ToBC target targetTy ∧
    Value.AllLive Γ target ∧
    Value.WellFormed Γ Ω target ∧
    target.VmlLinked Γ ∧
    target.VmlTyped Γ Ω ∧
    target.MutLoanLinked Γ

/-- All lifetime fields that affect LLBCα value structure are live. BC type
    annotations are intentionally ignored. -/
def Value.FieldsLive (Γ : LftCtx) : Value → Prop
  | .lit _ => True
  | .pair v₀ v₁ => v₀.FieldsLive Γ ∧ v₁.FieldsLive Γ
  | .mutLoan _ α_s α _ _ => BC.LftLive Γ α_s ∧ BC.LftLive Γ α
  | .mutBorrow _ α _ v => BC.LftLive Γ α ∧ v.FieldsLive Γ
  | .virtualMutLoan α_s α v _ _ =>
      BC.LftLive Γ α_s ∧ BC.LftLive Γ α ∧ v.FieldsLive Γ
  | .fakeMutLoan α v => BC.LftLiveOpt Γ α ∧ v.FieldsLive Γ
  | .shrLoan _ α v => BC.LftLive Γ α ∧ v.FieldsLive Γ
  | .shrBorrow _ _ α _ => BC.LftLive Γ α
  | .box v => v.FieldsLive Γ
  | .bot none _ => True
  | .bot (some v) _ => v.FieldsLive Γ

theorem ToBC.fieldsLive {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (hto : ToBC v τ) (h : v.FieldsLive Γ) :
    BCValueFieldsLive Γ τ := by
  induction hto with
  | @lit _ _ lv hv hτ =>
      subst_vars
      cases lv <;> trivial
  | pair hv hτ h₀ h₁ ih₀ ih₁ =>
      subst_vars
      exact ⟨ih₀ h.1, ih₁ h.2⟩
  | mutLoan hv hτ =>
      subst_vars
      exact h.2
  | mutBorrow hv hinner hτ ih =>
      subst_vars
      exact ⟨h.1, ih h.2⟩
  | virtualMutLoan hv hτ =>
      subst_vars
      exact h.2.1
  | shrLoan hv hinner hτ ih =>
      subst_vars
      exact ⟨h.1, ih h.2⟩
  | shrBorrow hv hτ =>
      subst_vars
      exact h
  | box hv hinner hτ ih =>
      subst_vars
      exact ih h
  | bot hv hτ =>
      subst_vars
      trivial

theorem Value.AllLive.fieldsLive {Γ : LftCtx} {v : Value}
    (h : v.AllLive Γ) : v.FieldsLive Γ := by
  have key : ∀ n, ∀ v : Value, sizeOf v < n →
      v.AllLive Γ → v.FieldsLive Γ := by
    intro n
    induction n with
    | zero =>
        intro v hlt
        exact absurd hlt (Nat.not_lt_zero _)
    | succ n ih =>
        intro v hlt hal
        cases v with
        | lit => trivial
        | pair v₀ v₁ =>
            exact ⟨ih v₀ (by simp at hlt ⊢; omega) hal.1,
              ih v₁ (by simp at hlt ⊢; omega) hal.2⟩
        | mutLoan => exact ⟨hal.1, hal.2.1⟩
        | mutBorrow ℓ α τ_p v =>
            exact ⟨hal.1, ih v (by simp at hlt ⊢; omega) hal.2.2⟩
        | virtualMutLoan α_s α v τ_s τ_f =>
            exact ⟨hal.1, hal.2.1,
              ih v (by simp at hlt ⊢; omega) hal.2.2.1⟩
        | shrLoan ℓ α v =>
            exact ⟨hal.1, ih v (by simp at hlt ⊢; omega) hal.2⟩
        | shrBorrow => exact hal.1
        | box v => exact ih v (by simp at hlt ⊢; omega) hal
        | bot inner τ =>
            cases inner with
            | none => trivial
            | some v => exact ih v (by simp at hlt ⊢; omega) hal
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) h

theorem BC.Value.AllLive.fieldsLive {Γ : LftCtx} {τ : BC.Value}
    (h : τ.AllLive Γ) : BCValueFieldsLive Γ τ := by
  induction τ with
  | lit => trivial
  | pair τ₀ τ₁ ih₀ ih₁ => exact ⟨ih₀ h.1, ih₁ h.2⟩
  | mutBorrow α τ_p τ_c ihp ihc => exact ⟨h.1, ihc h.2.2⟩
  | shrBorrow => exact h.1
  | mutLoan => exact h.1
  | shrLoan α τ ih => exact ⟨h.1, ih h.2⟩
  | box τ ih => exact ih h
  | bot => trivial

/-- Retargeting result without target well-typedness requirements. Used while
    progressively reorganizing a context in which some dead type annotations
    remain, while value-level lifetime fields stay live. -/
structure Value.CoreRetargetResult (Γ : LftCtx) (Ω : Env)
    (Λ : Finset LoanId)
    (source : Value) (targetTy : BC.Value) where
  target : Value
  sub : Subtype Γ Ω Λ source target
  toBC : ToBC target targetTy
  fieldsLive : target.FieldsLive Γ
  wellFormed : Value.WellFormed Γ Ω target
  vmlLinked : target.VmlLinked Γ
  vmlTyped : target.VmlTyped Γ Ω
  mutLoanLinked : target.MutLoanLinked Γ

def Value.CoreRetargets (Γ : LftCtx) (Ω : Env) (Λ : Finset LoanId)
    (source : Value) (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Subtype Γ Ω Λ source target ∧
    ToBC target targetTy ∧
    target.FieldsLive Γ ∧
    Value.WellFormed Γ Ω target ∧
    target.VmlLinked Γ ∧
    target.VmlTyped Γ Ω ∧
    target.MutLoanLinked Γ

def Value.RetargetResult.toCore {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {source : Value} {targetTy : BC.Value}
    (h : Value.RetargetResult Γ Ω Λ source targetTy) :
    Value.CoreRetargetResult Γ Ω Λ source targetTy where
  target := h.target
  sub := h.sub
  toBC := h.toBC
  fieldsLive := h.allLive.fieldsLive
  wellFormed := h.wellFormed
  vmlLinked := h.vmlLinked
  vmlTyped := h.vmlTyped
  mutLoanLinked := h.mutLoanLinked

theorem Value.CoreRetargetResult.toCoreRetargets {Γ : LftCtx}
    {Ω : Env} {Λ : Finset LoanId} {source : Value}
    {targetTy : BC.Value}
    (h : Value.CoreRetargetResult Γ Ω Λ source targetTy) :
    Value.CoreRetargets Γ Ω Λ source targetTy :=
  ⟨h.target, h.sub, h.toBC, h.fieldsLive, h.wellFormed,
    h.vmlLinked, h.vmlTyped, h.mutLoanLinked⟩

theorem Value.VmlLinked.mono {Γ Δ : LftCtx} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : v.VmlLinked Γ) :
    v.VmlLinked Δ := by
  intro P α_s α w τ_s τ_f hread
  obtain ⟨hle, hreg, hshared⟩ := h hread
  exact ⟨hΓΔ.lftLe hle,
    hreg.mono hΓΔ, hshared.mono hΓΔ⟩

theorem Value.MutLoanLinked.mono {Γ Δ : LftCtx} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : v.MutLoanLinked Γ) :
    v.MutLoanLinked Δ := by
  intro Q ℓ α_s α τ_s τ_f hread
  obtain ⟨hle, hreg, hshared⟩ := h hread
  exact ⟨hΓΔ.lftLe hle,
    hreg.mono hΓΔ, hshared.mono hΓΔ⟩

def Value.RetargetResult.refl {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId} {v : Value}
    (hal : Value.AllLive Γ v) (hwt : Value.WellFormed Γ Ω v)
    (hlink : v.VmlLinked Γ) (hvml : v.VmlTyped Γ Ω)
    (hmut : v.MutLoanLinked Γ) :
    Value.RetargetResult Γ Ω Λ v v.toBC where
  target := v
  sub := Subtype.refl rfl
  toBC := ToBC.total v
  allLive := hal
  wellFormed := hwt
  vmlLinked := hlink
  vmlTyped := hvml
  mutLoanLinked := hmut

theorem Value.RetargetResult.toRetargets {Γ : LftCtx} {Λ : Finset LoanId}
    {Ω : Env} {source : Value} {targetTy : BC.Value}
    (h : Value.RetargetResult Γ Ω Λ source targetTy) :
    Value.Retargets Γ Ω Λ source targetTy :=
  ⟨h.target, h.sub, h.toBC, h.allLive, h.wellFormed, h.vmlLinked, h.vmlTyped,
    h.mutLoanLinked⟩

theorem Value.VmlTyped.virtualMutLoan {Γ : LftCtx} {Ω : Env}
    {α_s α : Lifetime} {v : Value} {τ_s τ_f : BC.Value}
    (hvml : v.VmlTyped Γ Ω)
    (htype : HasType (Γ.kill α) Ω v τ_f) :
    (Value.virtualMutLoan α_s α v τ_s τ_f).VmlTyped Γ Ω := by
  intro P β_s β w σ_s σ_f hread
  cases hread with
  | base hP hv =>
      subst hP
      injection hv with hβs hβ hw hσs hσf
      subst_vars
      exact htype
  | virtualMutLoan hv hP hr =>
      injection hv with hαs hα hv hτs hτf
      subst_vars
      exact hvml hr
  | derefBox hv _ _ => simp at hv
  | derefMutBorrow hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv
  | fieldFst hv _ _ => simp at hv
  | fieldSnd hv _ _ => simp at hv

theorem Value.VmlTyped.box {Γ : LftCtx} {Ω : Env} {v : Value}
    (hvml : v.VmlTyped Γ Ω) : (Value.box v).VmlTyped Γ Ω := by
  intro P α_s α w τ_s τ_f hread
  cases hread with
  | derefBox hv hP hr =>
      injection hv with hv
      subst hv
      exact hvml hr
  | base _ hv => simp at hv
  | derefMutBorrow hv _ _ => simp at hv
  | virtualMutLoan hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv
  | fieldFst hv _ _ => simp at hv
  | fieldSnd hv _ _ => simp at hv

theorem Value.VmlTyped.pair {Γ : LftCtx} {Ω : Env} {v₁ v₂ : Value}
    (h₁ : v₁.VmlTyped Γ Ω) (h₂ : v₂.VmlTyped Γ Ω) :
    (Value.pair v₁ v₂).VmlTyped Γ Ω := by
  intro P α_s α w τ_s τ_f hread
  cases hread with
  | fieldFst hv hP hr =>
      injection hv with e₁ e₂
      subst e₁; subst e₂
      exact h₁ hr
  | fieldSnd hv hP hr =>
      injection hv with e₁ e₂
      subst e₁; subst e₂
      exact h₂ hr
  | base _ hv => simp at hv
  | derefBox hv _ _ => simp at hv
  | derefMutBorrow hv _ _ => simp at hv
  | virtualMutLoan hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv

theorem Value.VmlTyped.shrLoan {Γ : LftCtx} {Ω : Env} {ℓ : LoanId}
    {α : Lifetime} {v : Value}
    (hvml : v.VmlTyped Γ Ω) :
    (Value.shrLoan ℓ α v).VmlTyped Γ Ω := by
  intro P β_s β w τ_s τ_f hread
  cases hread with
  | shrLoan hv hP hr =>
      injection hv with eℓ eα ev
      subst eℓ; subst eα; subst ev
      exact hvml hr
  | base _ hv => simp at hv
  | derefBox hv _ _ => simp at hv
  | derefMutBorrow hv _ _ => simp at hv
  | virtualMutLoan hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | fieldFst hv _ _ => simp at hv
  | fieldSnd hv _ _ => simp at hv

theorem Value.VmlTyped.bot {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (hvml : v.VmlTyped Γ Ω) :
    (Value.bot (some v) τ).VmlTyped Γ Ω := by
  intro P α_s α w σ_s σ_f hread
  cases hread with
  | bot hv hP hr =>
      injection hv with hv hτ
      injection hv with hv
      subst hv; subst hτ
      exact hvml hr
  | base _ hv => simp at hv
  | derefBox hv _ _ => simp at hv
  | derefMutBorrow hv _ _ => simp at hv
  | virtualMutLoan hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv
  | fieldFst hv _ _ => simp at hv
  | fieldSnd hv _ _ => simp at hv

theorem Value.VmlTyped.mutLoan {Γ : LftCtx} {Ω : Env} {ℓ : LoanId}
    {α_s α : Lifetime} {τ_s τ_f : BC.Value} :
    (Value.mutLoan ℓ α_s α τ_s τ_f).VmlTyped Γ Ω := by
  intro P β_s β w σ_s σ_f hread
  cases hread <;> simp_all

theorem Value.VmlTyped.shrBorrow {Γ : LftCtx} {Ω : Env} {ℓ : LoanId}
    {P : Projs} {α : Lifetime} {τ : BC.Value} :
    (Value.shrBorrow ℓ P α τ).VmlTyped Γ Ω := by
  intro Q β_s β w σ_s σ_f hread
  cases hread <;> simp_all

theorem Value.VmlTyped.mutBorrow {Γ : LftCtx} {Ω : Env} {ℓ : LoanId}
    {α : Lifetime} {τ_p : BC.Value} {v : Value}
    (hvml : v.VmlTyped Γ Ω) :
    (Value.mutBorrow ℓ α τ_p v).VmlTyped Γ Ω := by
  intro P β_s β w σ_s σ_f hread
  cases hread with
  | derefMutBorrow hv hP hr =>
      injection hv with eℓ eα eτ ev
      subst eℓ; subst eα; subst eτ; subst ev
      exact hvml hr
  | base _ hv => simp at hv
  | derefBox hv _ _ => simp at hv
  | virtualMutLoan hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv
  | fieldFst hv _ _ => simp at hv
  | fieldSnd hv _ _ => simp at hv

theorem Value.VmlTyped.of_box {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : (Value.box v).VmlTyped Γ Ω) : v.VmlTyped Γ Ω := by
  intro P α_s α w τ_s τ_f hr
  exact h (Read.derefBox rfl rfl hr)

theorem Value.VmlTyped.of_pair_fst {Γ : LftCtx} {Ω : Env}
    {v₁ v₂ : Value}
    (h : (Value.pair v₁ v₂).VmlTyped Γ Ω) : v₁.VmlTyped Γ Ω := by
  intro P α_s α w τ_s τ_f hr
  exact h (Read.fieldFst rfl rfl hr)

theorem Value.VmlTyped.of_pair_snd {Γ : LftCtx} {Ω : Env}
    {v₁ v₂ : Value}
    (h : (Value.pair v₁ v₂).VmlTyped Γ Ω) : v₂.VmlTyped Γ Ω := by
  intro P α_s α w τ_s τ_f hr
  exact h (Read.fieldSnd rfl rfl hr)

theorem Value.VmlTyped.of_mutBorrow {Γ : LftCtx} {Ω : Env} {ℓ : LoanId}
    {α : Lifetime} {τ_p : BC.Value} {v : Value}
    (h : (Value.mutBorrow ℓ α τ_p v).VmlTyped Γ Ω) :
    v.VmlTyped Γ Ω := by
  intro P β_s β w τ_s τ_f hr
  exact h (Read.derefMutBorrow rfl rfl hr)

theorem Value.VmlTyped.of_shrLoan {Γ : LftCtx} {Ω : Env} {ℓ : LoanId}
    {α : Lifetime} {v : Value}
    (h : (Value.shrLoan ℓ α v).VmlTyped Γ Ω) :
    v.VmlTyped Γ Ω := by
  intro P β_s β w τ_s τ_f hr
  exact h (Read.shrLoan rfl rfl hr)

theorem Value.VmlTyped.of_bot {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (h : (Value.bot (some v) τ).VmlTyped Γ Ω) :
    v.VmlTyped Γ Ω := by
  intro P α_s α w σ_s σ_f hr
  exact h (Read.bot rfl rfl hr)

theorem Value.VmlTyped.of_virtualMutLoan {Γ : LftCtx} {Ω : Env}
    {α_s α : Lifetime} {v : Value} {τ_s τ_f : BC.Value}
    (h : (Value.virtualMutLoan α_s α v τ_s τ_f).VmlTyped Γ Ω) :
    v.VmlTyped Γ Ω := by
  intro P β_s β w σ_s σ_f hr
  exact h (Read.virtualMutLoan rfl rfl hr)

theorem Value.WellFormed.of_virtualMutLoan {Γ : LftCtx} {Ω : Env}
    {α_s α : Lifetime}
    {v : Value} {τ_s τ_f : BC.Value}
    (h : Value.WellFormed Γ Ω (.virtualMutLoan α_s α v τ_s τ_f)) :
    Value.WellFormed Γ Ω v := by
  cases h <;> simp_all

theorem Value.VmlLinked.virtualMutLoan {Γ : LftCtx}
    {α_s α : Lifetime} {v : Value} {τ_s τ_f : BC.Value}
    (hvml : v.VmlLinked Γ) (hle : BC.LftLe Γ α_s α)
    (hreg : BC.Subtype Γ τ_s τ_f)
    (hshared : BC.SharedSubtype Γ τ_s τ_f) :
    (Value.virtualMutLoan α_s α v τ_s τ_f).VmlLinked Γ := by
  intro P β_s β w σ_s σ_f hread
  cases hread with
  | base hP hv =>
      injection hv with _ _ _ _ _
      subst_vars
      exact ⟨hle, hreg, hshared⟩
  | virtualMutLoan hv hP hr =>
      injection hv with _ _ ev _ _
      subst ev
      exact hvml hr
  | _ => simp_all

theorem Value.VmlLinked.box {Γ : LftCtx} {v : Value}
    (h : v.VmlLinked Γ) : (Value.box v).VmlLinked Γ := by
  intro P α_s α w τ_s τ_f hread
  cases hread with
  | derefBox hv _ hr =>
      injection hv with ev
      subst ev
      exact h hr
  | _ => simp_all

theorem Value.VmlLinked.pair {Γ : LftCtx} {v₁ v₂ : Value}
    (h₁ : v₁.VmlLinked Γ) (h₂ : v₂.VmlLinked Γ) :
    (Value.pair v₁ v₂).VmlLinked Γ := by
  intro P α_s α w τ_s τ_f hread
  cases hread with
  | fieldFst hv _ hr =>
      injection hv with e₁ e₂
      subst e₁; subst e₂
      exact h₁ hr
  | fieldSnd hv _ hr =>
      injection hv with e₁ e₂
      subst e₁; subst e₂
      exact h₂ hr
  | _ => simp_all

theorem Value.VmlLinked.shrLoan {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {v : Value} (h : v.VmlLinked Γ) :
    (Value.shrLoan ℓ α v).VmlLinked Γ := by
  intro P α_s β w τ_s τ_f hread
  cases hread with
  | shrLoan hv _ hr =>
      injection hv with _ _ ev
      subst ev
      exact h hr
  | _ => simp_all

theorem Value.VmlLinked.mutBorrow {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {τ_p : BC.Value} {v : Value}
    (h : v.VmlLinked Γ) :
    (Value.mutBorrow ℓ α τ_p v).VmlLinked Γ := by
  intro P α_s β w τ_s τ_f hread
  cases hread with
  | derefMutBorrow hv _ hr =>
      injection hv with _ _ _ ev
      subst ev
      exact h hr
  | _ => simp_all

theorem Value.VmlLinked.bot {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : v.VmlLinked Γ) : (Value.bot (some v) τ).VmlLinked Γ := by
  intro P α_s α w τ_s τ_f hread
  cases hread with
  | bot hv _ hr =>
      injection hv with ev _
      injection ev with ev
      subst ev
      exact h hr
  | _ => simp_all

theorem Value.VmlLinked.mutLoan {Γ : LftCtx} {ℓ : LoanId}
    {α_s α : Lifetime} {τ_s τ_f : BC.Value} :
    (Value.mutLoan ℓ α_s α τ_s τ_f).VmlLinked Γ := by
  intro P β_s β w σ_s σ_f hread
  cases hread <;> simp_all

theorem Value.VmlLinked.shrBorrow {Γ : LftCtx} {ℓ : LoanId}
    {P : Projs} {α : Lifetime} {τ : BC.Value} :
    (Value.shrBorrow ℓ P α τ).VmlLinked Γ := by
  intro Q β_s β w σ_s σ_f hread
  cases hread <;> simp_all

theorem Value.VmlLinked.of_virtualMutLoan {Γ : LftCtx}
    {α_s α : Lifetime} {v : Value} {τ_s τ_f : BC.Value}
    (h : (Value.virtualMutLoan α_s α v τ_s τ_f).VmlLinked Γ) :
    v.VmlLinked Γ := by
  intro P β_s β w σ_s σ_f hr
  exact h (Read.virtualMutLoan rfl rfl hr)

theorem Value.VmlLinked.of_box {Γ : LftCtx} {v : Value}
    (h : (Value.box v).VmlLinked Γ) : v.VmlLinked Γ := by
  intro P α_s α w τ_s τ_f hr
  exact h (Read.derefBox rfl rfl hr)

theorem Value.VmlLinked.of_pair_fst {Γ : LftCtx} {v₁ v₂ : Value}
    (h : (Value.pair v₁ v₂).VmlLinked Γ) : v₁.VmlLinked Γ := by
  intro P α_s α w τ_s τ_f hr
  exact h (Read.fieldFst rfl rfl hr)

theorem Value.VmlLinked.of_pair_snd {Γ : LftCtx} {v₁ v₂ : Value}
    (h : (Value.pair v₁ v₂).VmlLinked Γ) : v₂.VmlLinked Γ := by
  intro P α_s α w τ_s τ_f hr
  exact h (Read.fieldSnd rfl rfl hr)

theorem Value.VmlLinked.of_mutBorrow {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {τ_p : BC.Value} {v : Value}
    (h : (Value.mutBorrow ℓ α τ_p v).VmlLinked Γ) : v.VmlLinked Γ := by
  intro P β_s β w τ_s τ_f hr
  exact h (Read.derefMutBorrow rfl rfl hr)

theorem Value.VmlLinked.of_shrLoan {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {v : Value}
    (h : (Value.shrLoan ℓ α v).VmlLinked Γ) : v.VmlLinked Γ := by
  intro P β_s β w τ_s τ_f hr
  exact h (Read.shrLoan rfl rfl hr)

theorem Value.VmlLinked.of_bot {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : (Value.bot (some v) τ).VmlLinked Γ) : v.VmlLinked Γ := by
  intro P α_s α w τ_s τ_f hr
  exact h (Read.bot rfl rfl hr)

theorem Value.WellFormed.of_box {Γ : LftCtx} {Ω : Env} {v : Value}
    (h : Value.WellFormed Γ Ω (.box v)) : Value.WellFormed Γ Ω v := by
  cases h <;> simp_all

theorem Value.WellFormed.of_pair {Γ : LftCtx} {Ω : Env} {v₁ v₂ : Value}
    (h : Value.WellFormed Γ Ω (.pair v₁ v₂)) :
    Value.WellFormed Γ Ω v₁ ∧ Value.WellFormed Γ Ω v₂ := by
  cases h <;> simp_all

theorem Value.WellFormed.of_shrLoan {Γ : LftCtx} {Ω : Env} {ℓ : LoanId}
    {α : Lifetime} {v : Value}
    (h : Value.WellFormed Γ Ω (.shrLoan ℓ α v)) : Value.WellFormed Γ Ω v := by
  cases h <;> simp_all

theorem Value.WellFormed.of_mutBorrow {Γ : LftCtx} {Ω : Env} {ℓ : LoanId}
    {α : Lifetime} {τ_p : BC.Value} {v : Value}
    (h : Value.WellFormed Γ Ω (.mutBorrow ℓ α τ_p v)) :
    Value.WellFormed Γ Ω v := by
  cases h <;> simp_all

theorem Value.WellFormed.mutBorrow_info {Γ : LftCtx} {Ω : Env} {ℓ : LoanId}
    {α : Lifetime} {τ_p : BC.Value} {v : Value}
    (h : Value.WellFormed Γ Ω (.mutBorrow ℓ α τ_p v)) :
    ∃ τ_c : BC.Value,
      HasType Γ Ω v τ_c ∧ BC.Compat τ_c τ_p ∧
      Value.WellFormed Γ Ω v := by
  cases h with
  | mutBorrow he hty hcompat hwt =>
      injection he with eℓ eα eτ ev
      subst eℓ; subst eα; subst eτ; subst ev
      exact ⟨_, hty, hcompat, hwt⟩
  | _ => simp_all

def Value.RetargetResult.virtualMutLoan {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v : Value} {α_s α β : Lifetime}
    {τ_s τ'_s τ_f τ'_f : BC.Value}
    (hinner : Value.RetargetResult Γ Ω Λ v τ'_f)
    (hle_s : BC.LftLe Γ α_s α)
    (hle : BC.LftLe Γ α β)
    (heq : BC.Subtype Γ τ_s τ'_s)
    (htarget : BC.Subtype Γ τ'_s τ'_f)
    (hshared : BC.SharedSubtype Γ τ'_s τ'_f)
    (hsub : BC.Subtype Γ τ_f τ'_f)
    (hα_s : BC.LftLive Γ α_s) (hβ : BC.LftLive Γ β)
    (hal_s : BC.Value.AllLive Γ τ'_s)
    (hal_f : BC.Value.AllLive Γ τ'_f) :
    Value.RetargetResult Γ Ω Λ
      (.virtualMutLoan α_s α v τ_s τ_f) (.mutLoan β τ'_f) where
  target := .virtualMutLoan α_s β hinner.target τ'_s τ'_f
  sub := Subtype.virtualMutLoan rfl rfl hle
    heq htarget hshared hsub hinner.sub
    (.intro (.refl rfl) hinner.toBC)
  toBC := ToBC.virtualMutLoan rfl rfl
  allLive := ⟨hα_s, hβ, hinner.allLive, hal_s, hal_f⟩
  wellFormed := Value.WellFormed.virtualMutLoan rfl hinner.wellFormed
  vmlLinked := Value.VmlLinked.virtualMutLoan hinner.vmlLinked
    (BC.LftLe.trans hle_s hle)
    htarget hshared
  vmlTyped := Value.VmlTyped.virtualMutLoan (Γ := Γ) (Ω := Ω)
    hinner.vmlTyped
    (.intro (.refl rfl) hinner.toBC)
  mutLoanLinked := by
    intro Q ℓ α_s α τ_s τ_f hread
    cases hread with
    | virtualMutLoan hv _ hr =>
        injection hv with _ _ ev _ _
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.box {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v : Value} {τ : BC.Value}
    (hinner : Value.RetargetResult Γ Ω Λ v τ) :
    Value.RetargetResult Γ Ω Λ (.box v) (.box τ) where
  target := .box hinner.target
  sub := Subtype.box rfl rfl hinner.sub
  toBC := ToBC.box rfl hinner.toBC rfl
  allLive := hinner.allLive
  wellFormed := Value.WellFormed.box rfl hinner.wellFormed
  vmlLinked := Value.VmlLinked.box hinner.vmlLinked
  vmlTyped := Value.VmlTyped.box (Γ := Γ) (Ω := Ω) hinner.vmlTyped
  mutLoanLinked := by
    intro Q ℓ α_s α τ_s τ_f hread
    cases hread with
    | derefBox hv _ hr =>
        injection hv with ev
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.pair {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value}
    (h₁ : Value.RetargetResult Γ Ω Λ v₁ τ₁)
    (h₂ : Value.RetargetResult Γ Ω (Λ ∪ h₁.target.loanSet) v₂ τ₂) :
    Value.RetargetResult Γ Ω Λ (.pair v₁ v₂) (.pair τ₁ τ₂) where
  target := .pair h₁.target h₂.target
  sub := Subtype.pair rfl rfl h₁.sub h₂.sub
  toBC := ToBC.pair rfl rfl h₁.toBC h₂.toBC
  allLive := ⟨h₁.allLive, h₂.allLive⟩
  wellFormed := Value.WellFormed.pair rfl h₁.wellFormed h₂.wellFormed
  vmlLinked := Value.VmlLinked.pair h₁.vmlLinked h₂.vmlLinked
  vmlTyped := Value.VmlTyped.pair (Γ := Γ) (Ω := Ω)
    h₁.vmlTyped h₂.vmlTyped
  mutLoanLinked := by
    intro Q ℓ α_s α τ_s τ_f hread
    cases hread with
    | fieldFst hv _ hr =>
        injection hv with ev₁ ev₂
        subst ev₁
        exact h₁.mutLoanLinked hr
    | fieldSnd hv _ hr =>
        injection hv with ev₁ ev₂
        subst ev₂
        exact h₂.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.shrLoan {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v : Value} {τ : BC.Value} {ℓ : LoanId} {α β : Lifetime}
    (hinner : Value.RetargetResult Γ Ω Λ v τ)
    (hle : BC.LftLe Γ α β) (hβ : BC.LftLive Γ β) :
    Value.RetargetResult Γ Ω Λ (.shrLoan ℓ α v) (.shrLoan β τ) where
  target := .shrLoan ℓ β hinner.target
  sub := Subtype.shrLoan rfl rfl hle hinner.sub
  toBC := ToBC.shrLoan rfl hinner.toBC rfl
  allLive := ⟨hβ, hinner.allLive⟩
  wellFormed := Value.WellFormed.shrLoan rfl hinner.wellFormed
  vmlLinked := Value.VmlLinked.shrLoan hinner.vmlLinked
  vmlTyped := Value.VmlTyped.shrLoan (Γ := Γ) (Ω := Ω)
    hinner.vmlTyped
  mutLoanLinked := by
    intro Q k α_s α τ_s τ_f hread
    cases hread with
    | shrLoan hv _ hr =>
        injection hv with _ _ ev
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.mutLoan {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {ℓ : LoanId} {α_s α β : Lifetime}
    {τ_s τ'_s τ_f τ'_f : BC.Value}
    (hle_s : BC.LftLe Γ α_s α)
    (hle : BC.LftLe Γ α β)
    (heq : BC.Subtype Γ τ_s τ'_s)
    (htarget : BC.Subtype Γ τ'_s τ'_f)
    (hshared : BC.SharedSubtype Γ τ'_s τ'_f)
    (hsub : BC.Subtype Γ τ_f τ'_f)
    (hα_s : BC.LftLive Γ α_s) (hβ : BC.LftLive Γ β)
    (hal_s : BC.Value.AllLive Γ τ'_s) (hal_f : BC.Value.AllLive Γ τ'_f) :
    Value.RetargetResult Γ Ω Λ
      (.mutLoan ℓ α_s α τ_s τ_f) (.mutLoan β τ'_f) where
  target := .mutLoan ℓ α_s β τ'_s τ'_f
  sub := Subtype.mutLoan rfl rfl hle heq htarget hsub
  toBC := ToBC.mutLoan rfl rfl
  allLive := ⟨hα_s, hβ, hal_s, hal_f⟩
  wellFormed := Value.WellFormed.mutLoan rfl
  vmlLinked := Value.VmlLinked.mutLoan
  vmlTyped := Value.VmlTyped.mutLoan (Γ := Γ) (Ω := Ω)
  mutLoanLinked := by
    intro Q k γ_s γ σ_s σ_f hread
    cases hread with
    | base hQ hv =>
        injection hv with _ _ _ _ _
        subst_vars
        exact And.intro (BC.LftLe.trans hle_s hle)
          (And.intro htarget hshared)
    | _ => simp_all

def Value.RetargetResult.shrBorrow {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {ℓ : LoanId} {P : Projs} {α β : Lifetime} {τ τ' : BC.Value}
    (hle : BC.LftLe Γ β α) (hsub : BC.SharedSubtype Γ τ τ')
    (hβ : BC.LftLive Γ β) (halτ' : BC.Value.AllLive Γ τ') :
    Value.RetargetResult Γ Ω Λ
      (.shrBorrow ℓ P α τ) (.shrBorrow β τ') where
  target := .shrBorrow ℓ P β τ'
  sub := Subtype.shrBorrow rfl rfl hle hsub
  toBC := ToBC.shrBorrow rfl rfl
  allLive := ⟨hβ, halτ'⟩
  wellFormed := Value.WellFormed.shrBorrow rfl
  vmlLinked := Value.VmlLinked.shrBorrow
  vmlTyped := Value.VmlTyped.shrBorrow (Γ := Γ) (Ω := Ω)
  mutLoanLinked := by
    intro Q k α_s α τ_s τ_f hread
    cases hread <;> simp_all

def Value.RetargetResult.bot {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v : Value} {τ : BC.Value}
    (hinner : Value.RetargetResult Γ Ω Λ v (.bot τ))
    (hforget : Forgettable Γ Ω none hinner.target) :
    Value.RetargetResult Γ Ω Λ v (.bot τ) where
  target := .bot (some hinner.target) τ
  sub := Subtype.bot rfl rfl hinner.sub hforget hinner.toBC
    (.bot rfl) (BC.Compat.bot rfl BC.Compat.refl)
  toBC := ToBC.bot rfl rfl
  allLive := hinner.allLive
  wellFormed := Value.WellFormed.bot rfl (by
    intro w hw
    simp only [Option.mem_def] at hw
    injection hw with hw
    subst w
    exact hforget) (by
    intro w hw
    simp only [Option.mem_def] at hw
    injection hw with hw
    subst w
    exact ⟨.bot τ, hinner.toBC, BC.Compat.bot rfl BC.Compat.refl⟩) (by
    intro w hw
    simp only [Option.mem_def] at hw
    injection hw with hw
    subst w
    exact hinner.wellFormed)
  vmlLinked := Value.VmlLinked.bot hinner.vmlLinked
  vmlTyped := Value.VmlTyped.bot (Γ := Γ) (Ω := Ω) hinner.vmlTyped
  mutLoanLinked := by
    intro Q ℓ α_s α τ_s τ_f hread
    cases hread with
    | bot hv _ hr =>
        injection hv with ev _
        injection ev with ev
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.mutBorrow {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v : Value} {ℓ : LoanId} {α_s α_l α β : Lifetime}
    {τ_s τ_f τ_p τ'_p τ'_c : BC.Value} {π : BC.Path}
    (hinner : Value.RetargetResult Γ Ω Λ v τ'_c)
    (hloan : EnvRead Ω π (.mutLoan ℓ α_s α_l τ_s τ_f))
    (hle : BC.LftLe Γ β α)
    (hpromise : BC.Subtype Γ τ'_p τ_p)
    (hβ : BC.LftLive Γ β)
    (hal_p : BC.Value.AllLive Γ τ'_p)
    (hcompat : BC.Compat τ'_c τ'_p) :
    Value.RetargetResult Γ Ω Λ
      (.mutBorrow ℓ α τ_p v) (.mutBorrow β τ'_p τ'_c) where
  target := .mutBorrow ℓ β τ'_p hinner.target
  sub := Subtype.mutBorrow rfl rfl hloan hle hpromise hinner.sub
  toBC := ToBC.mutBorrow rfl hinner.toBC rfl
  allLive := ⟨hβ, hal_p, hinner.allLive⟩
  wellFormed := Value.WellFormed.mutBorrow rfl
    (.intro (.refl rfl) hinner.toBC) hcompat hinner.wellFormed
  vmlLinked := Value.VmlLinked.mutBorrow hinner.vmlLinked
  vmlTyped := Value.VmlTyped.mutBorrow (Γ := Γ) (Ω := Ω)
    hinner.vmlTyped
  mutLoanLinked := by
    intro Q k α_s α τ_s τ_f hread
    cases hread with
    | derefMutBorrow hv _ hr =>
        injection hv with _ _ _ ev
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.mutLoanRight {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v : Value} {α : Lifetime} {τ : BC.Value}
    (hinner : Value.RetargetResult Γ Ω Λ v τ)
    (hsharedVT : SharedSubtypeVT Γ Ω hinner.target τ)
    (hforget : Forgettable Γ Ω (some α) v)
    (hα : BC.LftLive Γ α) (halτ : BC.Value.AllLive Γ τ) :
    Value.RetargetResult Γ Ω Λ v (.mutLoan α τ) where
  target := .virtualMutLoan α α hinner.target τ τ
  sub := Subtype.mutLoanRight rfl rfl (BC.LftLe.refl rfl)
    hinner.sub hinner.toBC (.refl rfl) hsharedVT
    (BC.Subtype.refl rfl) (BC.SharedSubtype.refl rfl)
    (.intro (.refl rfl) hinner.toBC) hforget
  toBC := ToBC.virtualMutLoan rfl rfl
  allLive := ⟨hα, hα, hinner.allLive, halτ, halτ⟩
  wellFormed := Value.WellFormed.virtualMutLoan rfl hinner.wellFormed
  vmlLinked := Value.VmlLinked.virtualMutLoan hinner.vmlLinked
    (BC.LftLe.refl rfl) (BC.Subtype.refl rfl) (BC.SharedSubtype.refl rfl)
  vmlTyped := Value.VmlTyped.virtualMutLoan (Γ := Γ) (Ω := Ω)
    hinner.vmlTyped
    (.intro (.refl rfl) hinner.toBC)
  mutLoanLinked := by
    intro Q ℓ α_s β τ_s τ_f hread
    cases hread with
    | virtualMutLoan hv _ hr =>
        injection hv with _ _ ev _ _
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.shrLoanRight {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v : Value} {ℓ : LoanId} {α : Lifetime} {τ : BC.Value}
    (hinner : Value.RetargetResult Γ Ω (insert ℓ Λ) v τ)
    (hfresh : ℓ ∉ Λ) (hα : BC.LftLive Γ α) :
    Value.RetargetResult Γ Ω Λ v (.shrLoan α τ) where
  target := .shrLoan ℓ α hinner.target
  sub := Subtype.shrLoanRight rfl rfl hfresh hinner.sub
  toBC := ToBC.shrLoan rfl hinner.toBC rfl
  allLive := ⟨hα, hinner.allLive⟩
  wellFormed := Value.WellFormed.shrLoan rfl hinner.wellFormed
  vmlLinked := Value.VmlLinked.shrLoan hinner.vmlLinked
  vmlTyped := Value.VmlTyped.shrLoan (Γ := Γ) (Ω := Ω)
    hinner.vmlTyped
  mutLoanLinked := by
    intro Q k α_s β τ_s τ_f hread
    cases hread with
    | shrLoan hv _ hr =>
        injection hv with _ _ ev
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

noncomputable def Value.RetargetResult.toBot {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v : Value} {τ : BC.Value}
    (hal : Value.AllLive Γ v) (hwt : Value.WellFormed Γ Ω v)
    (hlink : v.VmlLinked Γ) (hvml : v.VmlTyped Γ Ω)
    (hmut : v.MutLoanLinked Γ)
    (hforget : Forgettable Γ Ω none v)
    {τ_v : BC.Value}
    (hto : ToBC v τ_v)
    (hforgetBC : BC.Forgettable Γ none τ_v)
    (hcompat : BC.Compat τ_v τ) :
    Value.RetargetResult Γ Ω Λ v (.bot τ) := by
  exact {
    target := .bot (some v) τ
    sub := Subtype.bot rfl rfl (Subtype.refl rfl)
      hforget hto hforgetBC hcompat
    toBC := ToBC.bot rfl rfl
    allLive := hal
    wellFormed := Value.WellFormed.bot rfl (by
      intro w hw
      simp only [Option.mem_def] at hw
      injection hw with hw
      subst w
      exact hforget) (by
      intro w hw
      simp only [Option.mem_def] at hw
      injection hw with hw
      subst w
      exact ⟨τ_v, hto, hcompat⟩) (by
      intro w hw
      simp only [Option.mem_def] at hw
      injection hw with hw
      subst w
      exact hwt)
    vmlLinked := Value.VmlLinked.bot hlink
    vmlTyped := Value.VmlTyped.bot (Γ := Γ) (Ω := Ω) hvml
    mutLoanLinked := by
      intro Q ℓ α_s α τ_s τ_f hread
      cases hread with
      | bot hv _ hr =>
          injection hv with ev _
          injection ev with ev
          subst ev
          exact hmut hr
      | _ => simp_all
  }

def Value.RetargetResult.mutLoanRightSame {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v : Value} {α : Lifetime} {τ : BC.Value}
    (hal : Value.AllLive Γ v) (hwt : Value.WellFormed Γ Ω v)
    (hlink : v.VmlLinked Γ) (hvml : v.VmlTyped Γ Ω)
    (hmut : v.MutLoanLinked Γ)
    (hsharedVT : SharedSubtypeVT Γ Ω v τ)
    (hforget : Forgettable Γ Ω (some α) v)
    (hα : BC.LftLive Γ α) (halτ : BC.Value.AllLive Γ τ)
    (hto : ToBC v τ) :
    Value.RetargetResult Γ Ω Λ v (.mutLoan α τ) where
  target := .virtualMutLoan α α v τ τ
  sub := Subtype.mutLoanRight rfl rfl (BC.LftLe.refl rfl)
    (Subtype.refl rfl) hto (.refl rfl) hsharedVT
    (BC.Subtype.refl rfl) (BC.SharedSubtype.refl rfl)
    (.intro (.refl rfl) hto) hforget
  toBC := ToBC.virtualMutLoan rfl rfl
  allLive := ⟨hα, hα, hal, halτ, halτ⟩
  wellFormed := Value.WellFormed.virtualMutLoan rfl hwt
  vmlLinked := Value.VmlLinked.virtualMutLoan hlink
    (BC.LftLe.refl rfl) (BC.Subtype.refl rfl) (BC.SharedSubtype.refl rfl)
  vmlTyped := Value.VmlTyped.virtualMutLoan (Γ := Γ) (Ω := Ω) hvml
    (.intro (.refl rfl) hto)
  mutLoanLinked := by
    intro Q ℓ α_s β τ_s τ_f hread
    cases hread with
    | virtualMutLoan hv _ hr =>
        injection hv with _ _ ev _ _
        subst ev
        exact hmut hr
    | _ => simp_all

def Value.RetargetResult.virtualMutLoanSame {Γ : LftCtx} {Ω : Env}
    {Λ : Finset LoanId}
    {v : Value} {α_s α β : Lifetime}
    {τ_s τ'_s τ_f τ'_f : BC.Value}
    (hal : Value.AllLive Γ v) (hwt : Value.WellFormed Γ Ω v)
    (hlink : v.VmlLinked Γ) (hvml : v.VmlTyped Γ Ω)
    (hmut : v.MutLoanLinked Γ)
    (hle_s : BC.LftLe Γ α_s α)
    (hle : BC.LftLe Γ α β)
    (heq : BC.Subtype Γ τ_s τ'_s)
    (htarget : BC.Subtype Γ τ'_s τ'_f)
    (hshared : BC.SharedSubtype Γ τ'_s τ'_f)
    (hsub : BC.Subtype Γ τ_f τ'_f)
    (hα_s : BC.LftLive Γ α_s) (hβ : BC.LftLive Γ β)
    (hal_s : BC.Value.AllLive Γ τ'_s)
    (hal_f : BC.Value.AllLive Γ τ'_f)
    (hto : ToBC v τ'_f) :
    Value.RetargetResult Γ Ω Λ
      (.virtualMutLoan α_s α v τ_s τ_f) (.mutLoan β τ'_f) where
  target := .virtualMutLoan α_s β v τ'_s τ'_f
  sub := Subtype.virtualMutLoan rfl rfl hle
    heq htarget hshared hsub
    (Subtype.refl rfl) (.intro (.refl rfl) hto)
  toBC := ToBC.virtualMutLoan rfl rfl
  allLive := ⟨hα_s, hβ, hal, hal_s, hal_f⟩
  wellFormed := Value.WellFormed.virtualMutLoan rfl hwt
  vmlLinked := Value.VmlLinked.virtualMutLoan hlink
    (BC.LftLe.trans hle_s hle)
    htarget hshared
  vmlTyped := Value.VmlTyped.virtualMutLoan (Γ := Γ) (Ω := Ω) hvml
    (.intro (.refl rfl) hto)
  mutLoanLinked := by
    intro Q ℓ α_s γ τ_s τ_f hread
    cases hread with
    | virtualMutLoan hv _ hr =>
        injection hv with _ _ ev _ _
        subst ev
        exact hmut hr
    | _ => simp_all

theorem Env.VmlTyped.value_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hvml : Env.VmlTyped Γ Ω) (hread : EnvRead Ω π v) :
    v.VmlTyped Γ Ω := by
  intro P α_s α w τ_s τ_f hr
  exact hvml (hread.append hr)

theorem Env.WellFormedAndLive.wellTyped_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormedAndLive Γ Ω) (hread : EnvRead Ω π v) :
    Value.WellFormed Γ Ω v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨pr, hpr, hval⟩ := Option.map_eq_some_iff.mp hlook
      have hwt := hwf.bindingsWf pr (List.mem_of_getElem? hpr)
      rw [hval] at hwt
      exact Value.WellFormed.read hwt hr

theorem Env.WellFormedAndLive.allLive_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormedAndLive Γ Ω) (hread : EnvRead Ω π v) :
    Value.AllLive Γ v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨pr, hpr, hval⟩ := Option.map_eq_some_iff.mp hlook
      have hal := hwf.allLive pr (List.mem_of_getElem? hpr)
      rw [hval] at hal
      exact Value.AllLive.read hal hr

end BorrowCheck.LLBCA

-/
