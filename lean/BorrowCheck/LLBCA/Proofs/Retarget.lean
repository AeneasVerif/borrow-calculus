import BorrowCheck.LLBCA.Proofs.Subtyping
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

/-- Every VML reachable inside one value has its announced killed-context type. -/
def Value.VmlTyped (Γ : LftCtx) (v : Value) : Prop :=
  ∀ {P : BC.PathElems} {α : Lifetime} {w : Value} {τ : BC.Value},
    Read v P (.virtualMutLoan α w τ) → HasType (Γ.kill α) w τ

structure Value.RetargetResult (Γ : LftCtx) (Λ : Finset LoanId)
    (source : Value) (targetTy : BC.Value) where
  target : Value
  sub : Subtype Γ Λ source target
  toBC : ToBC target targetTy
  allLive : Value.AllLive Γ target
  wellTyped : WellTyped Γ target
  vmlTyped : target.VmlTyped Γ
  mutLoanLinked : target.MutLoanLinked Γ

def Value.Retargets (Γ : LftCtx) (Λ : Finset LoanId)
    (source : Value) (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Subtype Γ Λ source target ∧
    ToBC target targetTy ∧
    Value.AllLive Γ target ∧
    WellTyped Γ target ∧
    target.VmlTyped Γ ∧
    target.MutLoanLinked Γ

/-- Retargeting result without target liveness/well-typedness requirements. Used while
    progressively reorganizing a context in which some dead-lifetime borrows remain. -/
structure Value.CoreRetargetResult (Γ : LftCtx) (Λ : Finset LoanId)
    (source : Value) (targetTy : BC.Value) where
  target : Value
  sub : Subtype Γ Λ source target
  toBC : ToBC target targetTy
  mutLoanLinked : target.MutLoanLinked Γ

def Value.CoreRetargets (Γ : LftCtx) (Λ : Finset LoanId)
    (source : Value) (targetTy : BC.Value) : Prop :=
  ∃ target : Value,
    Subtype Γ Λ source target ∧
    ToBC target targetTy ∧
    target.MutLoanLinked Γ

def Value.RetargetResult.toCore {Γ : LftCtx} {Λ : Finset LoanId}
    {source : Value} {targetTy : BC.Value}
    (h : Value.RetargetResult Γ Λ source targetTy) :
    Value.CoreRetargetResult Γ Λ source targetTy where
  target := h.target
  sub := h.sub
  toBC := h.toBC
  mutLoanLinked := h.mutLoanLinked

theorem Value.CoreRetargetResult.toCoreRetargets {Γ : LftCtx}
    {Λ : Finset LoanId} {source : Value} {targetTy : BC.Value}
    (h : Value.CoreRetargetResult Γ Λ source targetTy) :
    Value.CoreRetargets Γ Λ source targetTy :=
  ⟨h.target, h.sub, h.toBC, h.mutLoanLinked⟩

theorem Value.MutLoanLinked.mono {Γ Δ : LftCtx} {v : Value}
    (hΓΔ : BC.Ctx.Le Γ Δ) (h : v.MutLoanLinked Γ) :
    v.MutLoanLinked Δ := by
  intro Q ℓ α_s α τ_s τ_f hread
  obtain ⟨hle, hreg, hshared⟩ := h hread
  exact ⟨hΓΔ.lftLe hle, hreg.mono (hΓΔ.kill α),
    hshared.mono (hΓΔ.kill α)⟩

def Value.RetargetResult.refl {Γ : LftCtx} {Λ : Finset LoanId} {v : Value}
    (hal : Value.AllLive Γ v) (hwt : WellTyped Γ v) (hvml : v.VmlTyped Γ)
    (hmut : v.MutLoanLinked Γ) :
    Value.RetargetResult Γ Λ v v.toBC where
  target := v
  sub := Subtype.refl rfl
  toBC := ToBC.total v
  allLive := hal
  wellTyped := hwt
  vmlTyped := hvml
  mutLoanLinked := hmut

theorem Value.RetargetResult.toRetargets {Γ : LftCtx} {Λ : Finset LoanId}
    {source : Value} {targetTy : BC.Value}
    (h : Value.RetargetResult Γ Λ source targetTy) :
    Value.Retargets Γ Λ source targetTy :=
  ⟨h.target, h.sub, h.toBC, h.allLive, h.wellTyped, h.vmlTyped,
    h.mutLoanLinked⟩

theorem Value.VmlTyped.virtualMutLoan {Γ : LftCtx} {α : Lifetime}
    {v : Value} {τ : BC.Value}
    (hvml : v.VmlTyped Γ) (hty : HasType (Γ.kill α) v τ) :
    (Value.virtualMutLoan α v τ).VmlTyped Γ := by
  intro P β w σ hread
  cases hread with
  | base hP hv =>
      subst hP
      injection hv with hβ hw hσ
      subst hβ; subst hw; subst hσ
      exact hty
  | virtualMutLoan hv hP hr =>
      injection hv with hα hv hτ
      subst hα; subst hv; subst hτ
      exact hvml hr
  | derefBox hv _ _ => simp at hv
  | derefMutBorrow hv _ _ => simp at hv
  | bot hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv
  | fieldFst hv _ _ => simp at hv
  | fieldSnd hv _ _ => simp at hv

theorem Value.VmlTyped.box {Γ : LftCtx} {v : Value}
    (hvml : v.VmlTyped Γ) : (Value.box v).VmlTyped Γ := by
  intro P α w τ hread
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

theorem Value.VmlTyped.pair {Γ : LftCtx} {v₁ v₂ : Value}
    (h₁ : v₁.VmlTyped Γ) (h₂ : v₂.VmlTyped Γ) :
    (Value.pair v₁ v₂).VmlTyped Γ := by
  intro P α w τ hread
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

theorem Value.VmlTyped.shrLoan {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {v : Value}
    (hvml : v.VmlTyped Γ) : (Value.shrLoan ℓ α v).VmlTyped Γ := by
  intro P β w τ hread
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

theorem Value.VmlTyped.bot {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (hvml : v.VmlTyped Γ) : (Value.bot (some v) τ).VmlTyped Γ := by
  intro P α w σ hread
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

theorem Value.VmlTyped.mutLoan {Γ : LftCtx} {ℓ : LoanId}
    {α_s α : Lifetime} {τ_s τ_f : BC.Value} :
    (Value.mutLoan ℓ α_s α τ_s τ_f).VmlTyped Γ := by
  intro P β w σ hread
  cases hread <;> simp_all

theorem Value.VmlTyped.shrBorrow {Γ : LftCtx} {ℓ : LoanId}
    {P : Projs} {α : Lifetime} {τ : BC.Value} :
    (Value.shrBorrow ℓ P α τ).VmlTyped Γ := by
  intro Q β w σ hread
  cases hread <;> simp_all

theorem Value.VmlTyped.mutBorrow {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {τ_p : BC.Value} {v : Value}
    (hvml : v.VmlTyped Γ) :
    (Value.mutBorrow ℓ α τ_p v).VmlTyped Γ := by
  intro P β w σ hread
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

theorem Value.VmlTyped.of_box {Γ : LftCtx} {v : Value}
    (h : (Value.box v).VmlTyped Γ) : v.VmlTyped Γ := by
  intro P α w τ hr
  exact h (Read.derefBox rfl rfl hr)

theorem Value.VmlTyped.of_pair_fst {Γ : LftCtx} {v₁ v₂ : Value}
    (h : (Value.pair v₁ v₂).VmlTyped Γ) : v₁.VmlTyped Γ := by
  intro P α w τ hr
  exact h (Read.fieldFst rfl rfl hr)

theorem Value.VmlTyped.of_pair_snd {Γ : LftCtx} {v₁ v₂ : Value}
    (h : (Value.pair v₁ v₂).VmlTyped Γ) : v₂.VmlTyped Γ := by
  intro P α w τ hr
  exact h (Read.fieldSnd rfl rfl hr)

theorem Value.VmlTyped.of_mutBorrow {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {τ_p : BC.Value} {v : Value}
    (h : (Value.mutBorrow ℓ α τ_p v).VmlTyped Γ) : v.VmlTyped Γ := by
  intro P β w τ hr
  exact h (Read.derefMutBorrow rfl rfl hr)

theorem Value.VmlTyped.of_shrLoan {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {v : Value}
    (h : (Value.shrLoan ℓ α v).VmlTyped Γ) : v.VmlTyped Γ := by
  intro P β w τ hr
  exact h (Read.shrLoan rfl rfl hr)

theorem Value.VmlTyped.of_bot {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : (Value.bot (some v) τ).VmlTyped Γ) : v.VmlTyped Γ := by
  intro P α w σ hr
  exact h (Read.bot rfl rfl hr)

theorem Value.VmlTyped.of_virtualMutLoan {Γ : LftCtx} {α : Lifetime}
    {v : Value} {τ : BC.Value}
    (h : (Value.virtualMutLoan α v τ).VmlTyped Γ) : v.VmlTyped Γ := by
  intro P β w σ hr
  exact h (Read.virtualMutLoan rfl rfl hr)

theorem WellTyped.of_virtualMutLoan {Γ : LftCtx} {α : Lifetime}
    {v : Value} {τ : BC.Value}
    (h : WellTyped Γ (.virtualMutLoan α v τ)) : WellTyped Γ v := by
  cases h <;> simp_all

theorem WellTyped.of_box {Γ : LftCtx} {v : Value}
    (h : WellTyped Γ (.box v)) : WellTyped Γ v := by
  cases h <;> simp_all

theorem WellTyped.of_pair {Γ : LftCtx} {v₁ v₂ : Value}
    (h : WellTyped Γ (.pair v₁ v₂)) :
    WellTyped Γ v₁ ∧ WellTyped Γ v₂ := by
  cases h <;> simp_all

theorem WellTyped.of_shrLoan {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {v : Value}
    (h : WellTyped Γ (.shrLoan ℓ α v)) : WellTyped Γ v := by
  cases h <;> simp_all

theorem WellTyped.of_mutBorrow {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {τ_p : BC.Value} {v : Value}
    (h : WellTyped Γ (.mutBorrow ℓ α τ_p v)) :
    WellTyped Γ v := by
  cases h <;> simp_all

theorem WellTyped.mutBorrow_info {Γ : LftCtx} {ℓ : LoanId}
    {α : Lifetime} {τ_p : BC.Value} {v : Value}
    (h : WellTyped Γ (.mutBorrow ℓ α τ_p v)) :
    ∃ τ_c : BC.Value,
      HasType Γ v τ_c ∧ BC.Compat τ_c τ_p ∧ WellTyped Γ v := by
  cases h with
  | mutBorrow he hty hcompat hwt =>
      injection he with eℓ eα eτ ev
      subst eℓ; subst eα; subst eτ; subst ev
      exact ⟨_, hty, hcompat, hwt⟩
  | _ => simp_all

def Value.RetargetResult.virtualMutLoan {Γ : LftCtx} {Λ : Finset LoanId}
    {v : Value} {α β : Lifetime} {τ τ' : BC.Value}
    (hinner : Value.RetargetResult Γ Λ v τ')
    (hle : BC.LftLe Γ α β)
    (hsub : BC.Subtype (Γ.kill β) τ τ')
    (hβ : BC.LftLive Γ β)
    (halτ' : BC.Value.AllLive Γ τ') :
    Value.RetargetResult Γ Λ (.virtualMutLoan α v τ) (.mutLoan β τ') where
  target := .virtualMutLoan β hinner.target τ'
  sub := Subtype.virtualMutLoan rfl rfl hle hsub hinner.sub
    ⟨τ', hinner.toBC, BC.Subtype.refl rfl⟩
  toBC := ToBC.virtualMutLoan rfl rfl
  allLive := ⟨hβ, hinner.allLive, halτ'⟩
  wellTyped := WellTyped.virtualMutLoan rfl hinner.wellTyped
  vmlTyped := Value.VmlTyped.virtualMutLoan hinner.vmlTyped
    ⟨τ', hinner.toBC, BC.Subtype.refl rfl⟩
  mutLoanLinked := by
    intro Q ℓ α_s α τ_s τ_f hread
    cases hread with
    | virtualMutLoan hv _ hr =>
        injection hv with _ ev _
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.box {Γ : LftCtx} {Λ : Finset LoanId}
    {v : Value} {τ : BC.Value}
    (hinner : Value.RetargetResult Γ Λ v τ) :
    Value.RetargetResult Γ Λ (.box v) (.box τ) where
  target := .box hinner.target
  sub := Subtype.box rfl rfl hinner.sub
  toBC := ToBC.box rfl hinner.toBC rfl
  allLive := hinner.allLive
  wellTyped := WellTyped.box rfl hinner.wellTyped
  vmlTyped := Value.VmlTyped.box hinner.vmlTyped
  mutLoanLinked := by
    intro Q ℓ α_s α τ_s τ_f hread
    cases hread with
    | derefBox hv _ hr =>
        injection hv with ev
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.pair {Γ : LftCtx} {Λ : Finset LoanId}
    {v₁ v₂ : Value} {τ₁ τ₂ : BC.Value}
    (h₁ : Value.RetargetResult Γ Λ v₁ τ₁)
    (h₂ : Value.RetargetResult Γ (Λ ∪ h₁.target.loanSet) v₂ τ₂) :
    Value.RetargetResult Γ Λ (.pair v₁ v₂) (.pair τ₁ τ₂) where
  target := .pair h₁.target h₂.target
  sub := Subtype.pair rfl rfl h₁.sub h₂.sub
  toBC := ToBC.pair rfl rfl h₁.toBC h₂.toBC
  allLive := ⟨h₁.allLive, h₂.allLive⟩
  wellTyped := WellTyped.pair rfl h₁.wellTyped h₂.wellTyped
  vmlTyped := Value.VmlTyped.pair h₁.vmlTyped h₂.vmlTyped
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

def Value.RetargetResult.shrLoan {Γ : LftCtx} {Λ : Finset LoanId}
    {v : Value} {τ : BC.Value} {ℓ : LoanId} {α β : Lifetime}
    (hinner : Value.RetargetResult Γ Λ v τ)
    (hle : BC.LftLe Γ α β) (hβ : BC.LftLive Γ β) :
    Value.RetargetResult Γ Λ (.shrLoan ℓ α v) (.shrLoan β τ) where
  target := .shrLoan ℓ β hinner.target
  sub := Subtype.shrLoan rfl rfl hle hinner.sub
  toBC := ToBC.shrLoan rfl hinner.toBC rfl
  allLive := ⟨hβ, hinner.allLive⟩
  wellTyped := WellTyped.shrLoan rfl hinner.wellTyped
  vmlTyped := Value.VmlTyped.shrLoan hinner.vmlTyped
  mutLoanLinked := by
    intro Q k α_s α τ_s τ_f hread
    cases hread with
    | shrLoan hv _ hr =>
        injection hv with _ _ ev
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.mutLoan {Γ : LftCtx} {Λ : Finset LoanId}
    {ℓ : LoanId} {α_s α β : Lifetime} {τ_s τ_f τ'_f : BC.Value}
    (hle_s : BC.LftLe Γ α_s α)
    (hle : BC.LftLe Γ α β)
    (htarget : BC.Subtype (Γ.kill β) τ_s τ'_f)
    (hshared : BC.SharedSubtype (Γ.kill β) τ_s τ'_f)
    (hsub : BC.Subtype (Γ.kill β) τ_f τ'_f)
    (hα_s : BC.LftLive Γ α_s) (hβ : BC.LftLive Γ β)
    (hal_s : BC.Value.AllLive Γ τ_s) (hal_f : BC.Value.AllLive Γ τ'_f) :
    Value.RetargetResult Γ Λ
      (.mutLoan ℓ α_s α τ_s τ_f) (.mutLoan β τ'_f) where
  target := .mutLoan ℓ α_s β τ_s τ'_f
  sub := Subtype.mutLoan rfl rfl hle (.refl rfl) htarget hsub
  toBC := ToBC.mutLoan rfl rfl
  allLive := ⟨hα_s, hβ, hal_s, hal_f⟩
  wellTyped := WellTyped.mutLoan rfl
  vmlTyped := Value.VmlTyped.mutLoan
  mutLoanLinked := by
    intro Q k γ_s γ σ_s σ_f hread
    cases hread with
    | base hQ hv =>
        injection hv with _ _ _ _ _
        subst_vars
        exact And.intro (BC.LftLe.trans hle_s hle)
          (And.intro htarget hshared)
    | _ => simp_all

def Value.RetargetResult.shrBorrow {Γ : LftCtx} {Λ : Finset LoanId}
    {ℓ : LoanId} {P : Projs} {α β : Lifetime} {τ τ' : BC.Value}
    (hle : BC.LftLe Γ β α) (hsub : BC.SharedSubtype Γ τ τ')
    (hβ : BC.LftLive Γ β) (halτ' : BC.Value.AllLive Γ τ') :
    Value.RetargetResult Γ Λ (.shrBorrow ℓ P α τ) (.shrBorrow β τ') where
  target := .shrBorrow ℓ P β τ'
  sub := Subtype.shrBorrow rfl rfl hle hsub
  toBC := ToBC.shrBorrow rfl rfl
  allLive := ⟨hβ, halτ'⟩
  wellTyped := WellTyped.shrBorrow rfl
  vmlTyped := Value.VmlTyped.shrBorrow
  mutLoanLinked := by
    intro Q k α_s α τ_s τ_f hread
    cases hread <;> simp_all

def Value.RetargetResult.bot {Γ : LftCtx} {Λ : Finset LoanId}
    {v : Value} {τ : BC.Value}
    (hinner : Value.RetargetResult Γ Λ v (.bot τ)) :
    Value.RetargetResult Γ Λ v (.bot τ) where
  target := .bot (some hinner.target) τ
  sub := Subtype.bot rfl rfl hinner.sub
    ⟨.bot τ, hinner.toBC, BC.Subtype.refl rfl⟩
  toBC := ToBC.bot rfl rfl
  allLive := hinner.allLive
  wellTyped := WellTyped.bot rfl (by
    intro w hw
    simp only [Option.mem_def] at hw
    injection hw with hw
    subst w
    exact ⟨.bot τ, hinner.toBC, BC.Subtype.refl rfl⟩) (by
    intro w hw
    simp only [Option.mem_def] at hw
    injection hw with hw
    subst w
    exact hinner.wellTyped)
  vmlTyped := Value.VmlTyped.bot hinner.vmlTyped
  mutLoanLinked := by
    intro Q ℓ α_s α τ_s τ_f hread
    cases hread with
    | bot hv _ hr =>
        injection hv with ev _
        injection ev with ev
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.mutBorrow {Γ : LftCtx} {Λ : Finset LoanId}
    {v : Value} {ℓ : LoanId} {α β : Lifetime}
    {τ_p τ'_p τ'_c : BC.Value}
    (hinner : Value.RetargetResult Γ Λ v τ'_c)
    (hle : BC.LftLe Γ β α)
    (hpromise : BC.Subtype Γ τ'_p τ_p)
    (hβ : BC.LftLive Γ β)
    (hal_p : BC.Value.AllLive Γ τ'_p)
    (hcompat : BC.Compat τ'_c τ'_p) :
    Value.RetargetResult Γ Λ
      (.mutBorrow ℓ α τ_p v) (.mutBorrow β τ'_p τ'_c) where
  target := .mutBorrow ℓ β τ'_p hinner.target
  sub := Subtype.mutBorrow rfl rfl hle hpromise hinner.sub
  toBC := ToBC.mutBorrow rfl hinner.toBC rfl
  allLive := ⟨hβ, hal_p, hinner.allLive⟩
  wellTyped := WellTyped.mutBorrow rfl
    ⟨τ'_c, hinner.toBC, BC.Subtype.refl rfl⟩ hcompat hinner.wellTyped
  vmlTyped := Value.VmlTyped.mutBorrow hinner.vmlTyped
  mutLoanLinked := by
    intro Q k α_s α τ_s τ_f hread
    cases hread with
    | derefMutBorrow hv _ hr =>
        injection hv with _ _ _ ev
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.mutLoanRight {Γ : LftCtx} {Λ : Finset LoanId}
    {v : Value} {α : Lifetime} {τ : BC.Value}
    (hinner : Value.RetargetResult Γ Λ v τ)
    (hα : BC.LftLive Γ α) (halτ : BC.Value.AllLive Γ τ) :
    Value.RetargetResult Γ Λ v (.mutLoan α τ) where
  target := .virtualMutLoan α hinner.target τ
  sub := Subtype.mutLoanRight rfl rfl hinner.sub
    ⟨τ, hinner.toBC, BC.Subtype.refl rfl⟩
  toBC := ToBC.virtualMutLoan rfl rfl
  allLive := ⟨hα, hinner.allLive, halτ⟩
  wellTyped := WellTyped.virtualMutLoan rfl hinner.wellTyped
  vmlTyped := Value.VmlTyped.virtualMutLoan hinner.vmlTyped
    ⟨τ, hinner.toBC, BC.Subtype.refl rfl⟩
  mutLoanLinked := by
    intro Q ℓ α_s β τ_s τ_f hread
    cases hread with
    | virtualMutLoan hv _ hr =>
        injection hv with _ ev _
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.shrLoanRight {Γ : LftCtx} {Λ : Finset LoanId}
    {v : Value} {ℓ : LoanId} {α : Lifetime} {τ : BC.Value}
    (hinner : Value.RetargetResult Γ (insert ℓ Λ) v τ)
    (hfresh : ℓ ∉ Λ) (hα : BC.LftLive Γ α) :
    Value.RetargetResult Γ Λ v (.shrLoan α τ) where
  target := .shrLoan ℓ α hinner.target
  sub := Subtype.shrLoanRight rfl rfl hfresh hinner.sub
  toBC := ToBC.shrLoan rfl hinner.toBC rfl
  allLive := ⟨hα, hinner.allLive⟩
  wellTyped := WellTyped.shrLoan rfl hinner.wellTyped
  vmlTyped := Value.VmlTyped.shrLoan hinner.vmlTyped
  mutLoanLinked := by
    intro Q k α_s β τ_s τ_f hread
    cases hread with
    | shrLoan hv _ hr =>
        injection hv with _ _ ev
        subst ev
        exact hinner.mutLoanLinked hr
    | _ => simp_all

def Value.RetargetResult.toBot {Γ : LftCtx} {Λ : Finset LoanId}
    {v : Value} {τ : BC.Value}
    (hal : Value.AllLive Γ v) (hwt : WellTyped Γ v) (hvml : v.VmlTyped Γ)
    (hmut : v.MutLoanLinked Γ)
    (hty : HasType Γ v (.bot τ)) :
    Value.RetargetResult Γ Λ v (.bot τ) where
  target := .bot (some v) τ
  sub := Subtype.bot rfl rfl (Subtype.refl rfl) hty
  toBC := ToBC.bot rfl rfl
  allLive := hal
  wellTyped := WellTyped.bot rfl (by
    intro w hw
    simp only [Option.mem_def] at hw
    injection hw with hw
    subst w
    exact hty) (by
    intro w hw
    simp only [Option.mem_def] at hw
    injection hw with hw
    subst w
    exact hwt)
  vmlTyped := Value.VmlTyped.bot hvml
  mutLoanLinked := by
    intro Q ℓ α_s α τ_s τ_f hread
    cases hread with
    | bot hv _ hr =>
        injection hv with ev _
        injection ev with ev
        subst ev
        exact hmut hr
    | _ => simp_all

def Value.RetargetResult.mutLoanRightSame {Γ : LftCtx} {Λ : Finset LoanId}
    {v : Value} {α : Lifetime} {τ : BC.Value}
    (hal : Value.AllLive Γ v) (hwt : WellTyped Γ v) (hvml : v.VmlTyped Γ)
    (hmut : v.MutLoanLinked Γ)
    (hα : BC.LftLive Γ α) (halτ : BC.Value.AllLive Γ τ)
    (hty : HasType (Γ.kill α) v τ) :
    Value.RetargetResult Γ Λ v (.mutLoan α τ) where
  target := .virtualMutLoan α v τ
  sub := Subtype.mutLoanRight rfl rfl (Subtype.refl rfl) hty
  toBC := ToBC.virtualMutLoan rfl rfl
  allLive := ⟨hα, hal, halτ⟩
  wellTyped := WellTyped.virtualMutLoan rfl hwt
  vmlTyped := Value.VmlTyped.virtualMutLoan hvml hty
  mutLoanLinked := by
    intro Q ℓ α_s β τ_s τ_f hread
    cases hread with
    | virtualMutLoan hv _ hr =>
        injection hv with _ ev _
        subst ev
        exact hmut hr
    | _ => simp_all

def Value.RetargetResult.virtualMutLoanSame {Γ : LftCtx} {Λ : Finset LoanId}
    {v : Value} {α β : Lifetime} {τ τ' : BC.Value}
    (hal : Value.AllLive Γ v) (hwt : WellTyped Γ v) (hvml : v.VmlTyped Γ)
    (hmut : v.MutLoanLinked Γ)
    (hle : BC.LftLe Γ α β)
    (hsub : BC.Subtype (Γ.kill β) τ τ')
    (hβ : BC.LftLive Γ β) (halτ' : BC.Value.AllLive Γ τ')
    (hty : HasType (Γ.kill β) v τ') :
    Value.RetargetResult Γ Λ (.virtualMutLoan α v τ) (.mutLoan β τ') where
  target := .virtualMutLoan β v τ'
  sub := Subtype.virtualMutLoan rfl rfl hle hsub (Subtype.refl rfl) hty
  toBC := ToBC.virtualMutLoan rfl rfl
  allLive := ⟨hβ, hal, halτ'⟩
  wellTyped := WellTyped.virtualMutLoan rfl hwt
  vmlTyped := Value.VmlTyped.virtualMutLoan hvml hty
  mutLoanLinked := by
    intro Q ℓ α_s γ τ_s τ_f hread
    cases hread with
    | virtualMutLoan hv _ hr =>
        injection hv with _ ev _
        subst ev
        exact hmut hr
    | _ => simp_all

theorem Env.VmlTyped.value_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hvml : Env.VmlTyped Γ Ω) (hread : EnvRead Ω π v) :
    v.VmlTyped Γ := by
  intro P α w τ hr
  exact hvml (hread.append hr)

theorem Env.WellFormed.wellTyped_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω π v) :
    WellTyped Γ v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨pr, hpr, hval⟩ := Option.map_eq_some_iff.mp hlook
      have hwt := hwf.bindingsWt pr (List.mem_of_getElem? hpr)
      rw [hval] at hwt
      exact WellTyped.read hwt hr

theorem Env.WellFormed.allLive_of_envRead {Γ : LftCtx} {Ω : Env}
    {π : BC.Path} {v : Value}
    (hwf : Env.WellFormed Γ Ω) (hread : EnvRead Ω π v) :
    Value.AllLive Γ v := by
  cases hread with
  | base hlook hr =>
      obtain ⟨pr, hpr, hval⟩ := Option.map_eq_some_iff.mp hlook
      have hal := hwf.allLive pr (List.mem_of_getElem? hpr)
      rw [hval] at hal
      exact Value.AllLive.read hal hr

end BorrowCheck.LLBCA
