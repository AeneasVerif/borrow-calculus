module

public import BorrowCheck.LLBCA.Proofs.Sim.RuntimePreparation

@[expose] public section

namespace BorrowCheck.BC

/-- Heads whose constructor information is observable by immutable access. -/
def Value.ObservationHead : Value → Prop
  | .box _ | .tuple _ | .adt _ _ _ | .cons _ _ _ _ _
  | .mutBorrow (some _) _ _ | .shrBorrow (some _) _ => True
  | _ => False

/-- An actual image below a live observable head cannot be a dead borrow or
    bottom. A mutable loan can occur only with a dead lifetime. -/
theorem SharedSubtype.observation_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (hΓ : LLBCA.LftCtxWellFormed Γ) (ho : target.ObservationHead)
    (hl : target.AllValidLifetimes Γ) (h : SharedSubtype D Δ Γ source target) :
    match source with
    | .mutLoan α σ => LftDead Γ α ∧ SharedSubtype D Δ Γ σ target
    | .mutBorrow α _ _ | .shrBorrow α _ => ¬ LftDead Γ α
    | .bot _ => False
    | _ => True := by
  cases h with
  | refl heq =>
      subst source
      cases target with
      | lit l | var x | tuple ts | box t | adt T αs ts | cons T n αs ts fields => trivial
      | mutLoan α t | shrLoan α t | bot t => cases ho
      | mutBorrow α p t =>
          cases α with
          | none => cases ho
          | some α => intro hd; exact hΓ.not_live_of_dead hd hl.1
      | shrBorrow α t =>
          cases α with
          | none => cases ho
          | some α => intro hd; exact hΓ.not_live_of_dead hd hl.1
  | @mutBorrow _ _ _ α β p p' σ τ hv ht hge hc hs =>
      subst source
      subst target
      cases β with
      | none => cases ho
      | some β =>
          intro hd
          exact hΓ.not_live_of_dead (.leDead hd hge) hl.1
  | @shrBorrow _ _ _ α β σ τ hv ht hge hs =>
      subst source
      subst target
      cases β with
      | none => cases ho
      | some β =>
          intro hd
          exact hΓ.not_live_of_dead (.leDead hd hge) hl.1
  | mutLoan hv ht hle hs | shrLoan hv ht hs
  | mutLoanRight hv ht hs | shrLoanRight hv ht hs | bot hv ht hc =>
      subst target
      cases ho
  | box hv ht hs | tuple hv ht hlen hs | shrLoanLeft hv ht hs
  | adt hv ht hd hla ha hlt htargs | cons hv ht hh hlen hs
  | consAdt hv ht hd hh hn hf hlen hs | adtStruct hv ht hd hn hh hf hlen hs =>
      subst source
      trivial
  | mutLoanDeadLeft hv ht hd hs =>
      subst source
      subst ht
      exact ⟨hd, hs⟩
  | @mutBorrowDeadRight _ _ _ α p c ht hd hc =>
      subst target
      cases α with
      | none => cases ho
      | some α => exact (hΓ.not_live_of_dead hd hl.1).elim
  | @shrBorrowDeadRight _ _ _ α t ht hd hc =>
      subst target
      cases α with
      | none => cases ho
      | some α => exact (hΓ.not_live_of_dead hd hl.1).elim

/-- Recover structural image components at matching heads. Live target
    lifetimes exclude the dead-right rules for nonempty borrow views. -/
theorem SharedSubtype.structural_components
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (hΓ : LLBCA.LftCtxWellFormed Γ) (hl : target.AllValidLifetimes Γ)
    (h : SharedSubtype D Δ Γ source target) :
    match source, target with
    | .box σ, .box τ => SharedSubtype D Δ Γ σ τ
    | .mutBorrow α p σ, .mutBorrow (some β) q τ =>
        LftGe Γ α (some β) ∧ Compat D p q ∧ SharedSubtype D Δ Γ σ τ
    | .shrBorrow α σ, .shrBorrow (some β) τ =>
        LftGe Γ α (some β) ∧ SharedSubtype D Δ Γ σ τ
    | .tuple vs, .tuple ws =>
        ∃ hlen : vs.length = ws.length,
          ∀ i (hi : i < vs.length), SharedSubtype D Δ Γ vs[i] ws[i]
    | .cons T n αs τs vs, .cons U m βs σs ws =>
        U = T ∧ m = n ∧ SharedSubtype D Δ Γ (.adt T αs τs) (.adt U βs σs) ∧
          ∃ hlen : vs.length = ws.length,
            ∀ i (hi : i < vs.length), SharedSubtype D Δ Γ vs[i] ws[i]
    | _, _ => True := by
  cases h with
  | refl heq =>
      subst source
      cases target with
      | lit l | var x | mutLoan α σ | shrLoan α σ | adt T αs τs | bot σ => trivial
      | box σ => exact .refl rfl
      | mutBorrow α p σ =>
          cases α with
          | none => trivial
          | some α => exact ⟨.refl rfl, .refl rfl, .refl rfl⟩
      | shrBorrow α σ =>
          cases α with
          | none => trivial
          | some α => exact ⟨.refl rfl, .refl rfl⟩
      | tuple vs => exact ⟨rfl, fun i hi => .refl rfl⟩
      | cons T n αs τs vs =>
          exact ⟨rfl, rfl, .refl rfl, rfl, fun i hi => .refl rfl⟩
  | box hv ht hs => subst source; subst target; exact hs
  | @mutBorrow _ _ _ α β p p' σ τ hv ht hge hc hs =>
      subst source
      subst target
      cases β with
      | none => trivial
      | some β => exact ⟨hge, hc, hs⟩
  | @shrBorrow _ _ _ α β σ τ hv ht hge hs =>
      subst source
      subst target
      cases β with
      | none => trivial
      | some β => exact ⟨hge, hs⟩
  | tuple hv ht hlen hs => subst source; subst target; exact ⟨hlen, hs⟩
  | cons hv ht hh hlen hs =>
      subst source
      subst target
      exact ⟨rfl, rfl, hh, hlen, hs⟩
  | mutLoan hv ht hle hs | shrLoan hv ht hs | mutLoanDeadLeft hv ht hd hs
  | shrLoanLeft hv ht hs =>
      subst source
      trivial
  | mutLoanRight hv ht hs | shrLoanRight hv ht hs | bot hv ht hc =>
      subst target
      cases source with
      | lit l | var x | tuple ts | box t | adt T αs ts | cons T n αs ts fields
      | mutLoan α t | shrLoan α t | bot t | mutBorrow α p t | shrBorrow α t => trivial
  | adt hv ht hd hla ha hlt htargs | consAdt hv ht hd hh hn hf hlen hs
  | adtStruct hv ht hd hn hh hf hlen hs =>
      subst source
      subst target
      trivial
  | @mutBorrowDeadRight _ _ _ α p c ht hd hc =>
      subst target
      cases α with
      | none =>
          cases source with
          | lit l | var x | tuple ts | box t | adt T αs ts | cons T n αs ts fields
          | mutLoan α t | shrLoan α t | bot t | mutBorrow α p t | shrBorrow α t => trivial
      | some α => exact (hΓ.not_live_of_dead hd hl.1).elim
  | @shrBorrowDeadRight _ _ _ α t ht hd hc =>
      subst target
      cases α with
      | none =>
          cases source with
          | lit l | var x | tuple ts | box t | adt T αs ts | cons T n αs ts fields
          | mutLoan α t | shrLoan α t | bot t | mutBorrow α p t | shrBorrow α t => trivial
      | some α => exact (hΓ.not_live_of_dead hd hl.1).elim

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Opaque ended values and live ordinary loans cannot have an image below
    a live observable head, even if they admit other shared observations. -/
theorem Value.no_opaque_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value} {τ : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (ho : τ.ObservationHead) (hl : τ.AllValidLifetimes Γ)
    (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC τ) :
    match v with
    | .mutLoan .. | .virtualMutLoan .. | .cyclicMutBorrow ..
    | .deadMutBorrow .. | .deadShrBorrow .. | .bot .. => False
    | _ => True := by
  cases v with
  | lit l | var x c | tuple cs | box c | mutBorrow ℓ α₀ α p c
  | shrBorrow ℓ P α₀ τ₀ α τ | cyclicMutLoan vis ℓ α τ_f τs
  | fakeMutLoan α c | shrLoan vis ℓ α c | adt T n cons αs τs cs => trivial
  | mutLoan vis ℓ α₀ α τ_f τs =>
      cases vis with
      | false => exact hΓ.not_live_of_dead (hw.2.1 rfl) hv.2.1
      | true =>
          simp only [Value.toBC] at hs
          exact hΓ.not_live_of_dead (hs.observation_source hΓ ho hl).1 hv.2.1
  | virtualMutLoan α₀ α c τ_f τs =>
      simp only [Value.toBC] at hs
      exact hΓ.not_live_of_dead (hs.observation_source hΓ ho hl).1 hv.2.1
  | cyclicMutBorrow ℓ α p c inner =>
      simp only [Value.toBC] at hs
      exact (hs.observation_source hΓ ho hl) hw.2.1
  | deadMutBorrow α p c inner =>
      cases inner with
      | none =>
          simp only [Value.toBC] at hs
          exact (hs.observation_source hΓ ho hl) hw.2.1
      | some child =>
          simp only [Value.toBC] at hs
          exact (hs.observation_source hΓ ho hl) hw.2.1
  | deadShrBorrow α τ inner =>
      cases inner with
      | none =>
          simp only [Value.toBC] at hs
          exact (hs.observation_source hΓ ho hl) hw.1
      | some child =>
          simp only [Value.toBC] at hs
          exact (hs.observation_source hΓ ho hl) hw.1
  | bot inner τ =>
      simp only [Value.toBC] at hs
      exact hs.observation_source hΓ ho hl

/-- Under an OLD observable image bound, only shared loans and dead fake
    mutable loans are physical transparent cases. Their snapshot parents can
    be rebuilt from any reflected child observation. -/
theorem Value.preparationChild_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : LoanId → BC.Value}
    {v child : Value} {e : PathElem} {τ : BC.Value}
    (hD : D.WellFormed) (hΓ : LftCtxWellFormed Γ)
    (hw : v.WellFormed D Δ Γ Α allow) (hv : v.AllValidLifetimes Γ)
    (ho : τ.ObservationHead) (hl : τ.AllValidLifetimes Γ)
    (hr : v.preparationChild = some (e, child))
    (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC τ) :
    BC.SharedSubtype D Δ.toBC Γ child.toBC τ ∧
      (∀ η, BC.SharedSubtype D Δ.toBC Γ (child.cyclicSnapshot bases true).toBC η →
        BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshot bases true).toBC η) := by
  unfold Value.preparationChild at hr
  split at hr
  case h_1 =>
      cases hr
      rename_i vis ℓ α
      have hcw := hw.2
      cases vis with
      | false =>
          refine ⟨?_, ?_⟩
          · simpa only [Value.toBC] using hs
          · intro η hη
            simpa only [Value.cyclicSnapshot, Value.toBC] using hη
      | true =>
          have hi : BC.SharedSubtype D Δ.toBC Γ child.toBC (.shrLoan α child.toBC) :=
            .shrLoanRight rfl rfl (.refl rfl)
          have hc := BC.SharedSubtype.trans hD hcw.toBC hi
            (by simpa only [Value.toBC] using hs)
          refine ⟨hc, ?_⟩
          intro η hη
          simp only [Value.cyclicSnapshot, Value.toBC]
          exact .shrLoanLeft rfl rfl hη
  case h_2 =>
      cases hr
      simp only [Value.toBC] at hs
      obtain ⟨hd, hc⟩ := hs.observation_source hΓ ho hl
      refine ⟨hc, ?_⟩
      intro η hη
      simp only [Value.cyclicSnapshot, Value.toBC]
      exact .mutLoanDeadLeft rfl rfl hd hη
  case h_3 =>
      cases hr
      simp only [Value.toBC] at hs
      obtain ⟨hd, hc⟩ := hs.observation_source hΓ ho hl
      exact (hΓ.not_live_of_dead hd hv.2.1).elim
  case h_4 =>
      cases hr
      simp only [Value.toBC] at hs
      exact ((hs.observation_source hΓ ho hl) hw.2.1).elim
  case h_5 =>
      cases hr
      simp only [Value.toBC] at hs
      exact ((hs.observation_source hΓ ho hl) hw.1).elim
  case h_6 =>
      cases hr
      simp only [Value.toBC] at hs
      exact (hs.observation_source hΓ ho hl).elim
  case h_7 => cases hr

end BorrowCheck.LLBCA

end
