module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsSharedImage

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Retain an OLD local BC-image bound through actual mixed preparation.
    The bound is shared: a generic whole-chain cyclic change is not assumed
    to preserve local images or to decrease them ordinarily. -/
theorem MatchPreparation.shared_image_bound_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γr : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {v : Value} {τ : BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hΓ : BC.Ctx.Le (Env.hctx Γ Ω) Γr)
    (hr : EnvRead Ω pre v) (hs : BC.SharedSubtype D Δ.toBC Γr v.toBC τ) :
    ∃ w, EnvRead Ω' pre w ∧ BC.SharedSubtype D Δ.toBC Γr w.toBC τ := by
  induction h generalizing v with
  | initial h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      exact ⟨w, hr', by simpa only [← hv.toBC_eq] using hs⟩
  | @cyclic source target h =>
      have hi := h.refinement.preserves hinv
      have hwf : Env.WellFormedAndLive D Δ Γ source := by
        simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
      have hwf' : Env.WellFormedAndLive D Δ Γ target := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      have hvw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      have hww := Env.wellFormed_read_at hwf'.bindingsWf hr' hwf'.declsWf
      simp only [h.refinement.hctx_eq hwf.declsWf] at hww
      exact ⟨w, hr', BC.SubtypeM.trans ((hv.toBC_shared hwf.declsWf hvw hww).mono hΓ) hs⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      have hi := h₁.refinement.preserves hinv
      obtain ⟨w, hr', hs'⟩ := ih₁ hinv hΓ hr hs
      exact ih₂ hi (by rw [h₁.refinement.hctx_eq hinv.core.wellFormedAndLive.declsWf]; exact hΓ)
        hr' hs'

/-- Physical transparent entries only. Cyclic jumps deliberately have no
    entry here: their target must be obtained from the environment. -/
def Value.preparationChild : Value → Option (PathElem × Value)
  | .shrLoan _ _ _ v => some (.loan, v)
  | .fakeMutLoan _ v => some (.loan, v)
  | .virtualMutLoan _ _ v _ _ => some (.loan, v)
  | .deadMutBorrow _ _ _ _ _ (some v) => some (.bot, v)
  | .deadShrBorrow _ _ _ (some v) => some (.bot, v)
  | .bot (some v) _ => some (.bot, v)
  | _ => none

theorem Value.preparationChild_read
    {v child : Value} {e : PathElem} (h : v.preparationChild = some (e, child)) :
    Read v [e] child := by
  unfold preparationChild at h
  split at h
  case h_1 => cases h; exact .shrLoan rfl rfl (.base rfl rfl)
  case h_2 => cases h; exact .fakeMutLoan rfl rfl (.base rfl rfl)
  case h_3 => cases h; exact .virtualMutLoan rfl rfl (.base rfl rfl)
  case h_4 => cases h; exact .deadMutBorrow rfl rfl (.base rfl rfl)
  case h_5 => cases h; exact .deadShrBorrow rfl rfl (.base rfl rfl)
  case h_6 => cases h; exact .bot rfl rfl (.base rfl rfl)
  case h_7 => cases h

theorem Value.preparationChild_size
    {v child : Value} {e : PathElem} (h : v.preparationChild = some (e, child)) :
    sizeOf child < sizeOf v := by
  unfold preparationChild at h
  split at h
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 =>
      cases h
      simp
      omega
  case h_7 => cases h

theorem SharedSubtypeVT.preparation_parent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v child : Value} {e : PathElem} {σ : BC.Ty}
    (he : v.preparationChild = some (e, child))
    (h : SharedSubtypeVT D Δ Γ child σ) : SharedSubtypeVT D Δ Γ v σ := by
  unfold Value.preparationChild at he
  split at he
  case h_1 => cases he; exact .shrLoanLeft rfl h
  case h_2 => cases he; exact .fakeMutLoanSkip rfl h
  case h_3 => cases he; exact .virtualMutLoanSkip rfl h
  case h_4 => cases he; exact .deadMutBorrowEnter rfl h
  case h_5 => cases he; exact .deadShrBorrowEnter rfl h
  case h_6 => cases he; exact .botEnter rfl h
  case h_7 => cases he

theorem InitialViews.preparationChild
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w child : Value} {e : PathElem} (h : InitialViews D Δ Γ v w)
    (he : v.preparationChild = some (e, child)) :
    ∃ child', w.preparationChild = some (e, child') := by
  unfold Value.preparationChild at he
  split at he
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 =>
      cases he
      obtain ⟨child', rfl, hc⟩ := h.invert
      exact ⟨child', rfl⟩
  case h_7 => cases he

theorem CyclicRepr.preparationChild
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w child : Value} {e : PathElem} (h : CyclicRepr D Δ Γ v w)
    (he : v.preparationChild = some (e, child)) :
    ∃ child', w.preparationChild = some (e, child') := by
  unfold Value.preparationChild at he
  split at he
  case h_1 =>
      cases he
      obtain ⟨vis', child', rfl, -, hc⟩ := h.invert
      exact ⟨child', rfl⟩
  case h_2 =>
      cases he
      obtain ⟨child', rfl, hc⟩ := h.invert
      exact ⟨child', rfl⟩
  case h_3 =>
      cases he
      obtain ⟨child', τs', rfl, -, hc⟩ := h.invert
      exact ⟨child', rfl⟩
  case h_4 | h_5 | h_6 =>
      cases he
      obtain ⟨child', rfl, hc⟩ := h.invert
      obtain ⟨c, rfl, hc⟩ := hc.some
      exact ⟨c, rfl⟩
  case h_7 => cases he

theorem PlaceEval.preparationChild
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path}
    {v child out : Value} {Q : Projs} {e : PathElem}
    (h : PlaceEval Γ Ω pre v Q .immut out π)
    (he : v.preparationChild = some (e, child)) (hn : Q ≠ []) :
    PlaceEval Γ Ω (pre ++ [e]) child Q .immut out π := by
  cases h with
  | ifThenElse hv =>
      subst v
      cases he
  | base hQ hout => exact (hn hQ).elim
  | enterSharedLoan hv hk hp | enterFakeMutLoan hv hp | enterVirtualMutLoan hv hk hp
  | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp | enterVirtualBottom hv hp =>
      subst v
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefPinnedMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hk hp
  | cyclicMutLoan hv hb hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
      | fieldVariants hv hi hQ hp
  | enterReservedLoan hv hk hp | cyclicResBorrow hv hQ hk hl hp
  | enterActivatedResLoan hv hp | enterActivatedResBorrow hv hp =>
      subst v
      simp only [Value.preparationChild, reduceCtorEq] at he

/-- Rebuild an actual transparent parent after preparing its actual physical
    child. Environment-read functionality identifies the transported child. -/
theorem MatchPreparation.rebuild_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {pre : Path} {v child child' : Value} {e : PathElem} {σ : BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω') (hr : EnvRead Ω pre v)
    (he : v.preparationChild = some (e, child))
    (hr' : EnvRead Ω' (pre ++ [e]) child') (hs : SharedSubtypeVT D Δ Γ child' σ) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γ w σ := by
  have hi {Γ' v w} (h : InitialViews D Δ Γ' v w)
      (hp : ∃ c, v.preparationChild = some (e, c)) :
      ∃ c, w.preparationChild = some (e, c) := by
    obtain ⟨c, hc⟩ := hp
    exact h.preparationChild hc
  have hc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w)
      (hp : ∃ c, v.preparationChild = some (e, c)) :
      ∃ c, w.preparationChild = some (e, c) := by
    obtain ⟨c, hc⟩ := hp
    exact h.preparationChild hc
  obtain ⟨w, hroot, c, hchild⟩ := h.read_property hi hc hr ⟨child, he⟩
  have heq := (hroot.append (Value.preparationChild_read hchild)).det hr'
  subst c
  exact ⟨w, hroot, hs.preparation_parent hchild⟩

/-- These entries preserve shared observations, not arbitrary BC-image bounds:
    activated wrappers keep their reserved metadata while their payload changes. -/
def Value.sharedPreparationChild (v : Value) : Option (PathElem × Value) :=
  match v with
  | .activatedResLoan _ _ _ _ _ child => some (.loan, child)
  | .activatedResBorrow _ _ _ _ child => some (.loan, child)
  | v => v.preparationChild

theorem Value.sharedPreparationChild_read
    {v child : Value} {e : PathElem}
    (h : v.sharedPreparationChild = some (e, child)) : Read v [e] child := by
  unfold sharedPreparationChild at h
  split at h
  case h_1 => cases h; exact .activatedResLoan rfl rfl (.base rfl rfl)
  case h_2 => cases h; exact .activatedResBorrow rfl rfl (.base rfl rfl)
  case h_3 => exact preparationChild_read h

theorem Value.sharedPreparationChild_size
    {v child : Value} {e : PathElem}
    (h : v.sharedPreparationChild = some (e, child)) : sizeOf child < sizeOf v := by
  unfold sharedPreparationChild at h
  split at h
  case h_1 | h_2 =>
      cases h
      simp
      omega
  case h_3 => exact preparationChild_size h

theorem SharedSubtypeVT.sharedPreparation_parent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v child : Value} {e : PathElem} {σ : BC.Ty}
    (he : v.sharedPreparationChild = some (e, child))
    (h : SharedSubtypeVT D Δ Γ child σ) : SharedSubtypeVT D Δ Γ v σ := by
  unfold Value.sharedPreparationChild at he
  split at he
  case h_1 => cases he; exact .activatedResLoanSkip rfl h
  case h_2 => cases he; exact .activatedResBorrowSkip rfl h
  case h_3 => exact h.preparation_parent he

theorem InitialViews.sharedPreparationChild
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w child : Value} {e : PathElem} (h : InitialViews D Δ Γ v w)
    (he : v.sharedPreparationChild = some (e, child)) :
    ∃ child', w.sharedPreparationChild = some (e, child') := by
  unfold Value.sharedPreparationChild at he
  split at he
  case h_1 | h_2 =>
      cases he
      obtain ⟨child', rfl, hc⟩ := h.invert
      exact ⟨child', rfl⟩
  case h_3 =>
      unfold Value.preparationChild at he
      split at he
      case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 =>
          cases he
          obtain ⟨child', rfl, hc⟩ := h.invert
          exact ⟨child', rfl⟩
      case h_7 => cases he

theorem CyclicRepr.sharedPreparationChild
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w child : Value} {e : PathElem} (h : CyclicRepr D Δ Γ v w)
    (he : v.sharedPreparationChild = some (e, child)) :
    ∃ child', w.sharedPreparationChild = some (e, child') := by
  unfold Value.sharedPreparationChild at he
  split at he
  case h_1 =>
      cases he
      obtain ⟨child', f', rfl, hf, hc⟩ := h.invert
      exact ⟨child', rfl⟩
  case h_2 =>
      cases he
      obtain ⟨child', p', rfl, hp, hc⟩ := h.invert
      exact ⟨child', rfl⟩
  case h_3 =>
      unfold Value.preparationChild at he
      split at he
      case h_1 =>
          cases he
          obtain ⟨vis', child', rfl, -, hc⟩ := h.invert
          exact ⟨child', rfl⟩
      case h_2 =>
          cases he
          obtain ⟨child', rfl, hc⟩ := h.invert
          exact ⟨child', rfl⟩
      case h_3 =>
          cases he
          obtain ⟨child', τs', rfl, -, hc⟩ := h.invert
          exact ⟨child', rfl⟩
      case h_4 | h_5 | h_6 =>
          cases he
          obtain ⟨cached, rfl, hc⟩ := h.invert
          obtain ⟨child', rfl, hc⟩ := hc.some
          exact ⟨child', rfl⟩
      case h_7 => cases he

theorem PlaceEval.sharedPreparationChild
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path}
    {v child out : Value} {Q : Projs} {e : PathElem}
    (h : PlaceEval Γ Ω pre v Q .immut out π)
    (he : v.sharedPreparationChild = some (e, child)) (hn : Q ≠ []) :
    PlaceEval Γ Ω (pre ++ [e]) child Q .immut out π := by
  cases h with
  | ifThenElse hv =>
      subst v
      cases he
  | base hQ hout => exact (hn hQ).elim
  | enterSharedLoan hv hk hp | enterFakeMutLoan hv hp | enterVirtualMutLoan hv hk hp
  | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp | enterVirtualBottom hv hp
  | enterActivatedResLoan hv hp | enterActivatedResBorrow hv hp =>
      subst v
      simp only [Value.sharedPreparationChild, Value.preparationChild,
        Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefPinnedMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hk hp
  | cyclicMutLoan hv hb hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
      | fieldVariants hv hi hQ hp
  | enterReservedLoan hv hk hp | cyclicResBorrow hv hQ hk hl hp =>
      subst v
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he

theorem MatchPreparation.rebuild_sharedTransparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γr : BC.LftCtx}
    {Ω Ω' : Env} {pre : Path} {v child child' : Value} {e : PathElem} {σ : BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω') (hr : EnvRead Ω pre v)
    (he : v.sharedPreparationChild = some (e, child))
    (hr' : EnvRead Ω' (pre ++ [e]) child') (hs : SharedSubtypeVT D Δ Γr child' σ) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γr w σ := by
  have hi {Γ' v w} (h : InitialViews D Δ Γ' v w)
      (hp : ∃ c, v.sharedPreparationChild = some (e, c)) :
      ∃ c, w.sharedPreparationChild = some (e, c) := by
    obtain ⟨c, hc⟩ := hp
    exact h.sharedPreparationChild hc
  have hc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w)
      (hp : ∃ c, v.sharedPreparationChild = some (e, c)) :
      ∃ c, w.sharedPreparationChild = some (e, c) := by
    obtain ⟨c, hc⟩ := hp
    exact h.sharedPreparationChild hc
  obtain ⟨w, hroot, c, hchild⟩ := h.read_property hi hc hr ⟨child, he⟩
  have heq := (hroot.append (Value.sharedPreparationChild_read hchild)).det hr'
  subst c
  exact ⟨w, hroot, hs.sharedPreparation_parent hchild⟩

theorem MatchPreparation.read_mutBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {promise₀ promise : BC.Ty} {v : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α promise₀ promise v)) :
    ∃ w, EnvRead Ω' π (.mutBorrow ℓ α₀ α promise₀ promise w) := by
  have hi {Γ' v w} (h : InitialViews D Δ Γ' v w)
      (hp : ∃ c, v = .mutBorrow ℓ α₀ α promise₀ promise c) :
      ∃ c, w = .mutBorrow ℓ α₀ α promise₀ promise c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  have hc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w)
      (hp : ∃ c, v = .mutBorrow ℓ α₀ α promise₀ promise c) :
      ∃ c, w = .mutBorrow ℓ α₀ α promise₀ promise c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  obtain ⟨w, hr', c, rfl⟩ := h.read_property hi hc hr ⟨v, rfl⟩
  exact ⟨c, hr'⟩

theorem MatchPreparation.read_pinnedMutBorrow
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {promise₀ promise current : BC.Ty} {v : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c promise₀ promise current v)) :
    ∃ w, EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ β_c promise₀ promise current w) := by
  have hi {Γ' v w} (h : InitialViews D Δ Γ' v w)
      (hp : ∃ c, v = .pinnedMutBorrow ℓ α₀ β_c promise₀ promise current c) :
      ∃ c, w = .pinnedMutBorrow ℓ α₀ β_c promise₀ promise current c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  have hc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w)
      (hp : ∃ c, v = .pinnedMutBorrow ℓ α₀ β_c promise₀ promise current c) :
      ∃ c, w = .pinnedMutBorrow ℓ α₀ β_c promise₀ promise current c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  obtain ⟨w, hr', c, rfl⟩ := h.read_property hi hc hr ⟨v, rfl⟩
  exact ⟨c, hr'⟩

theorem PlaceEval.pinnedMutBorrow_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {promise₀ promise current : BC.Ty}
    {child out : Value} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.pinnedMutBorrow ℓ α₀ β_c promise₀ promise current child)
      (.deref :: Q) .immut out π) :
    PlaceEval Γ Ω (pre ++ [PathElem.deref]) child Q .immut out π := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | derefPinnedMutBorrow hv hQ hk hp => cases hv; cases hQ; exact hp
  | base hQ hout => cases hQ
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hk hp
  | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
  | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp
  | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp | fieldVariants hv hi hQ hp => cases hv

theorem PlaceEval.mutBorrow_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {promise₀ promise : BC.Ty}
    {child out : Value} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.mutBorrow ℓ α₀ α promise₀ promise child)
      (.deref :: Q) .immut out π) :
    PlaceEval Γ Ω (pre ++ [PathElem.deref]) child Q .immut out π := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | derefMutBorrow hv hQ hk hp => cases hv; cases hQ; exact hp
  | derefPinnedMutBorrow hv hQ hk hp => cases hv
  | derefMutBorrowDerefCapa hv hQ hk hle hp => cases hk
  | base hQ hout => cases hQ
  | derefBox hv hQ hp | derefShrBorrow hv hl hk hp
  | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
  | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp
  | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp
  | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp | fieldVariants hv hi hQ hp => cases hv

theorem PlaceEval.not_cyclicMutBorrow_adt
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {P : Projs}
    {ℓ : LoanId} {α : Option Lifetime} {promise₀ promise current₀ current : BC.Ty} {child : Value}
    {T : String} {n : Nat} {out : Value}
    (h : PlaceEval Γ Ω pre (.cyclicMutBorrow ℓ Α_c α promise₀ promise current₀ current child)
      P .immut out π) (hleaf : out.ConsLeaf T n) : False := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | base hQ hout =>
      rcases hleaf with ⟨cons, αs, τs, vs, ηs, ζ, φ, rfl⟩ | ⟨τs, vs, V, rfl⟩
      · cases hout
      · cases hout
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefPinnedMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hk hp
  | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
  | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp
  | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp
  | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp | fieldVariants hv hi hQ hp => cases hv

theorem PlaceEval.tuple_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {values : List Value}
    {child out : Value} {i : Nat} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.tuple values) (.tupleField i :: Q) .immut out π)
    (hi : values[i]? = some child) :
    PlaceEval Γ Ω (pre ++ [PathElem.field i]) child Q .immut out π := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | fieldTuple hv hget hQ hp =>
      cases hv
      cases hQ
      cases Option.some.inj (hi.symm.trans hget)
      exact hp
  | base hQ hout => cases hQ
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefPinnedMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp
  | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp
  | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp | fieldAdt hv hi hQ hp
      | fieldVariants hv hi hQ hp => cases hv

theorem SharedSubtypeVT.tuple_fields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {values : List Value} {types : List BC.Ty}
    (h : SharedSubtypeVT D Δ Γ (.tuple values) (.tuple types)) :
    ∃ hlen : values.length = types.length,
      ∀ i (hi : i < values.length), SharedSubtypeVT D Δ Γ values[i] types[i] := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | resLoanDeadRight | resBorrowRight =>
      simp_all only [reduceCtorEq]
  | tuple hv ht hlen hs => cases hv; cases ht; exact ⟨hlen, hs⟩
  | lit | var | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | folded | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan
  | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | box | botBot | botEnter | adt | variants | consVariants | variantsAdt | variantsCons | cons
  | bot | shrLoanLeft | mutLoanRight
  | shrLoanRight | fnPtr | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight
  | mutBorrowDeadRight => simp_all only [reduceCtorEq]

theorem MatchPreparation.rebuild_tuple
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γr : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {values : List Value} {types : List BC.Ty}
    {i : Nat} {child : Value} {new : BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hΓ : BC.Ctx.Le (Env.hctx Γ Ω) Γr)
    (hr : EnvRead Ω pre (.tuple values))
    (hs : SharedSubtypeVT D Δ Γr (.tuple values) (.tuple types))
    (hi : i < types.length) (hr' : EnvRead Ω' (pre ++ [PathElem.field i]) child)
    (hs' : SharedSubtypeVT D Δ Γr child new) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γr w (.tuple (types.set i new)) := by
  have hinit {Γ' v w} (h : InitialViews D Δ Γ' v w) (hp : ∃ vs, v = .tuple vs) :
      ∃ ws, w = .tuple ws := by
    obtain ⟨vs, rfl⟩ := hp
    obtain ⟨ws, rfl, hvs⟩ := h.invert
    exact ⟨ws, rfl⟩
  have hcyc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w) (hp : ∃ vs, v = .tuple vs) :
      ∃ ws, w = .tuple ws := by
    obtain ⟨vs, rfl⟩ := hp
    obtain ⟨ws, rfl, hvs⟩ := h.invert
    exact ⟨ws, rfl⟩
  obtain ⟨w, hroot, ws, rfl⟩ := h.read_property hinit hcyc hr ⟨values, rfl⟩
  obtain ⟨w', hroot', hsold⟩ := h.shared_observation_le hinv hΓ hr hs
  cases hroot.det hroot'
  obtain ⟨hlen, hfields⟩ := hsold.tuple_fields
  have hiw : i < ws.length := by omega
  have heq := (hroot.append
    (Read.fieldTuple rfl (List.getElem?_eq_getElem hiw) rfl (.base rfl rfl))).det hr'
  subst child
  refine ⟨.tuple ws, hroot, .tuple rfl rfl (by simpa using hlen) ?_⟩
  intro j hj
  by_cases heq : j = i
  · subst j
    simpa only [List.getElem_set_self] using hs'
  · simp only [List.getElem_set, if_neg (Ne.symm heq)]
    exact hfields j hj

theorem PlaceEval.adt_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {values : List Value}
    {child out : Value} {i : Nat} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.adt T n cons αs τs values ηs ζ φ)
      (.consField T n i :: Q) .immut out π) (hi : values[i]? = some child) :
    PlaceEval Γ Ω (pre ++ [PathElem.field i]) child Q .immut out π := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | fieldAdt hv hget hQ hp =>
      cases hv
      cases hQ
      cases Option.some.inj (hi.symm.trans hget)
      exact hp
  | base hQ hout => cases hQ
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefPinnedMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp
  | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp
  | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp | fieldTuple hv hi hQ hp
  | fieldVariants hv hi hQ hp => cases hv

theorem SharedSubtypeVT.cons_fields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs σs types : List BC.Ty} {values : List Value}
    (h : SharedSubtypeVT D Δ Γ (.adt T n cons αs τs values ηs ζ φ) (.cons T n σs types))
    (hh : (Value.adt T n cons αs τs values ηs ζ φ).FoldedHidden D) :
    ηs = [] ∧ ζ = none ∧ ∃ hlenτ : τs.length = σs.length,
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] σs[j]) ∧
      ∃ hlen : values.length = types.length,
        ∀ i (hi : i < values.length), SharedSubtypeVT D Δ Γ values[i] types[i] := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | resLoanDeadRight | resBorrowRight =>
      simp_all only [reduceCtorEq]
  | cons hv ht hlenτ hh hlen hs => cases hv; cases ht; exact ⟨rfl, rfl, hlenτ, hh, hlen, hs⟩
  | folded hv hne hs =>
      cases hv
      exact (hh.not_cons hne hs).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan
  | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | box | botBot | botEnter | adt | variants | consVariants | variantsAdt | variantsCons
  | bot | shrLoanLeft | mutLoanRight
  | shrLoanRight | fnPtr | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight
  | mutBorrowDeadRight => simp_all only [reduceCtorEq]

theorem MatchPreparation.rebuild_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γr : BC.LftCtx} {Ω Ω' : Env} {pre : Path}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs σs types : List BC.Ty} {values : List Value}
    {i : Nat} {child : Value} {new : BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hΓ : BC.Ctx.Le (Env.hctx Γ Ω) Γr)
    (hr : EnvRead Ω pre (.adt T n cons αs τs values ηs ζ φ))
    (hs : SharedSubtypeVT D Δ Γr (.adt T n cons αs τs values ηs ζ φ) (.cons T n σs types))
    (hi : i < types.length) (hr' : EnvRead Ω' (pre ++ [PathElem.field i]) child)
    (hs' : SharedSubtypeVT D Δ Γr child new) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γr w (.cons T n σs (types.set i new)) := by
  have hinit {Γ' v w} (h : InitialViews D Δ Γ' v w)
      (hp : ∃ q as vs ηs ζ φ, v = .adt T n q as τs vs ηs ζ φ ∧ v.FoldedHidden D) :
      ∃ q as ws ηs ζ φ, w = .adt T n q as τs ws ηs ζ φ ∧ w.FoldedHidden D := by
    obtain ⟨q, as, vs, ηs, ζ, φ, rfl, hfh⟩ := hp
    obtain ⟨ws, rfl, hvs⟩ := h.invert
    refine ⟨q, as, ws, ηs, ζ, φ, rfl, ?_⟩
    cases q with
    | true => trivial
    | false => exact hfh
  have hcyc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w)
      (hp : ∃ q as vs ηs ζ φ, v = .adt T n q as τs vs ηs ζ φ ∧ v.FoldedHidden D) :
      ∃ q as ws ηs ζ φ, w = .adt T n q as τs ws ηs ζ φ ∧ w.FoldedHidden D := by
    obtain ⟨q, as, vs, ηs, ζ, φ, rfl, hfh⟩ := hp
    obtain ⟨q', as', ws, ζ', φ', rfl, hq, -, hζq⟩ := h.invert
    refine ⟨q', as', ws, ηs, ζ', φ', rfl, ?_⟩
    cases q' with
    | true => trivial
    | false =>
        obtain ⟨rfl, -⟩ := hζq rfl
        rcases hq with ⟨rfl, rfl⟩ | ⟨-, hflip, -⟩
        · exact hfh
        · cases hflip
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨_, hw⟩ := hwf.wellFormed_of_envRead_hctx hr
  obtain ⟨w, hroot, q, as, ws, ηs', ζ', φ', rfl, hfh⟩ :=
    h.read_property hinit hcyc hr ⟨cons, αs, values, ηs, ζ, φ, rfl, hw.foldedHidden⟩
  obtain ⟨w', hroot', hsold⟩ := h.shared_observation_le hinv hΓ hr hs
  cases hroot.det hroot'
  obtain ⟨rfl, rfl, hlenτ, hh, hlen, hfields⟩ := hsold.cons_fields hfh
  have hiw : i < ws.length := by omega
  have heq := (hroot.append
    (Read.fieldAdt rfl (List.getElem?_eq_getElem hiw) rfl (.base rfl rfl))).det hr'
  subst child
  refine ⟨_, hroot, .cons rfl rfl hlenτ hh (by simpa using hlen) ?_⟩
  intro j hj
  by_cases heq : j = i
  · subst j
    simpa only [List.getElem_set_self] using hs'
  · simp only [List.getElem_set, if_neg (Ne.symm heq)]
    exact hfields j hj

theorem PlaceEval.variants_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path}
    {T : String} {n : Nat} {τs : List BC.Ty} {values : List Value}
    {V : List (Option (List BC.Ty))}
    {child out : Value} {i : Nat} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.variants T n τs values V)
      (.consField T n i :: Q) .immut out π) (hi : values[i]? = some child) :
    PlaceEval Γ Ω (pre ++ [PathElem.field i]) child Q .immut out π := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | fieldVariants hv hget hQ hp =>
      cases hv
      cases hQ
      cases Option.some.inj (hi.symm.trans hget)
      exact hp
  | base hQ hout => cases hQ
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefPinnedMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp
  | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp
  | enterDeadMutBorrow hv hp | enterDeadShrBorrow hv hp | fieldTuple hv hi hQ hp
  | fieldAdt hv hi hQ hp => cases hv

theorem SharedSubtypeVT.variantsCons_fields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {n : Nat} {V : List (Option (List BC.Ty))}
    {τs σs types : List BC.Ty} {values : List Value}
    (h : SharedSubtypeVT D Δ Γ (.variants T n τs values V) (.cons T n σs types)) :
    ∃ hlenτ : τs.length = σs.length,
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] σs[j]) ∧
      ∃ hlen : values.length = types.length,
        ∀ i (hi : i < values.length), SharedSubtypeVT D Δ Γ values[i] types[i] := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | resLoanDeadRight | resBorrowRight =>
      simp_all only [reduceCtorEq]
  | variantsCons hv ht hlenτ hh hlen hs => cases hv; cases ht; exact ⟨hlenτ, hh, hlen, hs⟩
  | folded hv => cases hv
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan
  | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | box | botBot | botEnter | adt | variants | consVariants | variantsAdt | cons
  | bot | shrLoanLeft | mutLoanRight
  | shrLoanRight | fnPtr | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight
  | mutBorrowDeadRight => simp_all only [reduceCtorEq]

/-- `MatchPreparation.rebuild_cons` for a set of variants seen as its constructor. The
    preparation may expose the set to its constructor (hidden cyclic snapshot), so the
    rebuilt root is an ADT value or still a set of variants. -/
theorem MatchPreparation.rebuild_variants
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γr : BC.LftCtx} {Ω Ω' : Env} {pre : Path}
    {T : String} {n : Nat} {V : List (Option (List BC.Ty))}
    {τs σs types : List BC.Ty} {values : List Value}
    {i : Nat} {child : Value} {new : BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hΓ : BC.Ctx.Le (Env.hctx Γ Ω) Γr)
    (hr : EnvRead Ω pre (.variants T n τs values V))
    (hs : SharedSubtypeVT D Δ Γr (.variants T n τs values V) (.cons T n σs types))
    (hi : i < types.length) (hr' : EnvRead Ω' (pre ++ [PathElem.field i]) child)
    (hs' : SharedSubtypeVT D Δ Γr child new) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γr w (.cons T n σs (types.set i new)) := by
  have hinit {Γ' v w} (h : InitialViews D Δ Γ' v w)
      (hp : (∃ q as vs ηs ζ φ, v = .adt T n q as τs vs ηs ζ φ ∧ v.FoldedHidden D) ∨
        (∃ vs W, v = .variants T n τs vs W)) :
      (∃ q as ws ηs ζ φ, w = .adt T n q as τs ws ηs ζ φ ∧ w.FoldedHidden D) ∨
        (∃ ws W, w = .variants T n τs ws W) := by
    rcases hp with ⟨q, as, vs, ηs, ζ, φ, rfl, hfh⟩ | ⟨vs, W, rfl⟩
    · obtain ⟨ws, rfl, -⟩ := h.invert
      refine Or.inl ⟨q, as, ws, ηs, ζ, φ, rfl, ?_⟩
      cases q with
      | true => trivial
      | false => exact hfh
    · obtain ⟨ws, rfl, -⟩ := h.invert
      exact Or.inr ⟨ws, W, rfl⟩
  have hcyc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w)
      (hp : (∃ q as vs ηs ζ φ, v = .adt T n q as τs vs ηs ζ φ ∧ v.FoldedHidden D) ∨
        (∃ vs W, v = .variants T n τs vs W)) :
      (∃ q as ws ηs ζ φ, w = .adt T n q as τs ws ηs ζ φ ∧ w.FoldedHidden D) ∨
        (∃ ws W, w = .variants T n τs ws W) := by
    rcases hp with ⟨q, as, vs, ηs, ζ, φ, rfl, hfh⟩ | ⟨vs, W, rfl⟩
    · obtain ⟨q', as', ws, ζ', φ', rfl, hq, -, hζq⟩ := h.invert
      refine Or.inl ⟨q', as', ws, ηs, ζ', φ', rfl, ?_⟩
      cases q' with
      | true => trivial
      | false =>
          obtain ⟨rfl, -⟩ := hζq rfl
          rcases hq with ⟨rfl, rfl⟩ | ⟨-, hflip, -⟩
          · exact hfh
          · cases hflip
    · rcases h.invert with ⟨ws, W', rfl, -, -⟩ | ⟨ws, rfl, -⟩
      · exact Or.inr ⟨ws, W', rfl⟩
      · exact Or.inl ⟨true, none, ws, [], none, false, rfl, trivial⟩
  obtain ⟨w, hroot, hw⟩ := h.read_property hinit hcyc hr (Or.inr ⟨values, V, rfl⟩)
  obtain ⟨w', hroot', hsold⟩ := h.shared_observation_le hinv hΓ hr hs
  cases hroot.det hroot'
  rcases hw with ⟨q, as, ws, ηs, ζ, φ, rfl, hfh⟩ | ⟨ws, W, rfl⟩
  · obtain ⟨rfl, rfl, hlenτ, hh, hlen, hfields⟩ := hsold.cons_fields hfh
    have hiw : i < ws.length := by omega
    have heq := (hroot.append
      (Read.fieldAdt rfl (List.getElem?_eq_getElem hiw) rfl (.base rfl rfl))).det hr'
    subst child
    refine ⟨_, hroot, .cons rfl rfl hlenτ hh (by simpa using hlen) ?_⟩
    intro j hj
    by_cases heq : j = i
    · subst j
      simpa only [List.getElem_set_self] using hs'
    · simp only [List.getElem_set, if_neg (Ne.symm heq)]
      exact hfields j hj
  · obtain ⟨hlenτ, hh, hlen, hfields⟩ := hsold.variantsCons_fields
    have hiw : i < ws.length := by omega
    have heq := (hroot.append
      (Read.fieldVariants rfl (List.getElem?_eq_getElem hiw) rfl (.base rfl rfl))).det hr'
    subst child
    refine ⟨_, hroot, .variantsCons rfl rfl hlenτ hh (by simpa using hlen) ?_⟩
    intro j hj
    by_cases heq : j = i
    · subst j
      simpa only [List.getElem_set_self] using hs'
    · simp only [List.getElem_set, if_neg (Ne.symm heq)]
      exact hfields j hj

/-- Continue the ORIGINAL ADT evaluation after an independently derived
    prefix, such as the stored projections in a shared-borrow link. Prefix
    endpoints may be transparent wrappers; no arbitrary-value determinism is
    assumed. -/
theorem PlaceEval.adt_suffix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allow)
    {pre middle finish : Path} {v w : Value} {P Q : Projs} {k : Capa}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    (hp : PlaceEval Γ Ω pre v P k w middle)
    (hfull : PlaceEval Γ Ω pre v (P ++ Q) .immut (.adt T n cons αs τs vs ηs ζ φ) finish) :
    PlaceEval Γ Ω middle w Q .immut (.adt T n cons αs τs vs ηs ζ φ) finish := by
  induction hp generalizing Q with
  | ifThenElse hv hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | base hP hout => cases hout
      | ifThenElse hv hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | derefPinnedMutBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
      | cyclicResBorrow hv => cases hv
  | enterReservedLoan hv hk hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv => cases hv
      | base hP hout => cases hout
      | enterReservedLoan hv hk hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | derefPinnedMutBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv
      | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterActivatedResLoan hv hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv => cases hv
      | base hP hout => cases hout
      | enterActivatedResLoan hv hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | derefPinnedMutBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv
      | enterReservedLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterActivatedResBorrow hv hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv => cases hv
      | base hP hout => cases hout
      | enterActivatedResBorrow hv hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | derefPinnedMutBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv
      | enterReservedLoan hv | enterActivatedResLoan hv | cyclicResBorrow hv => cases hv
  | cyclicResBorrow hv hP hk hloan hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv => cases hv
      | base hP hout => cases hP
      | cyclicResBorrow hv hP hk hloan' hrec =>
          cases hv
          cases hP
          have he := hwf.loanUnique hloan hloan' rfl rfl
          cases he
          cases hloan.det hloan'
          exact ih hrec
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | derefPinnedMutBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv => cases hv
  | base hP hout =>
      subst_vars
      exact hfull
  | derefBox hv hP hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | derefBox hv hP hrec =>
          cases hv
          cases hP
          exact ih hrec
      | derefMutBorrow hv hP hk hrec | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec
      | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec
      | fieldTuple hv hi hP hrec | fieldAdt hv hi hP hrec | fieldVariants hv hi hP hrec => cases hv
  | derefMutBorrow hv hP hk hp ih
  | derefMutBorrowDerefCapa hv hP hk hle hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | derefMutBorrow hv hP hk hrec =>
          cases hv
          cases hP
          exact ih hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec => cases hk
      | derefBox hv hP hrec | derefShrBorrow hv hl hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | enterSharedLoan hv hk hrec | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec | fieldVariants hv hi hP hrec => cases hv
  | derefPinnedMutBorrow hv hP hk hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | derefPinnedMutBorrow hv hP hk hrec =>
          cases hv
          cases hP
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec
      | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
  | derefShrBorrow hv hloan hk hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | derefShrBorrow hv hloan' hk hrec =>
          cases hv
          have hpath := hwf.loanUnique hloan hloan' rfl rfl
          cases hpath
          cases hloan.det hloan'
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec
      | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
  | enterSharedLoan hv hk hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterSharedLoan hv hk hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec
      | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
  | enterVirtualMutLoan hv hk hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterVirtualMutLoan hv hk hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec
      | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
  | enterFakeMutLoan hv hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterFakeMutLoan hv hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec
      | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
  | cyclicMutLoan hv hborrow hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | cyclicMutLoan hv hborrow' hrec =>
          cases hv
          have hpath := hwf.borrowUnique hborrow hborrow' rfl rfl
          cases hpath
          cases hborrow.det hborrow'
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | enterVirtualBottom hv hrec
      | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
  | enterVirtualBottom hv hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterVirtualBottom hv hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
  | enterDeadMutBorrow hv hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterDeadMutBorrow hv hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec | enterDeadShrBorrow hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
  | enterDeadShrBorrow hv hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterDeadShrBorrow hv hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec | enterDeadMutBorrow hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
  | fieldTuple hv hi hP hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | fieldTuple hv hi' hP hrec =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi')
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec
      | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
  | fieldAdt hv hi hP hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | fieldAdt hv hi' hP hrec =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi')
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec
      | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec
      | fieldTuple hv hi hP hrec
      | fieldVariants hv hi hP hrec => cases hv
  | fieldVariants hv hi hP hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | fieldVariants hv hi' hP hrec =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi')
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec
      | enterDeadMutBorrow hv hrec | enterDeadShrBorrow hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv

end BorrowCheck.LLBCA

end
