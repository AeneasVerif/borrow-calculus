module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsSharedImage

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Retain an OLD local BC-image bound through actual mixed preparation.
    The bound is shared: a generic whole-chain cyclic change is not assumed
    to preserve local images or to decrease them ordinarily. -/
theorem MatchPreparation.shared_image_bound
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {v : Value} {τ : BC.Value}
    (h : MatchPreparation D Δ Γ S Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre v) (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC τ) :
    ∃ w, EnvRead Ω' pre w ∧ BC.SharedSubtype D Δ.toBC Γ w.toBC τ := by
  induction h generalizing v with
  | initial h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      exact ⟨w, hr', by simpa only [← hv.toBC_eq] using hs⟩
  | @cyclic source target h =>
      have hi := h.refinement.preserves hinv
      have hwf : Env.WellFormedAndLive D Δ Γ S source := by
        simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
      have hwf' : Env.WellFormedAndLive D Δ Γ S target := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
      have hww := Env.wellFormed_read_at hwf'.bindingsWf hr'
      exact ⟨w, hr', BC.SharedSubtype.trans hwf.declsWf hww.toBC
        (hv.toBC_shared hwf.declsWf hvw hww) hs⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      have hi := h₁.refinement.preserves hinv
      obtain ⟨w, hr', hs'⟩ := ih₁ hinv hr hs
      exact ih₂ hi hr' hs'

/-- Resolved-image form of `MatchPreparation.shared_image_bound`. -/
theorem MatchPreparation.shared_image_bound_resolved
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {v : Value} {τ : BC.Value}
    (h : MatchPreparation D Δ Γ S Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre v) (hs : ResolvedSharedSubtype D Δ.toBC Γ S v.toBC τ) :
    ∃ w, EnvRead Ω' pre w ∧ ResolvedSharedSubtype D Δ.toBC Γ S w.toBC τ := by
  induction h generalizing v with
  | initial h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      exact ⟨w, hr', by simpa only [← hv.toBC_eq] using hs⟩
  | @cyclic source target h =>
      have hi := h.refinement.preserves hinv
      have hwf : Env.WellFormedAndLive D Δ Γ S source := by
        simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
      have hwf' : Env.WellFormedAndLive D Δ Γ S target := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      have hvw := Env.wellFormed_read_at hwf.bindingsWf hr
      have hww := Env.wellFormed_read_at hwf'.bindingsWf hr'
      exact ⟨w, hr', BC.SharedSubtype.transRule
        (ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S
          (hv.toBC_shared hwf.declsWf hvw hww) hww.toBC) hs⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      have hi := h₁.refinement.preserves hinv
      obtain ⟨w, hr', hs'⟩ := ih₁ hinv hr hs
      exact ih₂ hi hr' hs'

/-- Physical transparent entries only. Cyclic jumps deliberately have no
    entry here: their target must be obtained from the environment. -/
def Value.preparationChild : Value → Option (PathElem × Value)
  | .shrLoan _ _ _ v => some (.loan, v)
  | .fakeMutLoan _ v => some (.loan, v)
  | .virtualMutLoan _ _ v _ _ => some (.loan, v)
  | .deadMutBorrow _ _ _ (some v) => some (.bot, v)
  | .deadShrBorrow _ _ (some v) => some (.bot, v)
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
    {v child : Value} {e : PathElem} {σ : BC.Value}
    (he : v.preparationChild = some (e, child))
    (h : SharedSubtypeVT D Δ Γ S child σ) : SharedSubtypeVT D Δ Γ S v σ := by
  unfold Value.preparationChild at he
  split at he
  case h_1 => cases he; exact .shrLoanLeft rfl h
  case h_2 => cases he; exact .fakeMutLoanSkip rfl h
  case h_3 => cases he; exact .virtualMutLoanSkip rfl h
  case h_4 => cases he; exact .deadMutBorrowSkip rfl h
  case h_5 => cases he; exact .deadShrBorrowSkip rfl h
  case h_6 => cases he; exact .botEnter rfl h
  case h_7 => cases he

theorem InitialViews.preparationChild
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w child : Value} {e : PathElem} (h : InitialViews D Δ Γ S v w)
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
  case h_1 | h_2 | h_3 =>
      cases he
      obtain ⟨child', rfl, hc⟩ := h.invert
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
  | enterDeadMutBorrow hv hk hp | enterDeadShrBorrow hv hk hp | enterVirtualBottom hv hp =>
      subst v
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hQ hk hp
  | cyclicMutLoan hv hb hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | enterReservedLoan hv hk hp | cyclicResBorrow hv hQ hk hl hp
  | enterActivatedResLoan hv hp | enterActivatedResBorrow hv hp =>
      subst v
      simp only [Value.preparationChild, reduceCtorEq] at he

/-- Rebuild an actual transparent parent after preparing its actual physical
    child. Environment-read functionality identifies the transported child. -/
theorem MatchPreparation.rebuild_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {pre : Path} {v child child' : Value} {e : PathElem} {σ : BC.Value}
    (h : MatchPreparation D Δ Γ S Ω Ω') (hr : EnvRead Ω pre v)
    (he : v.preparationChild = some (e, child))
    (hr' : EnvRead Ω' (pre ++ [e]) child') (hs : SharedSubtypeVT D Δ Γ S child' σ) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γ S w σ := by
  have hi {v w} (h : InitialViews D Δ Γ S v w)
      (hp : ∃ c, v.preparationChild = some (e, c)) :
      ∃ c, w.preparationChild = some (e, c) := by
    obtain ⟨c, hc⟩ := hp
    exact h.preparationChild hc
  have hc {v w} (h : CyclicRepr D Δ Γ v w)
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
    {v child : Value} {e : PathElem} {σ : BC.Value}
    (he : v.sharedPreparationChild = some (e, child))
    (h : SharedSubtypeVT D Δ Γ S child σ) : SharedSubtypeVT D Δ Γ S v σ := by
  unfold Value.sharedPreparationChild at he
  split at he
  case h_1 => cases he; exact .activatedResLoanSkip rfl h
  case h_2 => cases he; exact .activatedResBorrowSkip rfl h
  case h_3 => exact h.preparation_parent he

theorem InitialViews.sharedPreparationChild
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w child : Value} {e : PathElem} (h : InitialViews D Δ Γ S v w)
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
      case h_1 | h_2 | h_3 =>
          cases he
          obtain ⟨child', rfl, hc⟩ := h.invert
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
  | enterDeadMutBorrow hv hk hp | enterDeadShrBorrow hv hk hp | enterVirtualBottom hv hp
  | enterActivatedResLoan hv hp | enterActivatedResBorrow hv hp =>
      subst v
      simp only [Value.sharedPreparationChild, Value.preparationChild,
        Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hQ hk hp
  | cyclicMutLoan hv hb hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | enterReservedLoan hv hk hp | cyclicResBorrow hv hQ hk hl hp =>
      subst v
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he

theorem MatchPreparation.rebuild_sharedTransparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {pre : Path} {v child child' : Value} {e : PathElem} {σ : BC.Value}
    (h : MatchPreparation D Δ Γ S Ω Ω') (hr : EnvRead Ω pre v)
    (he : v.sharedPreparationChild = some (e, child))
    (hr' : EnvRead Ω' (pre ++ [e]) child') (hs : SharedSubtypeVT D Δ Γ S child' σ) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γ S w σ := by
  have hi {v w} (h : InitialViews D Δ Γ S v w)
      (hp : ∃ c, v.sharedPreparationChild = some (e, c)) :
      ∃ c, w.sharedPreparationChild = some (e, c) := by
    obtain ⟨c, hc⟩ := hp
    exact h.sharedPreparationChild hc
  have hc {v w} (h : CyclicRepr D Δ Γ v w)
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
    {promise : BC.Value} {v : Value}
    (h : MatchPreparation D Δ Γ S Ω Ω')
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α promise v)) :
    ∃ w, EnvRead Ω' π (.mutBorrow ℓ α₀ α promise w) := by
  have hi {v w} (h : InitialViews D Δ Γ S v w)
      (hp : ∃ c, v = .mutBorrow ℓ α₀ α promise c) :
      ∃ c, w = .mutBorrow ℓ α₀ α promise c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  have hc {v w} (h : CyclicRepr D Δ Γ v w)
      (hp : ∃ c, v = .mutBorrow ℓ α₀ α promise c) :
      ∃ c, w = .mutBorrow ℓ α₀ α promise c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  obtain ⟨w, hr', c, rfl⟩ := h.read_property hi hc hr ⟨v, rfl⟩
  exact ⟨c, hr'⟩

theorem PlaceEval.mutBorrow_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {promise : BC.Value}
    {child out : Value} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.mutBorrow ℓ α₀ α promise child)
      (.deref :: Q) .immut out π) :
    PlaceEval Γ Ω (pre ++ [PathElem.deref]) child Q .immut out π := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | derefMutBorrow hv hQ hk hp => cases hv; cases hQ; exact hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp => cases hk
  | base hQ hout => cases hQ
  | derefBox hv hQ hp | derefShrBorrow hv hl hQ hk hp
  | enterDeadMutBorrow hv hk hp | enterDeadShrBorrow hv hk hp
  | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
  | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp => cases hv

theorem PlaceEval.not_cyclicMutBorrow_adt
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {P : Projs}
    {ℓ : LoanId} {α : Option Lifetime} {promise current : BC.Value} {child : Value}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : PlaceEval Γ Ω pre (.cyclicMutBorrow ℓ α promise current child)
      P .immut (.adt T n cons αs τs vs) π) : False := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | base hQ hout => cases hout
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hQ hk hp
  | enterDeadMutBorrow hv hk hp | enterDeadShrBorrow hv hk hp
  | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
  | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp => cases hv

theorem PlaceEval.tuple_step
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {values : List Value}
    {child out : Value} {i : Nat} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.tuple values) (.field i :: Q) .immut out π)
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
  | derefMutBorrowDerefCapa hv hQ hk hle hp | enterDeadMutBorrow hv hk hp
  | enterDeadShrBorrow hv hk hp | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | fieldAdt hv hi hQ hp => cases hv

theorem SharedSubtypeVT.tuple_fields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {values : List Value} {types : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ S (.tuple values) (.tuple types)) :
    ∃ hlen : values.length = types.length,
      ∀ i (hi : i < values.length), SharedSubtypeVT D Δ Γ S values[i] types[i] := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | resLoanDeadRight | resBorrowDeadRight =>
      simp_all only [reduceCtorEq]
  | tuple hv ht hlen hs => cases hv; cases ht; exact ⟨hlen, hs⟩
  | lit | var | mutBorrow | cyclicMutBorrow | deadMutBorrow | deadMutBorrowSkip
  | shrBorrow | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan
  | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | box | botBot | botEnter | adt | cons | bot | shrLoanLeft | mutLoanRight
  | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight => simp_all only [reduceCtorEq]

theorem MatchPreparation.rebuild_tuple
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {pre : Path} {values : List Value} {types : List BC.Value}
    {i : Nat} {child : Value} {new : BC.Value}
    (h : MatchPreparation D Δ Γ S Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre (.tuple values))
    (hs : SharedSubtypeVT D Δ Γ S (.tuple values) (.tuple types))
    (hi : i < types.length) (hr' : EnvRead Ω' (pre ++ [PathElem.field i]) child)
    (hs' : SharedSubtypeVT D Δ Γ S child new) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γ S w (.tuple (types.set i new)) := by
  have hinit {v w} (h : InitialViews D Δ Γ S v w) (hp : ∃ vs, v = .tuple vs) :
      ∃ ws, w = .tuple ws := by
    obtain ⟨vs, rfl⟩ := hp
    obtain ⟨ws, rfl, hvs⟩ := h.invert
    exact ⟨ws, rfl⟩
  have hcyc {v w} (h : CyclicRepr D Δ Γ v w) (hp : ∃ vs, v = .tuple vs) :
      ∃ ws, w = .tuple ws := by
    obtain ⟨vs, rfl⟩ := hp
    obtain ⟨ws, rfl, hvs⟩ := h.invert
    exact ⟨ws, rfl⟩
  obtain ⟨w, hroot, ws, rfl⟩ := h.read_property hinit hcyc hr ⟨values, rfl⟩
  obtain ⟨w', hroot', hsold⟩ := h.shared_observation hinv hr hs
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
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {values : List Value}
    {child out : Value} {i : Nat} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.adt T n cons αs τs values)
      (.field i :: Q) .immut out π) (hi : values[i]? = some child) :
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
  | derefMutBorrowDerefCapa hv hQ hk hle hp | enterDeadMutBorrow hv hk hp
  | enterDeadShrBorrow hv hk hp | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hQ hp => cases hv

theorem SharedSubtypeVT.cons_fields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs σs types : List BC.Value} {values : List Value}
    (h : SharedSubtypeVT D Δ Γ S (.adt T n cons αs τs values) (.cons T n σs types)) :
    ∃ hlenτ : τs.length = σs.length,
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] σs[j]) ∧
      ∃ hlen : values.length = types.length,
        ∀ i (hi : i < values.length), SharedSubtypeVT D Δ Γ S values[i] types[i] := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse | ifThenElseElim
  | ifThenElseKnownElim | ifThenElseKnownIntroTrue | ifThenElseKnownIntroFalse =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | resLoanDeadRight | resBorrowDeadRight =>
      simp_all only [reduceCtorEq]
  | cons hv ht hlenτ hh hlen hs => cases hv; cases ht; exact ⟨hlenτ, hh, hlen, hs⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow | deadMutBorrowSkip
  | shrBorrow | deadShrBorrow | deadShrBorrowSkip | mutLoan | virtualMutLoan
  | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | box | botBot | botEnter | adt | bot | shrLoanLeft | mutLoanRight
  | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight => simp_all only [reduceCtorEq]

theorem MatchPreparation.rebuild_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {pre : Path}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs σs types : List BC.Value} {values : List Value}
    {i : Nat} {child : Value} {new : BC.Value}
    (h : MatchPreparation D Δ Γ S Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω pre (.adt T n cons αs τs values))
    (hs : SharedSubtypeVT D Δ Γ S (.adt T n cons αs τs values) (.cons T n σs types))
    (hi : i < types.length) (hr' : EnvRead Ω' (pre ++ [PathElem.field i]) child)
    (hs' : SharedSubtypeVT D Δ Γ S child new) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γ S w (.cons T n σs (types.set i new)) := by
  have hinit {v w} (h : InitialViews D Δ Γ S v w)
      (hp : ∃ q as vs, v = .adt T n q as τs vs) :
      ∃ q as ws, w = .adt T n q as τs ws := by
    obtain ⟨q, as, vs, rfl⟩ := hp
    obtain ⟨ws, rfl, hvs⟩ := h.invert
    exact ⟨q, as, ws, rfl⟩
  have hcyc {v w} (h : CyclicRepr D Δ Γ v w)
      (hp : ∃ q as vs, v = .adt T n q as τs vs) :
      ∃ q as ws, w = .adt T n q as τs ws := by
    obtain ⟨q, as, vs, rfl⟩ := hp
    obtain ⟨q', as', ws, rfl, hq, hvs⟩ := h.invert
    exact ⟨q', as', ws, rfl⟩
  obtain ⟨w, hroot, q, as, ws, rfl⟩ := h.read_property hinit hcyc hr ⟨cons, αs, values, rfl⟩
  obtain ⟨w', hroot', hsold⟩ := h.shared_observation hinv hr hs
  cases hroot.det hroot'
  obtain ⟨hlenτ, hh, hlen, hfields⟩ := hsold.cons_fields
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

/-- Continue the ORIGINAL ADT evaluation after an independently derived
    prefix, such as the stored projections in a shared-borrow link. Prefix
    endpoints may be transparent wrappers; no arbitrary-value determinism is
    assumed. -/
theorem PlaceEval.adt_suffix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    (hwf : Env.WellFormed D Δ Γ S Ω allow)
    {pre middle finish : Path} {v w : Value} {P Q : Projs} {k : Capa}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (hp : PlaceEval Γ Ω pre v P k w middle)
    (hfull : PlaceEval Γ Ω pre v (P ++ Q) .immut (.adt T n cons αs τs vs) finish) :
    PlaceEval Γ Ω middle w Q .immut (.adt T n cons αs τs vs) finish := by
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
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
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
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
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
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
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
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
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
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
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
      | derefShrBorrow hv hl hP hk hrec | enterDeadMutBorrow hv hk hrec
      | enterDeadShrBorrow hv hk hrec | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec | fieldAdt hv hi hP hrec => cases hv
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
      | derefBox hv hP hrec | derefShrBorrow hv hl hP hk hrec
      | enterDeadMutBorrow hv hk hrec | enterDeadShrBorrow hv hk hrec
      | enterSharedLoan hv hk hrec | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
  | derefShrBorrow hv hloan hP hk hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | derefShrBorrow hv hloan' hP hk hrec =>
          cases hv
          subst_vars
          have hpath := hwf.loanUnique hloan hloan' rfl rfl
          cases hpath
          cases hloan.det hloan'
          change PlaceEval Γ Ω _ _ (_ ++ (_ ++ Q)) .immut _ _ at hrec
          rw [← List.append_assoc] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterDeadMutBorrow hv hk hrec | enterDeadShrBorrow hv hk hrec
      | enterSharedLoan hv hk hrec | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
  | enterDeadMutBorrow hv hk hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterDeadMutBorrow hv hk hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hP hk hrec | enterDeadShrBorrow hv hk hrec
      | enterSharedLoan hv hk hrec | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
  | enterDeadShrBorrow hv hk hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterDeadShrBorrow hv hk hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hP hk hrec | enterDeadMutBorrow hv hk hrec
      | enterSharedLoan hv hk hrec | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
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
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hP hk hrec | enterDeadMutBorrow hv hk hrec
      | enterDeadShrBorrow hv hk hrec | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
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
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hP hk hrec | enterDeadMutBorrow hv hk hrec
      | enterDeadShrBorrow hv hk hrec | enterSharedLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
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
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hP hk hrec | enterDeadMutBorrow hv hk hrec
      | enterDeadShrBorrow hv hk hrec | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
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
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hP hk hrec | enterDeadMutBorrow hv hk hrec
      | enterDeadShrBorrow hv hk hrec | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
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
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hP hk hrec | enterDeadMutBorrow hv hk hrec
      | enterDeadShrBorrow hv hk hrec | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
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
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterDeadMutBorrow hv hk hrec
      | enterDeadShrBorrow hv hk hrec | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec
      | fieldAdt hv hi hP hrec => cases hv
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
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterDeadMutBorrow hv hk hrec
      | enterDeadShrBorrow hv hk hrec | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec => cases hv

end BorrowCheck.LLBCA

end
