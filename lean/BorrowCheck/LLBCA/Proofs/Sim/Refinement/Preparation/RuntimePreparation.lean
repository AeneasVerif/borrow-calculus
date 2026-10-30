module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedStructInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsSharedImage

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Retain an OLD local BC-image bound through actual mixed preparation.
    The bound is shared: a generic whole-chain cyclic change is not assumed
    to preserve local images or to decrease them ordinarily. -/
theorem MatchPreparation.shared_image_bound
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {pre : Path} {v : Value} {τ : BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω pre v) (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC τ) :
    ∃ w, EnvRead Ω' pre w ∧ BC.SharedSubtype D Δ.toBC Γ w.toBC τ := by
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
      exact ⟨w, hr', (hv.toBC_shared hwf.declsWf hvw hww).transRule hs⟩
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
  case h_4 => cases h; exact .bot rfl rfl (.base rfl rfl)
  case h_5 => cases h

theorem Value.preparationChild_size
    {v child : Value} {e : PathElem} (h : v.preparationChild = some (e, child)) :
    sizeOf child < sizeOf v := by
  unfold preparationChild at h
  split at h
  case h_1 | h_2 | h_3 | h_4 =>
      cases h
      simp
      omega
  case h_5 => cases h

theorem SharedSubtypeVT.preparation_parent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {v child : Value} {e : PathElem} {σ : BC.Value}
    (he : v.preparationChild = some (e, child))
    (h : SharedSubtypeVT D Δ Γ m child σ) : SharedSubtypeVT D Δ Γ m v σ := by
  unfold Value.preparationChild at he
  split at he
  case h_1 => cases he; exact .shrLoanLeft rfl h
  case h_2 => cases he; exact .fakeMutLoanSkip rfl h
  case h_3 => cases he; exact .virtualMutLoanSkip rfl h
  case h_4 => cases he; exact .botEnter rfl h
  case h_5 => cases he

theorem InitialViews.preparationChild
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w child : Value} {e : PathElem} (h : InitialViews D Δ Γ v w)
    (he : v.preparationChild = some (e, child)) :
    ∃ child', w.preparationChild = some (e, child') := by
  unfold Value.preparationChild at he
  split at he
  case h_1 | h_2 | h_3 | h_4 =>
      cases he
      obtain ⟨child', rfl, hc⟩ := h.invert
      exact ⟨child', rfl⟩
  case h_5 => cases he

theorem CyclicRepr.preparationChild
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
  case h_4 =>
      cases he
      obtain ⟨child', rfl, hc⟩ := h.invert
      obtain ⟨c, rfl, hc⟩ := hc.some
      exact ⟨c, rfl⟩
  case h_5 => cases he

theorem PlaceEval.preparationChild
    {Γ : LftCtx} {Ω : Env} {pre π : Path}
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
  | enterVirtualBottom hv hp =>
      subst v
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hk hp
  | cyclicMutLoan hv hb hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | enterReservedLoan hv hk hp | cyclicResBorrow hv hQ hk hl hp
  | enterActivatedResLoan hv hp | enterActivatedResBorrow hv hp =>
      subst v
      simp only [Value.preparationChild, reduceCtorEq] at he

  | enterGhost hv hp =>
      subst v
      simp only [Value.preparationChild, reduceCtorEq] at he

/-- Rebuild an actual transparent parent after preparing its actual physical
    child. Environment-read functionality identifies the transported child. -/
theorem MatchPreparation.rebuild_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {Ω Ω' : Env} {pre : Path} {v child child' : Value} {e : PathElem} {σ : BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω') (hr : EnvRead Ω pre v)
    (he : v.preparationChild = some (e, child))
    (hr' : EnvRead Ω' (pre ++ [e]) child') (hs : SharedSubtypeVT D Δ Γ m child' σ) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γ m w σ := by
  have hi {v w} (h : InitialViews D Δ Γ v w)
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
  | .activatedResLoan _ _ _ _ _ child _ => some (.loan, child)
  | .activatedResBorrow _ _ _ _ child => some (.loan, child)
  | .ghost child _ => some (.loan, child)
  | v => v.preparationChild

theorem Value.sharedPreparationChild_read
    {v child : Value} {e : PathElem}
    (h : v.sharedPreparationChild = some (e, child)) : Read v [e] child := by
  unfold sharedPreparationChild at h
  split at h
  case h_1 => cases h; exact .activatedResLoan rfl rfl (.base rfl rfl)
  case h_2 => cases h; exact .activatedResBorrow rfl rfl (.base rfl rfl)
  case h_3 => cases h; exact .ghost rfl rfl (.base rfl rfl)
  case h_4 => exact preparationChild_read h

theorem Value.sharedPreparationChild_size
    {v child : Value} {e : PathElem}
    (h : v.sharedPreparationChild = some (e, child)) : sizeOf child < sizeOf v := by
  unfold sharedPreparationChild at h
  split at h
  case h_1 | h_2 | h_3 =>
      cases h
      simp
      omega
  case h_4 => exact preparationChild_size h

theorem SharedSubtypeVT.sharedPreparation_parent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {v child : Value} {e : PathElem} {σ : BC.Value}
    (he : v.sharedPreparationChild = some (e, child))
    (h : SharedSubtypeVT D Δ Γ m child σ) : SharedSubtypeVT D Δ Γ m v σ := by
  unfold Value.sharedPreparationChild at he
  split at he
  case h_1 => cases he; exact .activatedResLoanSkip rfl h
  case h_2 => cases he; exact .activatedResBorrowSkip rfl h
  case h_3 => cases he; exact .ghost rfl h
  case h_4 => exact h.preparation_parent he

theorem InitialViews.sharedPreparationChild
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w child : Value} {e : PathElem} (h : InitialViews D Δ Γ v w)
    (he : v.sharedPreparationChild = some (e, child)) :
    ∃ child', w.sharedPreparationChild = some (e, child') := by
  unfold Value.sharedPreparationChild at he
  split at he
  case h_1 | h_2 | h_3 =>
      cases he
      obtain ⟨child', rfl, hc⟩ := h.invert
      exact ⟨child', rfl⟩
  case h_4 =>
      unfold Value.preparationChild at he
      split at he
      case h_1 | h_2 | h_3 | h_4 =>
          cases he
          obtain ⟨child', rfl, hc⟩ := h.invert
          exact ⟨child', rfl⟩
      case h_5 => cases he

theorem CyclicRepr.sharedPreparationChild
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
      cases he
      obtain ⟨child', rfl, hc⟩ := h.invert
      exact ⟨child', rfl⟩
  case h_4 =>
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
      case h_4 =>
          cases he
          obtain ⟨cached, rfl, hc⟩ := h.invert
          obtain ⟨child', rfl, hc⟩ := hc.some
          exact ⟨child', rfl⟩
      case h_5 => cases he

theorem PlaceEval.sharedPreparationChild
    {Γ : LftCtx} {Ω : Env} {pre π : Path}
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
  | enterVirtualBottom hv hp
  | enterActivatedResLoan hv hp | enterActivatedResBorrow hv hp =>
      subst v
      simp only [Value.sharedPreparationChild, Value.preparationChild,
        Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | enterGhost hv hp =>
      subst v
      simp only [Value.sharedPreparationChild, Value.preparationChild,
        Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hp
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hk hp
  | cyclicMutLoan hv hb hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp
  | enterReservedLoan hv hk hp | cyclicResBorrow hv hQ hk hl hp =>
      subst v
      simp only [Value.sharedPreparationChild, Value.preparationChild, reduceCtorEq] at he

theorem MatchPreparation.rebuild_sharedTransparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {Ω Ω' : Env} {pre : Path} {v child child' : Value} {e : PathElem} {σ : BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω') (hr : EnvRead Ω pre v)
    (he : v.sharedPreparationChild = some (e, child))
    (hr' : EnvRead Ω' (pre ++ [e]) child') (hs : SharedSubtypeVT D Δ Γ m child' σ) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γ m w σ := by
  have hi {v w} (h : InitialViews D Δ Γ v w)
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {promise₀ promise : BC.Value} {v : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α promise₀ promise v)) :
    ∃ w, EnvRead Ω' π (.mutBorrow ℓ α₀ α promise₀ promise w) := by
  have hi {v w} (h : InitialViews D Δ Γ v w)
      (hp : ∃ c, v = .mutBorrow ℓ α₀ α promise₀ promise c) :
      ∃ c, w = .mutBorrow ℓ α₀ α promise₀ promise c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  have hc {v w} (h : CyclicRepr D Δ Γ v w)
      (hp : ∃ c, v = .mutBorrow ℓ α₀ α promise₀ promise c) :
      ∃ c, w = .mutBorrow ℓ α₀ α promise₀ promise c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  obtain ⟨w, hr', c, rfl⟩ := h.read_property hi hc hr ⟨v, rfl⟩
  exact ⟨c, hr'⟩

theorem PlaceEval.mutBorrow_step
    {Γ : LftCtx} {Ω : Env} {pre π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {promise₀ promise : BC.Value}
    {child out : Value} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.mutBorrow ℓ α₀ α promise₀ promise child)
      (.deref :: Q) .immut out π) :
    PlaceEval Γ Ω (pre ++ [PathElem.deref]) child Q .immut out π := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterGhost hv => cases hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | derefMutBorrow hv hQ hk hp => cases hv; cases hQ; exact hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp => cases hk
  | base hQ hout => cases hQ
  | derefBox hv hQ hp | derefShrBorrow hv hl hk hp
  | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
  | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp => cases hv

theorem PlaceEval.not_cyclicMutBorrow_adt
    {Γ : LftCtx} {ηs : List Lifetime} {Ω : Env} {pre π : Path} {P : Projs}
    {ℓ : LoanId} {α : Option Lifetime} {promise₀ promise current₀ current : BC.Value} {child : Value}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : PlaceEval Γ Ω pre (.cyclicMutBorrow ℓ Α_c α promise₀ promise current₀ current child)
      P .immut (.adt T n cons αs τs vs ηs) π) : False := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterGhost hv => cases hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | base hQ hout => cases hout
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp | derefShrBorrow hv hl hk hp
  | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
  | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hQ hp | fieldAdt hv hi hQ hp => cases hv

theorem PlaceEval.tuple_step
    {Γ : LftCtx} {Ω : Env} {pre π : Path} {values : List Value}
    {child out : Value} {i : Nat} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.tuple values) (.field i :: Q) .immut out π)
    (hi : values[i]? = some child) :
    PlaceEval Γ Ω (pre ++ [PathElem.field i]) child Q .immut out π := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterGhost hv => cases hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | fieldTuple hv hget hQ hp =>
      cases hv
      cases hQ
      cases Option.some.inj (hi.symm.trans hget)
      exact hp
  | base hQ hout => cases hQ
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp
  | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | fieldAdt hv hi hQ hp => cases hv

theorem SharedSubtypeVT.tuple_fields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {values : List Value} {types : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ m (.tuple values) (.tuple types)) :
    ∃ hlen : values.length = types.length,
      ∀ i (hi : i < values.length), SharedSubtypeVT D Δ Γ m values[i] types[i] := by
  generalize hv : Value.tuple values = v at h
  generalize ht : BC.Value.tuple types = τ at h
  induction h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | resLoanDeadRight | resBorrowRight | ghost =>
      simp_all only [reduceCtorEq]
  | tuple hv' ht' hlen hs =>
      subst hv ht
      cases hv'
      cases ht'
      exact ⟨hlen, hs⟩
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`. Below a SharedSubtype-Lower node towards `shared-exists(ρ)`, the
         components found below a dead mutable loan are seen in `shared-strict` and must be
         lifted to `shared-exists(ρ)`, which needs the hidden constraints saturated at `ρ`,
         longer than the mode: not available for an unbounded view. Proved for bounded views
         (`SharedSubtypeVTB.tuple_fields`, with liveness and saturation in the mode and below the
         bounds); missing: bounded inputs at the callers (`MatchPreparation.rebuild_tuple`
         through `MatchPreparation.shared_observation`, `SharedSubtypeVT.constructor_pullback`). -/
      sorry
  | lit | var | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan
  | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | box | botBot | botEnter | adt | cons | bot | shrLoanLeft | mutLoanRight
  | shrLoanRight | fnPtr
  | mutBorrowExists | cyclicMutBorrowExists | deadMutBorrowExists | mutLoanExists
  | virtualMutLoanExists | fakeMutLoanExists | resBorrowExists | cyclicResBorrowExists
  | resLoanExists | cyclicResLoanExists | adtView =>
      simp_all only [reduceCtorEq]
  | lower hm hle _ ih =>
      obtain ⟨hlen, hs⟩ := ih hv ht
      exact ⟨hlen, fun i hi => .lower hm hle (hs i hi)⟩

theorem MatchPreparation.rebuild_tuple
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω Ω' : Env}
    {pre : Path} {values : List Value} {types : List BC.Value}
    {i : Nat} {child : Value} {new : BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hm : m.IsShared)
    (hr : EnvRead Ω pre (.tuple values))
    (hs : SharedSubtypeVT D Δ Γ m (.tuple values) (.tuple types))
    (hi : i < types.length) (hr' : EnvRead Ω' (pre ++ [PathElem.field i]) child)
    (hs' : SharedSubtypeVT D Δ Γ m child new) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γ m w (.tuple (types.set i new)) := by
  have hinit {v w} (h : InitialViews D Δ Γ v w) (hp : ∃ vs, v = .tuple vs) :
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
  obtain ⟨w', hroot', hsold⟩ := h.shared_observation hinv hm hr hs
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
    {Γ : LftCtx} {ηs : List Lifetime} {Ω : Env} {pre π : Path}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {values : List Value}
    {child out : Value} {i : Nat} {Q : Projs}
    (h : PlaceEval Γ Ω pre (.adt T n cons αs τs values ηs)
      (.field i :: Q) .immut out π) (hi : values[i]? = some child) :
    PlaceEval Γ Ω (pre ++ [PathElem.field i]) child Q .immut out π := by
  cases h with
  | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
  | enterGhost hv => cases hv
  | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | fieldAdt hv hget hQ hp =>
      cases hv
      cases hQ
      cases Option.some.inj (hi.symm.trans hget)
      exact hp
  | base hQ hout => cases hQ
  | derefBox hv hQ hp | derefMutBorrow hv hQ hk hp
  | derefMutBorrowDerefCapa hv hQ hk hle hp
  | enterSharedLoan hv hk hp
  | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
  | enterVirtualBottom hv hp | fieldTuple hv hi hQ hp => cases hv

theorem SharedSubtypeVT.cons_fields
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ηs : List Lifetime} {m : BC.ExtSubtypeMode}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs σs types : List BC.Value} {values : List Value}
    (h : SharedSubtypeVT D Δ Γ m (.adt T n cons αs τs values ηs) (.cons T n σs types)) :
    ∃ hlenτ : τs.length = σs.length,
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] σs[j]) ∧
      ∃ hlen : values.length = types.length,
        ∀ i (hi : i < values.length), SharedSubtypeVT D Δ Γ m values[i] types[i] := by
  generalize hv : Value.adt T n cons αs τs values ηs = v at h
  generalize ht : BC.Value.cons T n σs types = τ at h
  induction h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | resLoanDeadRight | resBorrowRight | ghost =>
      simp_all only [reduceCtorEq]
  | cons hv' ht' hlenτ hh hlen hs =>
      subst hv ht
      cases hv'
      cases ht'
      exact ⟨hlenτ, hh, hlen, hs⟩
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` a constructor type. Needs the bounded view (as
         `SharedSubtypeVTB.tuple_fields`: the fields found below a dead mutable loan are lifted
         from `shared-strict` by the saturation below the bounds) and the ADT core chain with
         the field relations (ExtSubtype-Adt by `TypeDecl.fieldTypes_extSubtype`, Cons-Adt and
         Adt-Struct at `γ⃗ = []`, the `-View` steps at `existsArgs ρ`). -/
      sorry
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | virtualMutLoan
  | cyclicMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | box | botBot | botEnter | adt | bot | shrLoanLeft | mutLoanRight
  | shrLoanRight | fnPtr
  | mutBorrowExists | cyclicMutBorrowExists | deadMutBorrowExists | mutLoanExists
  | virtualMutLoanExists | fakeMutLoanExists | resBorrowExists | cyclicResBorrowExists
  | resLoanExists | cyclicResLoanExists | adtView =>
      simp_all only [reduceCtorEq]
  | lower hm hle _ ih =>
      obtain ⟨hlenτ, hh, hlen, hs⟩ := ih hv ht
      exact ⟨hlenτ, hh, hlen, fun i hi => .lower hm hle (hs i hi)⟩

theorem MatchPreparation.rebuild_cons
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ηs : List Lifetime} {m : BC.ExtSubtypeMode} {Ω Ω' : Env} {pre : Path}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs σs types : List BC.Value} {values : List Value}
    {i : Nat} {child : Value} {new : BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hm : m.IsShared)
    (hr : EnvRead Ω pre (.adt T n cons αs τs values ηs))
    (hs : SharedSubtypeVT D Δ Γ m (.adt T n cons αs τs values ηs) (.cons T n σs types))
    (hi : i < types.length) (hr' : EnvRead Ω' (pre ++ [PathElem.field i]) child)
    (hs' : SharedSubtypeVT D Δ Γ m child new) :
    ∃ w, EnvRead Ω' pre w ∧ SharedSubtypeVT D Δ Γ m w (.cons T n σs (types.set i new)) := by
  have hinit {v w} (h : InitialViews D Δ Γ v w)
      (hp : ∃ q as vs, v = .adt T n q as τs vs ηs) :
      ∃ q as ws, w = .adt T n q as τs ws ηs := by
    obtain ⟨q, as, vs, rfl⟩ := hp
    obtain ⟨ws, rfl, hvs⟩ := h.invert
    exact ⟨q, as, ws, rfl⟩
  have hcyc {v w} (h : CyclicRepr D Δ Γ v w)
      (hp : ∃ q as vs, v = .adt T n q as τs vs ηs) :
      ∃ q as ws, w = .adt T n q as τs ws ηs := by
    obtain ⟨q, as, vs, rfl⟩ := hp
    obtain ⟨q', as', ws, rfl, hq, hvs⟩ := h.invert
    exact ⟨q', as', ws, rfl⟩
  obtain ⟨w, hroot, q, as, ws, rfl⟩ := h.read_property hinit hcyc hr ⟨cons, αs, values, rfl⟩
  obtain ⟨w', hroot', hsold⟩ := h.shared_observation hinv hm hr hs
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ηs : List Lifetime} {Ω : Env} {allow : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allow)
    {pre middle finish : Path} {v w : Value} {P Q : Projs} {k : Capa}
    {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (hp : PlaceEval Γ Ω pre v P k w middle)
    (hfull : PlaceEval Γ Ω pre v (P ++ Q) .immut (.adt T n cons αs τs vs ηs) finish) :
    PlaceEval Γ Ω middle w Q .immut (.adt T n cons αs τs vs ηs) finish := by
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
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
      | enterGhost hv => cases hv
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
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
      | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | enterGhost hv => cases hv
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
      | enterGhost hv => cases hv
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
      | enterReservedLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterGhost hv hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv => cases hv
      | base hP hout => cases hout
      | enterGhost hv hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | enterActivatedResLoan hv => cases hv
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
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
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
      | enterReservedLoan hv | enterActivatedResLoan hv | cyclicResBorrow hv => cases hv
      | enterGhost hv => cases hv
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
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv => cases hv
      | enterGhost hv => cases hv
  | base hP hout =>
      subst_vars
      exact hfull
  | derefBox hv hP hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterGhost hv => cases hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | derefBox hv hP hrec =>
          cases hv
          cases hP
          exact ih hrec
      | derefMutBorrow hv hP hk hrec | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec | fieldAdt hv hi hP hrec => cases hv
  | derefMutBorrow hv hP hk hp ih
  | derefMutBorrowDerefCapa hv hP hk hle hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterGhost hv => cases hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | derefMutBorrow hv hP hk hrec =>
          cases hv
          cases hP
          exact ih hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec => cases hk
      | derefBox hv hP hrec | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
  | derefShrBorrow hv hloan hk hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterGhost hv => cases hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | derefShrBorrow hv hloan' hk hrec =>
          cases hv
          have hpath := hwf.loanUnique hloan hloan' rfl rfl
          cases hpath
          cases hloan.det hloan'
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
  | enterSharedLoan hv hk hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterGhost hv => cases hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterSharedLoan hv hk hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
  | enterVirtualMutLoan hv hk hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterGhost hv => cases hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterVirtualMutLoan hv hk hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterFakeMutLoan hv hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
  | enterFakeMutLoan hv hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterGhost hv => cases hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterFakeMutLoan hv hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | cyclicMutLoan hv hb hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
  | cyclicMutLoan hv hborrow hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterGhost hv => cases hv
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
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | enterVirtualBottom hv hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
  | enterVirtualBottom hv hp ih =>
      subst_vars
      generalize hgen : (_ ++ Q : Projs) = Pfull at hfull
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterGhost hv => cases hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hout
      | enterVirtualBottom hv hrec =>
          cases hv
          rw [← hgen] at hrec
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hl hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
  | fieldTuple hv hi hP hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterGhost hv => cases hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | fieldTuple hv hi' hP hrec =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi')
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec
      | fieldAdt hv hi hP hrec => cases hv
  | fieldAdt hv hi hP hp ih =>
      subst_vars
      cases hfull with
      | ifThenElse hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterGhost hv => cases hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hout => cases hP
      | fieldAdt hv hi' hP hrec =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi')
          exact ih hrec
      | derefBox hv hP hrec | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hb hrec | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec => cases hv

end BorrowCheck.LLBCA

end
