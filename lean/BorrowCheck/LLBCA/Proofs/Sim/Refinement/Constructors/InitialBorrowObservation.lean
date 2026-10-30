module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorObservation
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedViewBases
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The provenance of the mode is inherited along a one-step read that enters no cyclic mutable
    borrow and no cyclic reserved loan, and crosses no mutable borrow and no reserved loan. -/
theorem Value.ShcProv.ofRead1 {Γ : LftCtx} {Ω : Env} {m : BC.ExtSubtypeMode} {v w : Value}
    {e : PathElem} (hr : Read v [e] w)
    (hcmb : ∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, e = .cycle →
      v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
    (hcrl : ∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, e = .loan →
      v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c)
    (hmb : ∀ ℓ' α₀ α τ_p_0 τ_p v_c, e = .deref → v ≠ .mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c)
    (hrl : ∀ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, e = .loan →
      v ≠ .resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs)
    (h : Value.ShcProv Γ Ω m v) : Value.ShcProv Γ Ω m w := by
  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
  have hcw : w = c := hrc.det (.base rfl rfl)
  subst hcw
  exact h.child hc hcmb hcrl hmb hrl




private theorem resBorrow_observer_inj {α : Option BC.LftVar} {p f q g : BC.Value}
    {β : Lifetime} {α' β' : Option Lifetime}
    (h : BC.Value.resBorrow α p (some (.free β)) f =
      .resBorrow (α' >>= fun a => pure (BC.LftVar.free a)) q
        (β' >>= fun a => pure (BC.LftVar.free a)) g) :
    q = p ∧ β' = some β ∧ g = f := by
  injection h with h₁ h₂ h₃ h₄
  exact ⟨h₂.symm, (BC.LftVar.some_free_eq_monadLift.mp h₃).symm, h₄.symm⟩

/-- A mutable loan seen through extended subtyping in a live shared mode as a reserved
    borrow with a live observer has a dead lifetime. -/
theorem extSubtype_mutLoan_resBorrow_dead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {α : Option Lifetime} {c promise future : BC.Value} {r : Option BC.LftVar}
    {observer : Lifetime} (hl : BC.LftLive Γ observer)
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan α c)
      (.resBorrow r promise (some (.free observer)) future)) :
    BC.LftDead Γ α := by
  by_contra hd
  have hb := extAccessBlocked_transport hm true h (by
    simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift]
    exact fun hdead => (hd hdead).elim)
  exact hb.not_live hl

/-- A reserved loan seen through extended subtyping in a live shared mode as a
    reserved borrow with a live observer has a dead future lifetime. -/
theorem extSubtype_resLoan_resBorrow_dead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {α β : Option Lifetime} {p c f promise future : BC.Value} {r : Option BC.LftVar}
    {observer : Lifetime} (hl : BC.LftLive Γ observer)
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α p c β f)
      (.resBorrow r promise (some (.free observer)) future)) :
    BC.LftDead Γ β := by
  by_contra hd
  have hb := extAccessBlocked_transport hm false h (by
    simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift, Bool.false_eq_true, if_false,
      true_and]
    exact fun hdead => (hd hdead).elim)
  exact hb.not_live hl

/-- `resBorrow_to_mutBorrow_of_live`, the existing mutable-borrow observation being in a
    possibly different live shared mode. -/
private theorem SharedSubtypeVT.resBorrow_to_mutBorrow_of_live_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m₁ m₂ : BC.ExtSubtypeMode} {Α : BC.LftSet}
    {allow : Bool}
    {v : Value} {α : Option BC.LftVar} {β γ : Lifetime}
    {p f oldPromise oldCurrent : BC.Value}
    (hD : D.WellFormed) (hm₁ : ExtModeLive Γ m₁) (hm₂ : ExtModeLive Γ m₂)
    (hw : v.WellFormed D Δ Γ Α allow)
    (hv : v.AllValidLifetimes Γ)
    (hold : SharedSubtypeVT D Δ Γ m₁ v (.mutBorrow (some γ) oldPromise oldCurrent))
    (hlold : (BC.Value.mutBorrow (some γ) oldPromise oldCurrent).AllValidLifetimes Γ)
    (hlnew : (BC.Value.resBorrow α p (some β) f).AllValidLifetimes Γ)
    (hnew : SharedSubtypeVT D Δ Γ m₂ v (.resBorrow α p (some β) f)) :
    SharedSubtypeVT D Δ Γ m₂ v (.mutBorrow (some β) f p) := by
  have hβl : BC.LftLive Γ β := BC.LftLiveOptV_free.mp hlnew.unfoldStep.2.1
  generalize ht₀ : BC.Value.resBorrow α p (some β) f = τ at hnew
  induction hnew generalizing Α allow with
  | symbolicElim he ht | symbolicSubtype he ht | ifThenElseTrue he ht | ifThenElseFalse he ht =>
      subst ht₀
      cases ht
  | resBorrow he ha hb hmem hf hs =>
      subst he
      exact (hold.pendingBorrow_not_live_mutBorrow hm₁.1 hm₁.2 hv).elim
  | resBorrowExists he hρ ha hb hmem hc hs =>
      subst he
      exact (hold.pendingBorrow_not_live_mutBorrow hm₁.1 hm₁.2 hv).elim
  | resBorrowRight he hs =>
      subst ht₀
      obtain ⟨rfl, rfl, rfl⟩ := resBorrow_observer_inj he
      exact hs
  | activatedResBorrow he ht hs =>
      subst he ht₀
      obtain ⟨rfl, rfl, rfl⟩ := resBorrow_observer_inj ht
      exact .activatedResBorrowSkip rfl hs
  | activatedResBorrowSkip he hs ih =>
      subst he
      have hold' := hold.activatedResBorrow_constructor hlold trivial (hold.wellFormedWF hD hw)
      exact .activatedResBorrowSkip rfl
        (ih hm₁ hm₂ hw.2.1 hv.2.2.1 hold' hlold hlnew hβl ht₀)
  | activatedResLoanSkip he hs ih =>
      subst he
      have hold' := hold.activatedResLoan_constructor hlold trivial (hold.wellFormedWF hD hw)
      exact .activatedResLoanSkip rfl
        (ih hm₁ hm₂ hw.2.2.1 hv.2.2.1 hold' hlold hlnew hβl ht₀)
  | virtualMutLoanSkip he hs ih
  | fakeMutLoanSkip he hs ih | botEnter he hs ih | shrLoanLeft he hs ih =>
      subst he
      have hold' := hold.constructor_child hm₁ rfl hw hv hlold trivial
      have hc := hw.read_at (Value.preparationChild_read rfl)
      have hl := hv.read (Value.preparationChild_read rfl)
      exact (ih hm₁ hm₂ hc hl hold' hlold hlnew hβl ht₀).preparation_parent rfl
  | ghost he hs ih =>
      subst he
      have hold' := hold.conditional_constructor_child (.inr ⟨_, rfl⟩) hlold trivial
      exact .ghost rfl (ih hm₁ hm₂ hw hv hold' hlold hlnew hβl ht₀)
  | cyclicMutLoan he hmem hs =>
      subst he
      -- TODO(exadt-w3): the retained futures of a cyclic mutable loan are related to the
      -- two observations by extended subtyping in the mode `m`
      -- (`cml_constructor_base`), while SharedSubtype-CyclicMutableLoan through
      -- ExtSubtype-MutableLoan-Dead-Left needs the future below the mutable-borrow view in
      -- `strict(m)`; needs the extended counterpart of `SharedSubtype.resBorrow_to_mutBorrow`
      -- (`InitialBorrowView`) and a mode-lowering argument.
      sorry
  | mutLoan he hle hmem hs | virtualMutLoan he hle hmem hs | cyclicResLoan he hle hmem hs =>
      subst he ht₀
      exact (((extSubtype_mutLoan_resBorrow_dead hm₂ hβl hs).leDead hle).not_live hv.1).elim
  | mutLoanExists he hρ hle hmem hs | virtualMutLoanExists he hρ hle hmem hs
  | cyclicResLoanExists he hρ hle hmem hs =>
      subst he ht₀
      exact (hm₂.2 _ hρ ((extSubtype_mutLoan_resBorrow_dead hm₂ hβl hs).leDead hle)).elim
  | resLoan he hge hle hc hi hmem hs =>
      subst he ht₀
      exact (((extSubtype_resLoan_resBorrow_dead hm₂ hβl hs).leDead hle).not_live
        hv.2.2.1).elim
  | resLoanExists he hρ _ hge hle hc hi hmem hs =>
      subst he ht₀
      exact (hm₂.2 _ hρ ((extSubtype_resLoan_resBorrow_dead hm₂ hβl hs).leDead hle)).elim
  | lit he ht | var he ht | mutBorrow he ht | mutBorrowExists he ht | cyclicMutBorrow he ht
  | cyclicMutBorrowExists he ht | deadMutBorrow he ht | deadMutBorrowExists he ht
  | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | fakeMutLoanExists he ht
  | shrLoan he ht | cyclicResBorrow he ht | cyclicResBorrowExists he ht
  | activatedResLoan he ht | box he ht | tuple he ht
  | botBot he ht | adt he ht | adtView he ht | cons he ht | fnPtr he ht =>
      subst ht₀
      cases ht
  | resLoanDeadRight ht | bot ht | mutLoanRight ht | shrLoanRight ht
  | mutLoanRightExists ht =>
      subst ht₀
      cases ht
  | resBorrowRightExists ht =>
      /- TODO(exadt-w3): SharedSubtype-ReservedBorrow-Right-Exists (new rule): the view
         `v ⊑ τ₁` with `τ₁ ≤_m &res α τ_p β τ_f`; needs the observation for `τ₁` (any type)
         composed with the BC step, i.e. the induction on the shared-typing derivation. -/
      sorry
  | lower hmρ hle _ ih =>
      have hm₂' : ExtModeLive _ (.sharedExists _) :=
        ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
          fun _ h hd => by cases h; exact hm₂.2 _ hmρ (hd.leDead hle)⟩
      exact .lower hmρ hle (ih hm₁ hm₂' hw hv hold hlold hlnew hβl ht₀)

/-- A reserved view can be observed as a mutable-borrow view when this actual
    value already supports a live mutable-borrow observation in the same live
    shared mode. -/
theorem SharedSubtypeVT.resBorrow_to_mutBorrow_of_live
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Α : BC.LftSet}
    {allow : Bool}
    {v : Value} {α : Option BC.LftVar} {β γ : Lifetime}
    {p f oldPromise oldCurrent : BC.Value}
    (hD : D.WellFormed) (hm : ExtModeLive Γ m) (hw : v.WellFormed D Δ Γ Α allow)
    (hv : v.AllValidLifetimes Γ)
    (hold : SharedSubtypeVT D Δ Γ m v (.mutBorrow (some γ) oldPromise oldCurrent))
    (hlold : (BC.Value.mutBorrow (some γ) oldPromise oldCurrent).AllValidLifetimes Γ)
    (hlnew : (BC.Value.resBorrow α p (some β) f).AllValidLifetimes Γ)
    (hnew : SharedSubtypeVT D Δ Γ m v (.resBorrow α p (some β) f)) :
    SharedSubtypeVT D Δ Γ m v (.mutBorrow (some β) f p) :=
  SharedSubtypeVT.resBorrow_to_mutBorrow_of_live_aux hD hm hm hw hv hold hlold hlnew hnew

theorem SharedSubtypeVT.activatedBorrow_reserved_current
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Α : BC.LftSet}
    {allow : Bool}
    {α β : Option Lifetime} {reservation : Option BC.LftVar} {observer : Lifetime}
    {p f promise future : BC.Value} {child : Value}
    (hD : D.WellFormed) (hm : ExtModeLive Γ m)
    (hw : (Value.activatedResBorrow α p β f child).WellFormed D Δ Γ Α allow)
    (hv : (Value.activatedResBorrow α p β f child).AllValidLifetimes Γ)
    (hβ : BC.LftLiveNonempty Γ β)
    (ht : (BC.Value.resBorrow reservation promise (some observer) future).AllValidLifetimes Γ)
    (h : SharedSubtypeVT D Δ Γ m (.activatedResBorrow α p β f child)
      (.resBorrow reservation promise (some observer) future)) :
    SharedSubtypeVT D Δ Γ m child (.mutBorrow (some observer) future promise) := by
  cases β with
  | none => cases hβ
  | some β =>
      generalize hv₀ : Value.activatedResBorrow α p (some β) f child = v at h
      generalize ht₀ : BC.Value.resBorrow reservation promise (some observer) future = τ at h
      induction h with
      | symbolicElim he | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he =>
          subst hv₀
          cases he
      | activatedResBorrow he htarget hc =>
          subst hv₀ ht₀
          cases he
          obtain ⟨rfl, rfl, rfl⟩ := resBorrow_observer_inj htarget
          exact hc
      | @activatedResBorrowSkip Γ' m' _ _ _ _ _ _ _ he hc =>
          subst hv₀ ht₀
          cases he
          have hshc : Value.SatBelowMode Γ' ∅ m' child :=
            by
              /- TODO(exadt-w3): S-ADT. The child's shared view in the observation mode
                 `m = shared-exists(ρ)` needs `Γ ⊢ η ≥ ρ` for its folded ADT values
                 (`shared_hidden_constraints(Γ, m, child)`), not carried by the observation. -/
              sorry
          have hold : SharedSubtypeVT D Δ Γ' m' child (.mutBorrow (some β) f p) :=
            (SharedSubtypeVTB.trans_hasType (List.mem_singleton_self none) hm.1 hD hw.2.1 hshc
              (hw.2.1.shared_toBCB (List.mem_singleton_self none) hm.1 hD hshc) hw.2.2).toVT
          have hlold : (BC.Value.mutBorrow (some β) f p).AllValidLifetimes Γ' :=
            (BC.Value.AllValidLifetimes.ofUnfoldStep
              ⟨BC.LftLiveOptV_free.mpr hv.2.1, hv.2.2.2.2, hv.2.2.2.1⟩)
          exact SharedSubtypeVT.resBorrow_to_mutBorrow_of_live hD hm hw.2.1 hv.2.2.1 hold hlold
            ht hc
      | resBorrowRight he hc =>
          subst hv₀ ht₀
          obtain ⟨rfl, rfl, rfl⟩ := resBorrow_observer_inj he
          exact hc.activatedResBorrow_constructor (BC.Value.AllValidLifetimes.ofUnfoldStep
            ⟨ht.unfoldStep.2.1, ht.unfoldStep.2.2.2, ht.unfoldStep.2.2.1⟩)
            trivial (hc.wellFormedWF hD hw)
      | lit he htarget | var he htarget | mutBorrow he htarget | mutBorrowExists he htarget
      | cyclicMutBorrow he htarget | cyclicMutBorrowExists he htarget
      | deadMutBorrow he htarget | deadMutBorrowExists he htarget | shrBorrow he htarget
      | deadShrBorrow he htarget | fakeMutLoan he htarget | fakeMutLoanExists he htarget
      | shrLoan he htarget | cyclicResBorrow he htarget | cyclicResBorrowExists he htarget
      | activatedResLoan he htarget | box he htarget | tuple he htarget
      | botBot he htarget | adt he htarget | adtView he htarget | cons he htarget
      | fnPtr he htarget =>
          subst ht₀
          cases htarget
      | resBorrow he | resBorrowExists he | resLoan he | resLoanExists he | cyclicResLoan he
      | cyclicResLoanExists he | cyclicMutLoan he | mutLoan he | mutLoanExists he
      | virtualMutLoan he | virtualMutLoanExists he | activatedResLoanSkip he
      | virtualMutLoanSkip he
      | fakeMutLoanSkip he | botEnter he | shrLoanLeft he | ghost he =>
          subst hv₀
          cases he
      | resLoanDeadRight he | bot he | mutLoanRight he | shrLoanRight he
      | mutLoanRightExists he =>
          subst ht₀
          cases he
      | resBorrowRightExists he =>
        /- TODO(exadt-w3): SharedSubtype-ReservedBorrow-Right-Exists (new rule), as above. -/
        sorry
      | lower hmρ hle _ ih =>
          have hm' : ExtModeLive _ (.sharedExists _) :=
            ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
              fun _ h hd => by cases h; exact hm.2 _ hmρ (hd.leDead hle)⟩
          exact .lower hmρ hle (ih hm' ht hw hv hβ hv₀ ht₀)

end BorrowCheck.LLBCA

end
