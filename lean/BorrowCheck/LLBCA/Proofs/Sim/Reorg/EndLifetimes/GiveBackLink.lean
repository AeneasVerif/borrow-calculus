module

public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedPolarity

@[expose] public section

/-! The give-back links of the ending (spec § 4.3, obligation **E-1**). -/

namespace BorrowCheck.LLBCA

/-- **PN-TODO(E-1)** (narrowed from the removed placeholder `SubtypeMixed.linkOfCirc`): in
    the killed context `K = kill(Γ, Alpha)` of an ending, the content `v` given back to a
    future type `τ_f` (`ReorgEnd-*` give-backs, spec § 4.3) is compared with `τ_f` by a `∘`
    readiness or promise premise (`v ≤ τ_f`, read in `K^ghost`), but `subtype_sequence` needs
    the link `v ≤^± τ_f` (read at `±K`). Missing: E-1's hypothesis that the give-back link
    holds at `±`, i.e. the `±` reading of the give-back premises (or a `±` conjunct of the
    borrow/loan pair invariant from which `repin_link` re-pins the content `v`, spec § 7);
    the readiness premises of the ending only provide the `∘` comparison. -/
theorem SubtypeMixed.giveBackLink {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset BC.Lifetime} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    {τ τ_f : BC.Value}
    (hv : v.WellFormed D Δ (Γ.killSet Alpha) Α allowDead) (hto : v.toBC = τ)
    (h : SubtypeGhost D Δ (Γ.killSet Alpha) ∅ τ τ_f) :
    SubtypeGhostPol D Δ (Γ.killSet Alpha) (.pm (Γ.killSet Alpha)) ∅ τ τ_f := by
  -- PN-TODO(E-1): see the docstring.
  sorry

/-- `SubtypeMixed.giveBackLink` with the link retargeted to any enclosing shared-loan set. -/
theorem SubtypeMixed.giveBackLinkAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset BC.Lifetime} {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    {τ τ_f : BC.Value}
    (hv : v.WellFormed D Δ (Γ.killSet Alpha) Α allowDead) (hto : v.toBC = τ)
    (h : SubtypeGhost D Δ (Γ.killSet Alpha) ∅ τ τ_f) :
    SubtypeGhostPol D Δ (Γ.killSet Alpha) (.pm (Γ.killSet Alpha)) Α' τ τ_f :=
  (SubtypeMixed.giveBackLink hv hto h).retarget_alpha_pm (fun _ hβ => absurd hβ (by simp))

end BorrowCheck.LLBCA

end
