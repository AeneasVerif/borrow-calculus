/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportLocal — transport of the mixed judgements at every
  polarity to a target without ghosts, reading the `-FnPtr-Neg-Kill` leaves locally (B18, WP5-end).

  When the target has no ghost (`G′ = ∅`, `kill(Γ′, ∅) = Γ′`), every `-Neg-Kill` leaf, BC in
  `kill(Γ, G₀)`, is a BC comparison in `Γ′` by the weakening `kill(Γ, G₀) ≤ kill(Γ′, ∅)`, i.e. a
  `-FnPtr-Neg-Local` leaf, which needs no protection (RC-11b argument (iii): ending the ghost of
  a non-nested pointer call). `Polarity.TransRelL` therefore only keeps the protection contexts'
  lifetimes inside the source ones (the binders of `-FnPtr-Pos` stay fresh): it is a
  `Polarity.TransRel` to `∅` (RC-22: the subset of every leaf becomes empty), and the transports
  are those of `MixedTransportPol.lean`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftLe LftLive LftComp)

open Classical

/-- The transport of a polarity to a target without ghosts (proof-only): `∘` is kept, and the
    protection context `Γ_b` of `+Γ_b`, `±Γ_b` and `−Γ_b` moves to any `Γ′_b` whose lifetimes are
    lifetimes of `Γ_b` (the binders of `-FnPtr-Pos` stay fresh), provided `G′ = ∅`. -/
def Polarity.TransRelL (G' : Finset BC.Lifetime) : Polarity → Polarity → Prop
  | .circ, ε' => ε' = .circ
  | .pos Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pos Γ_b' ∧
      Γ_b'.toLftCtx.lifetimes ⊆ Γ_b.toLftCtx.lifetimes ∧ G' = ∅
  | .pm Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .pm Γ_b' ∧
      Γ_b'.toLftCtx.lifetimes ⊆ Γ_b.toLftCtx.lifetimes ∧ G' = ∅
  | .neg Γ_b, ε' => ∃ Γ_b' : LftCtx, ε' = .neg Γ_b' ∧
      Γ_b'.toLftCtx.lifetimes ⊆ Γ_b.toLftCtx.lifetimes ∧ G' = ∅

/-- To a target without ghosts, `ProtT` only asks the inclusion of the live lifetimes. -/
theorem ProtT.of_lifetimes_empty {Γ_b Γ_b' : LftCtx} {G : Finset BC.Lifetime}
    (hp : Γ_b'.toLftCtx.lifetimes ⊆ Γ_b.toLftCtx.lifetimes) : ProtT Γ_b Γ_b' G ∅ := by
  refine ⟨fun r hl => ?_, fun G₀ _ hne => absurd hne (by simp)⟩
  have h := hp ((BC.LftCtx.mem_lifetimes_iff_live _).mpr hl)
  exact (BC.LftCtx.mem_lifetimes_iff_live _).mp h

theorem Polarity.TransRelL.toTransRel {G G' : Finset BC.Lifetime} {ε ε' : Polarity}
    (h : Polarity.TransRelL G' ε ε') : Polarity.TransRel G G' ε ε' := by
  cases ε with
  | circ => exact h
  | pos Γ_b =>
      obtain ⟨Γ_b', rfl, hp, rfl⟩ := h
      exact ⟨Γ_b', rfl, ProtT.of_lifetimes_empty hp, Finset.empty_subset _⟩
  | pm Γ_b =>
      obtain ⟨Γ_b', rfl, hp, rfl⟩ := h
      exact ⟨Γ_b', rfl, ProtT.of_lifetimes_empty hp, Finset.empty_subset _⟩
  | neg Γ_b =>
      obtain ⟨Γ_b', rfl, hp, rfl⟩ := h
      exact ⟨Γ_b', rfl, ProtT.of_lifetimes_empty hp⟩

/-- **Transport of `⊢_G^ε ≤&` to `G′ = ∅`, `-Neg-Kill` leaves read locally.** -/
theorem SharedSubtypeMixed.transport_polL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {τ τ' : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε τ τ') (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G')) (hG' : G' = ∅)
    (hε : Polarity.TransRelL G' ε ε') :
    SharedSubtypeMixed D Δ Γ' G' ε' τ τ' := by
  subst hG'
  exact h.transport_pol hΓ (KillSubPol.of_killSub (KillSub.of_empty hK)) hε.toTransRel

/-- **Transport of `⊢_G^ε ≤` to `G′ = ∅`, `-Neg-Kill` leaves read locally**, with a
    retargeting of the enclosing shared-loan set. -/
theorem SubtypeMixed.transport_polL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {Α Α' : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α τ τ') (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G')) (hG' : G' = ∅)
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α')
    (hε : Polarity.TransRelL G' ε ε') :
    SubtypeMixed D Δ Γ' G' ε' Α' τ τ' := by
  subst hG'
  exact h.transport_pol hΓ (KillSubPol.of_killSub (KillSub.of_empty hK)) hΑ hε.toTransRel

/-- **Transport of `⊢_G^{ε,inside} ≤ ⊥` to `G′ = ∅`, `-Neg-Kill` leaves read locally.** -/
theorem ForgettableMixed.transport_polL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {ε ε' : Polarity} {Α Α' : BC.LftSet} {inside : Bool}
    {τ : BC.Value} (h : ForgettableMixed D Δ Γ G ε Α inside τ)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet G) (Γ'.toLftCtx.killSet G')) (hG' : G' = ∅)
    (hΑ : AlphaRetargetIn Γ'.toLftCtx Α Α')
    (hε : Polarity.TransRelL G' ε ε') :
    ForgettableMixed D Δ Γ' G' ε' Α' inside τ := by
  subst hG'
  exact h.transport_pol hΓ (KillSubPol.of_killSub (KillSub.of_empty hK)) hΑ hε.toTransRel

end BorrowCheck.LLBCA

end
