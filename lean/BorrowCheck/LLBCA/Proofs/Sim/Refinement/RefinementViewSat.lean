/-
  BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViewSat — the refinements of the views keep
  the hidden constraints justified inside the values (Lean-only): they keep the ADT values with
  their hidden lists, and the mutable borrows and reserved loans with their initial lifetimes,
  at the same paths.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViews
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsPlace
public import BorrowCheck.LLBCA.Proofs.Typing.ViewSat

@[expose] public section

namespace BorrowCheck.LLBCA

theorem CurrentViews.plainSatBelow {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {c d : Value}
    (h : CurrentViews D Γ_s c d) {Γ' : LftCtx} {ρ : Lifetime}
    (hs : Value.PlainSatBelow Γ' ρ d) : Value.PlainSatBelow Γ' ρ c := by
  refine hs.of_reads ?_ ?_ ?_ ?_
  · intro P T n cons αs? τs vs ηs hr
    obtain ⟨s, hs', hrel⟩ := h.read hr
    obtain ⟨ws, rfl, -⟩ := CurrentViews.adt hrel
    exact ⟨_, _, _, _, _, _, hs'⟩
  · intro P ℓ α₀ α τ_p_0 τ_p v_c hr
    obtain ⟨r, hr', hrel⟩ := h.read_back hr
    obtain ⟨d', rfl, -⟩ := hrel.symm.invert
    exact ⟨_, _, _, _, _, hr'⟩
  · intro P res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs hr
    obtain ⟨r, hr', hrel⟩ := h.read_back hr
    have hi : r = _ := hrel.symm.invert
    subst hi
    exact ⟨_, _, _, _, _, _, _, _, _, _, hr'⟩
  · intro P x hr hx
    obtain ⟨r, hr', hrel⟩ := h.read_back hr
    refine ⟨r, hr', ?_⟩
    rcases hx.cases with ⟨a, w, rfl⟩ | ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, w, rfl⟩ |
      ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, w, rfl⟩
    · have hi : r = _ := hrel.symm.invert
      subst hi
      exact hx
    · have hi : r = _ := hrel.symm.invert
      subst hi
      exact hx
    · have hi : r = _ := hrel.symm.invert
      subst hi
      exact hx


theorem CurrentViews.satBelow {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {c d : Value}
    (h : CurrentViews D Γ_s c d) {Γ' : LftCtx} {H : Finset Lifetime} {m : BC.ExtSubtypeMode}
    (hs : Value.SatBelow Γ' H m d) : Value.SatBelow Γ' H m c :=
  fun α₀ ρ hm hρ hle => h.plainSatBelow (hs α₀ ρ hm hρ hle)

theorem CurrentViews.satBelowBound {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {c d : Value}
    (h : CurrentViews D Γ_s c d) {Γ' : LftCtx} {H : Finset Lifetime} {U : List (Option Lifetime)}
    (hs : Value.SatBelowBound Γ' H U d) : Value.SatBelowBound Γ' H U c :=
  fun ρ hρ hρU => h.plainSatBelow (hs ρ hρ hρU)
theorem CyclicRepr.plainSatBelow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : LftCtx} {c d : Value}
    (h : CyclicRepr D Δ Γ_s c d) {Γ' : LftCtx} {ρ : Lifetime}
    (hs : Value.PlainSatBelow Γ' ρ d) : Value.PlainSatBelow Γ' ρ c := by
  refine hs.of_reads ?_ ?_ ?_ ?_
  · intro P T n cons αs? τs vs ηs hr
    obtain ⟨s, hs', hrel⟩ := h.read hr
    obtain ⟨q', αs', ds, rfl, -, -⟩ := hrel.invert
    exact ⟨_, _, _, _, _, _, hs'⟩
  · intro P ℓ α₀ α τ_p_0 τ_p v_c hr
    obtain ⟨r, hr', hrel⟩ := h.read_back hr
    obtain ⟨c', rfl, -⟩ := hrel.invert_back
    exact ⟨_, _, _, _, _, hr'⟩
  · intro P res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs hr
    obtain ⟨r, hr', hrel⟩ := h.read_back hr
    obtain ⟨c', ts₀, rfl, -, -⟩ := hrel.invert_back
    exact ⟨_, _, _, _, _, _, _, _, _, _, hr'⟩
  · intro P x hr hx
    obtain ⟨r, hr', hrel⟩ := h.read_back hr
    refine ⟨r, hr', ?_⟩
    rcases hx.cases with ⟨a, w, rfl⟩ | ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, w, rfl⟩ |
      ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, w, rfl⟩
    · have hi := hrel.invert_back
      simp only at hi
      obtain ⟨c', rfl, -⟩ := hi
      trivial
    · have hi := hrel.invert_back
      simp only at hi
      obtain ⟨c', rfl, -⟩ := hi
      trivial
    · have hi := hrel.invert_back
      simp only at hi
      obtain ⟨c', ts₀, rfl, -⟩ := hi
      trivial


theorem CyclicRepr.satBelow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : LftCtx} {c d : Value}
    (h : CyclicRepr D Δ Γ_s c d) {Γ' : LftCtx} {H : Finset Lifetime} {m : BC.ExtSubtypeMode}
    (hs : Value.SatBelow Γ' H m d) : Value.SatBelow Γ' H m c :=
  fun α₀ ρ hm hρ hle => h.plainSatBelow (hs α₀ ρ hm hρ hle)

theorem CyclicRepr.satBelowBound {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : LftCtx} {c d : Value}
    (h : CyclicRepr D Δ Γ_s c d) {Γ' : LftCtx} {H : Finset Lifetime} {U : List (Option Lifetime)}
    (hs : Value.SatBelowBound Γ' H U d) : Value.SatBelowBound Γ' H U c :=
  fun ρ hρ hρU => h.plainSatBelow (hs ρ hρ hρU)
theorem InitialViews.plainSatBelow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : LftCtx} {c d : Value}
    (h : InitialViews D Δ Γ_s c d) {Γ' : LftCtx} {ρ : Lifetime}
    (hs : Value.PlainSatBelow Γ' ρ d) : Value.PlainSatBelow Γ' ρ c := by
  refine hs.of_reads ?_ ?_ ?_ ?_
  · intro P T n cons αs? τs vs ηs hr
    obtain ⟨s, hs', hrel⟩ := h.read hr
    obtain ⟨ds, rfl, -⟩ := hrel.invert
    exact ⟨_, _, _, _, _, _, hs'⟩
  · intro P ℓ α₀ α τ_p_0 τ_p v_c hr
    obtain ⟨r, hr', hrel⟩ := h.read_back hr
    obtain ⟨c', rfl, -⟩ := hrel.invert_back
    exact ⟨_, _, _, _, _, hr'⟩
  · intro P res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs hr
    obtain ⟨r, hr', hrel⟩ := h.read_back hr
    obtain ⟨c', rfl, -⟩ := hrel.invert_back
    exact ⟨_, _, _, _, _, _, _, _, _, _, hr'⟩
  · intro P x hr hx
    obtain ⟨r, hr', hrel⟩ := h.read_back hr
    refine ⟨r, hr', ?_⟩
    rcases hx.cases with ⟨a, w, rfl⟩ | ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, w, rfl⟩ |
      ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, w, rfl⟩
    · have hi := hrel.invert_back
      simp only at hi
      obtain ⟨c', rfl, -⟩ := hi
      trivial
    · have hi := hrel.invert_back
      simp only at hi
      obtain ⟨c', rfl, -⟩ := hi
      trivial
    · have hi := hrel.invert_back
      simp only at hi
      obtain ⟨c', rfl, -⟩ := hi
      trivial


theorem InitialViews.satBelow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : LftCtx} {c d : Value}
    (h : InitialViews D Δ Γ_s c d) {Γ' : LftCtx} {H : Finset Lifetime} {m : BC.ExtSubtypeMode}
    (hs : Value.SatBelow Γ' H m d) : Value.SatBelow Γ' H m c :=
  fun α₀ ρ hm hρ hle => h.plainSatBelow (hs α₀ ρ hm hρ hle)

theorem InitialViews.satBelowBound {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_s : LftCtx} {c d : Value}
    (h : InitialViews D Δ Γ_s c d) {Γ' : LftCtx} {H : Finset Lifetime} {U : List (Option Lifetime)}
    (hs : Value.SatBelowBound Γ' H U d) : Value.SatBelowBound Γ' H U c :=
  fun ρ hρ hρU => h.plainSatBelow (hs ρ hρ hρU)
end BorrowCheck.LLBCA

end
