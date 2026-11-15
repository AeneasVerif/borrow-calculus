/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.CurFrameKept — transport of the current-frame
  requirement `Env.CurFrameInitsKept` (`doc/Proofs/llbca.typ`, § Environments)

  For every named binding `x ↦ v` of the current frame, `inits_kept(freeze(Γ), hidden(Γ) ∖
  lists(Ω), v)`. The lemmas below transport it across context weakenings and across writes that
  leave the named bindings of the current frame alone.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.InitsKept

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The general transport: the frozen lifetimes of `freeze(Γ)` and the unlisted hidden
    lifetimes grow, and every named binding of the new current frame is one of the old. -/
theorem Env.CurFrameInitsKept.of_subset {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Env.CurFrameInitsKept Γ Ω)
    (hfrozen : Γ.freeze.frozen ⊆ Γ'.freeze.frozen)
    (hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ'.hidden \ Ω'.hiddenLists)
    (hcur : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.curFrame.bindings →
      (.named x, v) ∈ Ω.curFrame.bindings) :
    Env.CurFrameInitsKept Γ' Ω' :=
  fun x v hmem => (h x v (hcur x v hmem)).mono hfrozen hX

/-- `freeze` is monotone in the BC-visible live lifetimes and the frozen lifetimes. -/
theorem LftCtx.freeze_frozen_subset {Γ Γ' : LftCtx} (hlive : Γ.toBC.live ⊆ Γ'.toBC.live)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) : Γ.freeze.frozen ⊆ Γ'.freeze.frozen :=
  Finset.union_subset_union hlive hfrozen

/-- The current-frame requirement across a context weakening that keeps the hidden lifetimes. -/
theorem Env.CurFrameInitsKept.mono {Γ Γ' : LftCtx} {Ω : Env}
    (h : Env.CurFrameInitsKept Γ Ω) (hlive : Γ.toBC.live ⊆ Γ'.toBC.live)
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hhidden : Γ.hidden ⊆ Γ'.hidden) :
    Env.CurFrameInitsKept Γ' Ω :=
  h.of_subset (LftCtx.freeze_frozen_subset hlive hfrozen)
    (Finset.sdiff_subset_sdiff hhidden (subset_refl _)) (fun _ _ hmem => hmem)

/-- Pushing held values on the environment keeps the requirement on the named bindings, as long
    as the held values list nothing new. -/
theorem Env.CurFrameInitsKept.consAnonList {Γ : LftCtx} {held held' : List Value} {Ω : Env}
    (h : Env.CurFrameInitsKept Γ (Env.consAnonList held Ω))
    (hlists : (Env.consAnonList held' Ω).hiddenLists ⊆ (Env.consAnonList held Ω).hiddenLists) :
    Env.CurFrameInitsKept Γ (Env.consAnonList held' Ω) :=
  h.of_subset (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)
    (fun _ _ hmem => Env.mem_curFrame_consAnonList_named.mpr
      (Env.mem_curFrame_consAnonList_named.mp hmem))

/-- A write outside the current frame, or in an anonymous binding of it, keeps the requirement,
    as long as it lists nothing new. -/
theorem Env.CurFrameInitsKept.update_of_not_named {Γ : LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {w v : Value}
    (h : Env.CurFrameInitsKept Γ Ω) (hget : Ω.bindings[i]? = some (b, w))
    (hpos : Ω.curFrame.bindings.length ≤ i ∨ b = .anon)
    (hlists : (Ω.update i v).hiddenLists ⊆ Ω.hiddenLists) :
    Env.CurFrameInitsKept Γ (Ω.update i v) := by
  refine h.of_subset (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists) ?_
  intro x u hmem
  cases hc : Ω.curFrame.bindings[i]? with
  | none =>
      rwa [Env.curFrame_bindings_update_of_none Ω i v hc] at hmem
  | some p =>
      obtain ⟨b', w'⟩ := p
      have hlt : i < Ω.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hc).1
      have hb : b' = b := by
        rw [Env.curFrame_bindings_getElem? hlt, hget] at hc
        injection hc with hc
        exact (Prod.mk.inj hc).1.symm
      subst hb
      have hanon : b' = .anon := hpos.resolve_left (Nat.not_le.mpr hlt)
      subst hanon
      rw [Env.curFrame_bindings_update Ω i v hc] at hmem
      rcases List.mem_or_eq_of_mem_set hmem with h | h
      · exact h
      · simp at h

end BorrowCheck.LLBCA

end
