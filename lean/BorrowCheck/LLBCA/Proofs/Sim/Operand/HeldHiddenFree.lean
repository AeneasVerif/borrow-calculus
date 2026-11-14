module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.BC.Proofs.Symbols

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Held values are hidden-free (R27.29 §1)

`reports/bc3-hcs-design-v17.md` R27.29 §1: the third conjunct of `hidden_wf(Γ, Ω_H)` ranges over the
held values (`Env.HeldHiddenWf`, field `Env.SimInvariant.hiddenWfHeld`). A held value is pushed by an
operand or rvalue producer whose contract gives `v.toBC = τ` for BC's result `τ`:
* `Env.heldHiddenFree_of_contract`: a value whose BC view has the lifetimes of a BC place type of
  `Ω.toBC` names no hidden lifetime of `Ω_H` (`hidden_wf`'s third conjunct at the named root);
* `Env.HeldHiddenWf.push` (`Environment/Invariant.lean`): pushing such a value, at a step whose
  hidden lifetimes are among those of the pre-state, keeps the conjunct. -/

/-- **`Env.heldHiddenFree_of_contract`**: a value whose BC view has its lifetimes among those of a
    BC place type of `Ω.toBC` names no hidden lifetime of `Ω_H`. -/
theorem Env.heldHiddenFree_of_contract {Γ : LftCtx} {held : List Value} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path} {v : Value}
    (hhw : Env.HiddenWf Γ (Env.consAnonList held Ω)) (hacc : BC.EnvAccess Γ Ω.toBC p k τ π)
    (hto : v.toBC.lifetimes ⊆ τ.lifetimes) :
    ∀ a ∈ v.toBC.lifetimes, a ∉ (Env.consAnonList held Ω).hidden :=
  fun a ha => BC.EnvAccess.not_mem_hidden hhw hacc a (hto ha)

/-- **Packing the operand stack** (Op-Tuple, Op-Cons): folding the top held values `vals` into one
    held value `w`, whose hidden lifetimes are those of `vals` and whose BC lifetimes are among
    theirs, keeps `hidden_wf`'s third conjunct for the held values. -/
theorem Env.HeldHiddenWf.pack {vals held : List Value} {cur : Env} {w : Value}
    (h : Env.HeldHiddenWf (vals.reverse ++ held) cur)
    (hp : (Env.consAnon w (Env.consAnonList held cur)).hidden.Perm
      (Env.consAnonList (vals.reverse ++ held) cur).hidden)
    (hl : ∀ a ∈ w.toBC.lifetimes, ∃ u ∈ vals, a ∈ u.toBC.lifetimes) :
    Env.HeldHiddenWf (w :: held) cur := by
  refine h.of_hidden (fun a ha => hp.mem_iff.mp ha) fun v hv a ha => ?_
  rcases List.mem_cons.mp hv with rfl | hv
  · obtain ⟨u, hu, hau⟩ := hl a ha
    exact ⟨u, List.mem_append_left _ (List.mem_reverse.mpr hu), hau⟩
  · exact ⟨v, List.mem_append_right _ hv, ha⟩

/-- The BC lifetimes of a tuple are those of its components. -/
theorem Value.toBC_lifetimes_tuple {vals : List Value} {a : Lifetime}
    (ha : a ∈ (Value.tuple vals).toBC.lifetimes) : ∃ u ∈ vals, a ∈ u.toBC.lifetimes := by
  simp only [Value.toBC, BC.Value.lifetimes] at ha
  rcases (mem_foldl_union _ _ _ _).mp ha with h | ⟨x, hx, hax⟩
  · simp at h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact ⟨u, hu, hax⟩

/-- The BC lifetimes of an unfolded constructor are those of its fields. -/
theorem Value.toBC_lifetimes_cons {T : String} {n : Nat} {τargs : List BC.Value}
    {vals : List Value} {a : Lifetime}
    (ha : a ∈ (Value.adt T n true none τargs vals [] none false).toBC.lifetimes) :
    ∃ u ∈ vals, a ∈ u.toBC.lifetimes := by
  simp only [Value.toBC, BC.Value.lifetimes] at ha
  rcases (mem_foldl_union _ _ _ _).mp ha with h | ⟨x, hx, hax⟩
  · simp at h
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact ⟨u, hu, hax⟩

end BorrowCheck.LLBCA

end
