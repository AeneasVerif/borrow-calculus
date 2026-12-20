module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedWriteKit248
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynKit367B

@[expose] public section

/-! # `outer_mb_syn` across the write of one binding (round m367B)

Proof-only. The write transports of the stored clause `Env.OuterMbSyn_m353I` (field
`Env.SimInvariant.outerMbSyn`) for the steps writing a binding of any frame — the borrow twins of
round m354A's `Environment/OuterNFSynWrite354.lean`: a subject not below the write is (up to its
content) a mutable borrow of the source at the same path (`Write.mutBorrow_back_m248B`), and its
three syntactic disjuncts are kept by the write (`Value.synLanded_write_m354A`); a subject below
the write is one of the written node, for which the step supplies the burial
(`Env.OuterMbSyn_m353I.update_m367B`). A leaf no folded spine leaves and which is no mutable
borrow needs nothing (`Env.OuterMbSyn_m353I.leaf_m367B`). -/

namespace BorrowCheck.LLBCA

/-- **`outer_mb_syn` across the update of one binding by a write** (any frame): the subjects not
    below the write are the old ones; a subject below it (in the written node `x`), when the binding
    is outside the current frame, is buried by `hx`; `frz` and the anchor chains do not shrink. -/
theorem Env.OuterMbSyn_m353I.update_m367B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterMbSyn_m353I Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hx : Ω.curFrame.bindings.length ≤ i → ∀ Y ℓ α₀ α τ_p_0 τ_p w,
      Read x Y (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (α₀ ∉ Γ.frozen → α₀ ∉ Env.frz Γ (Ω.update i out) →
        ¬ out.FoldedSpineAlong (W ++ Y) ∨
          out.InsideFoldedHidingChainAlong (Ω.update i out) (W ++ Y) α₀) ∧
      (∀ a, α = some a → a ∉ Γ.frozen → a ∉ Env.frz Γ (Ω.update i out) →
        ¬ out.FoldedSpineAlong (W ++ Y) ∨
          out.InsideFoldedHidingChainAlong (Ω.update i out) (W ++ Y) a))
    (hfz : Env.frz Γ Ω ⊆ Env.frz Γ (Ω.update i out))
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a) :
    Env.OuterMbSyn_m353I Γ (Ω.update i out) := by
  intro j x' r P ℓ α₀ α τ_p_0 τ_p w hj hb hr
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : W <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      obtain ⟨n, hrn, hn⟩ := Read.split hr
      obtain rfl := Read.det hrn hw.readback
      exact hx hj Y ℓ α₀ α τ_p_0 τ_p w hn
    · obtain ⟨w₀, hr₀⟩ := Write.mutBorrow_back_m248B hw hm hr hWP
      have h' := h j x' root P ℓ α₀ α τ_p_0 τ_p w₀ hj hget hr₀
      exact ⟨fun hf hfrz => Value.synMb_of_chain_m367B
          (Value.synLanded_write_m354A hw hm hWP (h'.1 hf (fun hm' => hfrz (hfz hm')))) hC,
        fun a ha hf hfrz => Value.synMb_of_chain_m367B
          (Value.synLanded_write_m354A hw hm hWP (h'.2 a ha hf (fun hm' => hfrz (hfz hm')))) hC⟩
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    have h' := h j x' r P ℓ α₀ α τ_p_0 τ_p w hj hb hr
    exact ⟨fun hf hfrz => Value.synMb_of_chain_m367B (h'.1 hf (fun hm' => hfrz (hfz hm'))) hC,
      fun a ha hf hfrz => Value.synMb_of_chain_m367B (h'.2 a ha hf (fun hm' => hfrz (hfz hm'))) hC⟩

/-- **`outer_mb_syn` across the write of a leaf at a binding of any frame** (twin of
    `Env.OuterNFSyn_m349I.leaf_m354A`): a node no folded spine leaves and which is no mutable
    borrow; `frz` and the anchor chains do not shrink. -/
theorem Env.OuterMbSyn_m353I.leaf_m367B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterMbSyn_m353I Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hfz : Env.frz Γ Ω ⊆ Env.frz Γ (Ω.update i out))
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a) :
    Env.OuterMbSyn_m353I Γ (Ω.update i out) := by
  refine h.update_m367B hget hm hw (fun _ Y ℓ α₀ α τ_p_0 τ_p w hr => ?_) hfz hC
  cases Y with
  | nil => exact absurd (Read.det (.base rfl rfl) hr) (hxM ℓ α₀ α τ_p_0 τ_p w)
  | cons e T =>
      have hns : ¬ out.FoldedSpineAlong (W ++ e :: T) := fun hs =>
        hxS e T ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2
      exact ⟨fun _ _ => .inl hns, fun _ _ _ _ => .inl hns⟩

/-- **`outer_mb_syn` across a `⊥`-wrap** (the write of `⊥(some c)` at a binding of any frame): no
    folded spine enters `⊥`. -/
theorem Env.OuterMbSyn_m353I.botWrap_m367B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u c : Value} {τ : BC.Ty} {W : PathElems}
    (h : Env.OuterMbSyn_m353I Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W (.bot (some c) τ) out)
    (hfz : Env.frz Γ Ω ⊆ Env.frz Γ (Ω.update i out))
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a) :
    Env.OuterMbSyn_m353I Γ (Ω.update i out) :=
  h.leaf_m367B hget hm hw
    (fun e Y hs => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hs)
    (fun _ _ _ _ _ _ he => by cases he) hfz hC

end BorrowCheck.LLBCA

end
