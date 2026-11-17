module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeldLanded

/-!
# `promise_landed` and `held_promise_landed`: the transfer kit (K11″ K-KIT, w2 part)

`Env.PromiseLandedInv` and `Env.HeldPromiseLanded` (`reports/bc3-design-k11.md` §K″1, K-DEF round
50) read the named bindings (resp. the held values) of the environment through the hidden
lifetimes, the current-frame boundary and, in the hiding-chain disjunct of `Value.PromiseLanded`,
the anchor chains. This file gives the transports of the eval steps that keep the named bindings:
- `Value.PromiseLanded.of_chain`: the conclusion when the chains grow;
- `Env.PromiseLandedInv.of_named`: across a change keeping each named binding (possibly at another
  index, outside the current frame if it was) and the hidden lifetimes;
- `Env.PromiseLandedInv.swapHeld`: across a change of the held values;
- `Env.HeldPromiseLanded.push_noMB`, `.pop`: pushing a held value with no mutable borrow, popping;
- `Env.SimKitPL.swapHeld_noMB`: the kit form;
- `Env.HeldPromiseLanded.wrapOne`: wrapping the held head in a one-child spine node (`Box::new`). -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- `promise_landed`'s conclusion only reads the environment through the anchor chain. -/
theorem Value.PromiseLanded.of_chain {E E' : Env} {root : Value} {S : PathElems} {w : Value}
    {τ_p : BC.Ty} {X : PathElems} {a : Lifetime} (h : Value.PromiseLanded D E root S w τ_p X a)
    (hC : Env.chain E a ⊆ Env.chain E' a) : Value.PromiseLanded D E' root S w τ_p X a := by
  rcases h with h | h | h | h | ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · refine .inr (.inr (.inr (.inr ⟨Q, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩)))
    rcases hη with hη | ⟨η, hm, hc⟩
    · exact .inl hη
    · exact .inr ⟨η, hm, hC hc⟩

/-- **`promise_landed` across a change keeping the named bindings**: each named binding of `E'` is
    one of `E` (outside the current frame if it is in `E'`), no lifetime becomes hidden, and the
    chains grow. -/
theorem Env.PromiseLandedInv.of_named {Γ : BC.LftCtx} {E E' : Env}
    (h : Env.PromiseLandedInv D Γ E)
    (hb : ∀ i x root, E'.bindings[i]? = some (.named x, root) →
      ∃ j, E.bindings[j]? = some (.named x, root) ∧
        (E'.curFrame.bindings.length ≤ i → E.curFrame.bindings.length ≤ j))
    (hH : ∀ a, a ∈ E'.hidden → a ∈ E.hidden) (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) :
    Env.PromiseLandedInv D Γ E' := by
  intro i x root S ℓ α₀ α τ_p_0 τ_p w X a hb' hr hsub hexp hl ha
  obtain ⟨j, hj, hcur⟩ := hb i x root hb'
  refine (h j x root S ℓ α₀ α τ_p_0 τ_p w X a hj hr ?_ hexp hl ?_).of_chain (hC a)
  · rcases hsub with (hh | ⟨b, hb, hbh⟩) | ⟨hi, h'⟩
    · exact .inl (.inl (hH _ hh))
    · exact .inl (.inr ⟨b, hb, hH _ hbh⟩)
    · exact .inr ⟨hcur hi, h'⟩
  · rcases ha with hh | ⟨hi, hf⟩
    · exact .inl (hH _ hh)
    · exact .inr ⟨hcur hi, hf⟩

/-- The named bindings of `Env.consAnonList held' Ω` are those of `Env.consAnonList held Ω`, at
    the shifted index, outside the current frame if they were. -/
theorem Env.consAnonList_named_swap {held held' : List Value} {Ω : Env} {i : Nat} {x : String}
    {root : Value} (hb : (Env.consAnonList held' Ω).bindings[i]? = some (.named x, root)) :
    ∃ j, (Env.consAnonList held Ω).bindings[j]? = some (.named x, root) ∧
      ((Env.consAnonList held' Ω).curFrame.bindings.length ≤ i →
        (Env.consAnonList held Ω).curFrame.bindings.length ≤ j) := by
  rw [Env.bindings_consAnonList] at hb
  by_cases hi : i < held'.length
  · rw [List.getElem?_append_left (by simpa using hi)] at hb
    simp at hb
  · rw [List.getElem?_append_right (by simp; omega)] at hb
    refine ⟨i - held'.length + held.length, ?_, fun hle => ?_⟩
    · rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
      simpa using hb
    · rw [Env.consAnonList_curFrame_length] at hle ⊢
      omega

/-- **`promise_landed` across a change of the held values** keeping the hidden lifetimes and the
    anchor pairs (the pushes and pops of the eval steps). -/
theorem Env.PromiseLandedInv.swapHeld {Γ : BC.LftCtx} {held held' : List Value} {Ω : Env}
    (h : Env.PromiseLandedInv D Γ (Env.consAnonList held Ω))
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω).hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω).anchors ↔ p ∈ (Env.consAnonList held Ω).anchors) :
    Env.PromiseLandedInv D Γ (Env.consAnonList held' Ω) :=
  h.of_named (fun _ _ _ hb => Env.consAnonList_named_swap hb) (fun a ha => (hH a).mp ha)
    fun a => (Env.chain_congr_perm hH hA a).symm.subset

/-- **`held_promise_landed` after pushing a held value with no mutable borrow**, keeping the
    hidden lifetimes and the anchor pairs. -/
theorem Env.HeldPromiseLanded.push_noMB {held : List Value} {Ω : Env} {out : Value}
    (h : Env.HeldPromiseLanded D held Ω)
    (hout : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hH : ∀ a, a ∈ (Env.consAnonList (out :: held) Ω).hidden ↔
      a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList (out :: held) Ω).anchors ↔
      p ∈ (Env.consAnonList held Ω).anchors) :
    Env.HeldPromiseLanded D (out :: held) Ω := by
  intro k v S ℓ α₀ α τ_p_0 τ_p w X a hk hr hsub hexp hl ha
  cases k with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact absurd hr (hout _ _ _ _ _ _ _)
  | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have hsub' : α₀ ∈ (Env.consAnonList held Ω).hidden ∨
          ∃ b, α = some b ∧ b ∈ (Env.consAnonList held Ω).hidden := by
        rcases hsub with hh | ⟨b, hb, hbh⟩
        · exact .inl ((hH _).mp hh)
        · exact .inr ⟨b, hb, (hH _).mp hbh⟩
      exact (h k v S ℓ α₀ α τ_p_0 τ_p w X a hk hr hsub' hexp hl ((hH a).mp ha)).of_chain
        (Env.chain_congr_perm hH hA a).symm.subset

/-- **`held_promise_landed` after popping the held head**, keeping the hidden lifetimes and the
    anchor pairs. -/
theorem Env.HeldPromiseLanded.pop {held : List Value} {Ω : Env} {out : Value}
    (h : Env.HeldPromiseLanded D (out :: held) Ω)
    (hH : ∀ a, a ∈ (Env.consAnonList held Ω).hidden ↔
      a ∈ (Env.consAnonList (out :: held) Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held Ω).anchors ↔
      p ∈ (Env.consAnonList (out :: held) Ω).anchors) :
    Env.HeldPromiseLanded D held Ω := by
  intro k v S ℓ α₀ α τ_p_0 τ_p w X a hk hr hsub hexp hl ha
  have hsub' : α₀ ∈ (Env.consAnonList (out :: held) Ω).hidden ∨
      ∃ b, α = some b ∧ b ∈ (Env.consAnonList (out :: held) Ω).hidden := by
    rcases hsub with hh | ⟨b, hb, hbh⟩
    · exact .inl ((hH _).mp hh)
    · exact .inr ⟨b, hb, (hH _).mp hbh⟩
  exact (h (k + 1) v S ℓ α₀ α τ_p_0 τ_p w X a (by simpa using hk) hr hsub' hexp hl
    ((hH a).mp ha)).of_chain (Env.chain_congr_perm hH hA a).symm.subset

/-- **The promise kit after pushing a held value with no mutable borrow**, keeping the hidden
    lifetimes and the anchor pairs. -/
theorem Env.SimKitPL.push_noMB {Γ : BC.LftCtx} {held : List Value} {Ω : Env} {out : Value}
    (h : Env.SimKitPL D Γ held Ω)
    (hout : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hH : ∀ a, a ∈ (Env.consAnonList (out :: held) Ω).hidden ↔
      a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList (out :: held) Ω).anchors ↔
      p ∈ (Env.consAnonList held Ω).anchors) :
    Env.SimKitPL D Γ (out :: held) Ω :=
  ⟨h.promiseLanded.swapHeld hH hA, h.heldPromiseLanded.push_noMB hout hH hA⟩

/-- **The promise kit after popping the held head**, keeping the hidden lifetimes and the anchor
    pairs. -/
theorem Env.SimKitPL.pop {Γ : BC.LftCtx} {held : List Value} {Ω : Env} {out : Value}
    (h : Env.SimKitPL D Γ (out :: held) Ω)
    (hH : ∀ a, a ∈ (Env.consAnonList held Ω).hidden ↔
      a ∈ (Env.consAnonList (out :: held) Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held Ω).anchors ↔
      p ∈ (Env.consAnonList (out :: held) Ω).anchors) :
    Env.SimKitPL D Γ held Ω :=
  ⟨h.promiseLanded.swapHeld hH hA, h.heldPromiseLanded.pop hH hA⟩

/-- **The promise kit after pushing a held value hiding no lifetime and with no mutable borrow**
    (literals, copies of plain values, function pointers). Round m98I: takes the old kit `h`
    instead of `sim_inv` (whose old clauses went through the temporary bridge): the old-clause
    twin of `Env.SimInvariant.outerPushPlain_m98I`, for the call-argument path (plan item C). -/
theorem Env.SimKitPL.pushPlain {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {u : Value} (h : Env.SimKitPL D Γ held Ω) (hu : u.hidden = [])
    (hout : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read u S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.SimKitPL D Γ (u :: held) Ω := by
  have hT : Env.consAnonList (u :: held) Ω = Env.consAnon u (Env.consAnonList held Ω) := rfl
  refine h.push_noMB hout (fun a => ?_) (fun p => ?_)
  · rw [hT, Env.hidden_consAnon, hu, List.nil_append]
  · rw [hT, Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]

/-- **The promise kit after popping a held value hiding no lifetime.** Round m98I: takes the old
    kit `h` instead of `sim_inv` (old-clause twin of `Env.SimInvariant.outerPopPlain_m98I`). -/
theorem Env.SimKitPL.popPlain {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {u : Value} (h : Env.SimKitPL D Γ (u :: held) Ω) (hu : u.hidden = []) :
    Env.SimKitPL D Γ held Ω := by
  have hT : Env.consAnonList (u :: held) Ω = Env.consAnon u (Env.consAnonList held Ω) := rfl
  refine h.pop (fun a => ?_) (fun p => ?_)
  · rw [hT, Env.hidden_consAnon, hu, List.nil_append]
  · rw [hT, Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]

section Prepend

variable {f c : Value} {e : PathElem}

/-- A type anchor of a child is one of its parent, one step down. -/
theorem Value.TypeAnchor.prepend (hc : f.childAt e = some c)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y) {Q : PathElems} {v : Value}
    {τ : BC.Ty} (h : c.TypeAnchor D Q v τ) : f.TypeAnchor D (e :: Q) v τ := by
  have hR : ∀ {P r}, Read c P r → Read f (e :: P) r := fun h => Read.cons_iff.mpr ⟨c, hc, h⟩
  obtain ⟨Q₀, hsQ, hr, hk⟩ := h
  refine ⟨e :: Q₀, (hsp Q₀).mpr hsQ, hR hr, ?_⟩
  rcases hk with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr0, hd, hf⟩ |
      ⟨α, τ_p, β, τ_f, c', rfl, hr0, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c', rfl, hr0, hs', hnl, hτ⟩
  · exact .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hR hr0, hd, hf⟩
  · exact .inr (.inl ⟨α, τ_p, β, τ_f, c', rfl, hR hr0, hτ⟩)
  · exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c', rfl, hR hr0, hs', hnl, hτ⟩)

/-- Deep below ⊥ in a child is deep below ⊥ in its parent. -/
theorem Value.BelowBotD.prepend (hc : f.childAt e = some c)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y) {S : PathElems}
    (h : c.BelowBotD D S) : f.BelowBotD D (e :: S) := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, ha, hs⟩ := h
  exact ⟨e :: Q, v, τ, S₁, S₂, A, rfl, ha.prepend hc hsp, hs⟩

/-- Activated content of a child is activated content of its parent. -/
theorem Value.InArlArbContent.prepend (hc : f.childAt e = some c) {P : PathElems}
    (h : c.InArlArbContent P) : f.InArlArbContent (e :: P) := by
  obtain ⟨Q₀, R, u, rfl, hr, hu⟩ := h
  exact ⟨e :: Q₀, R, u, rfl, Read.cons_iff.mpr ⟨c, hc, hr⟩, hu⟩

/-- A hiding-chain fold of a child is one of its parent. -/
theorem Value.InsideFoldedHidingChainAlong.prepend {E : Env} {a : Lifetime}
    (hc : f.childAt e = some c) {P : PathElems} (h : c.InsideFoldedHidingChainAlong E P a) :
    f.InsideFoldedHidingChainAlong E (e :: P) a := by
  obtain ⟨Q, e', S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩ := h
  exact ⟨e :: Q, e', S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, Read.cons_iff.mpr ⟨c, hc, hr⟩, hη⟩

/-- An exposed borrow of a parent below a child is exposed in the child. -/
theorem Value.ExposedMB.unprepend (hc : f.childAt e = some c)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y) {S : PathElems}
    (h : f.ExposedMB D (e :: S)) : c.ExposedMB D S :=
  ⟨(hsp S).mp h.1, fun hb => h.2.1 (hb.prepend hc hsp), fun ha => h.2.2 (ha.prepend hc)⟩

/-- `promise_landed`'s conclusion for a borrow of a child holds for it in the parent. -/
theorem Value.PromiseLanded.prepend {E : Env} (hc : f.childAt e = some c) {S : PathElems}
    {w : Value} {τ_p : BC.Ty} {X : PathElems} {a : Lifetime}
    (h : Value.PromiseLanded D E c S w τ_p X a) : Value.PromiseLanded D E f (e :: S) w τ_p X a := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (h.prepend hc))))

end Prepend

/-- **`held_promise_landed` after packing the top held values into an aggregate** (tuples, ADTs,
    `Box::new`): each child of the new value is one of the packed values, along a folded-spine
    step, and the new value is no mutable borrow. -/
theorem Env.HeldPromiseLanded.pack {vs held : List Value} {Ω : Env} {out : Value}
    (h : Env.HeldPromiseLanded D (vs.reverse ++ held) Ω)
    (hH : ∀ a, a ∈ (Env.consAnonList (out :: held) Ω).hidden ↔
      a ∈ (Env.consAnonList (vs.reverse ++ held) Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList (out :: held) Ω).anchors ↔
      p ∈ (Env.consAnonList (vs.reverse ++ held) Ω).anchors)
    (hout : ∀ e c, out.childAt e = some c →
      c ∈ vs ∧ ∀ Y, out.FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, out ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.HeldPromiseLanded D (out :: held) Ω := by
  have hC := fun a => (Env.chain_congr_perm hH hA a).symm.subset
  intro k v S ℓ α₀ α τ_p_0 τ_p w X a hk hr hsub hexp hl ha
  have hsub' : α₀ ∈ (Env.consAnonList (vs.reverse ++ held) Ω).hidden ∨
      ∃ b, α = some b ∧ b ∈ (Env.consAnonList (vs.reverse ++ held) Ω).hidden := by
    rcases hsub with hh | ⟨b, hb, hbh⟩
    · exact .inl ((hH _).mp hh)
    · exact .inr ⟨b, hb, (hH _).mp hbh⟩
  cases k with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      cases S with
      | nil => exact absurd (Read.det (.base rfl rfl) hr) (hnmb _ _ _ _ _ _)
      | cons e S =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          obtain ⟨hmem, hsp⟩ := hout e c hc
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
            (List.mem_append_left held (List.mem_reverse.mpr hmem))
          exact ((h j c S ℓ α₀ α τ_p_0 τ_p w X a hj hrc hsub' (hexp.unprepend hc hsp) hl
            ((hH a).mp ha)).of_chain (hC a)).prepend hc
  | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have hk' : (vs.reverse ++ held)[vs.length + k]? = some v := by
        rw [List.getElem?_append_right (by simp)]
        simpa using hk
      exact (h _ v S ℓ α₀ α τ_p_0 τ_p w X a hk' hr hsub' hexp hl ((hH a).mp ha)).of_chain (hC a)

/-- **The promise kit after packing the top held values into an aggregate.** -/
theorem Env.SimKitPL.pack {Γ : BC.LftCtx} {vs held : List Value} {Ω : Env} {out : Value}
    (h : Env.SimKitPL D Γ (vs.reverse ++ held) Ω)
    (hH : ∀ a, a ∈ (Env.consAnonList (out :: held) Ω).hidden ↔
      a ∈ (Env.consAnonList (vs.reverse ++ held) Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList (out :: held) Ω).anchors ↔
      p ∈ (Env.consAnonList (vs.reverse ++ held) Ω).anchors)
    (hout : ∀ e c, out.childAt e = some c →
      c ∈ vs ∧ ∀ Y, out.FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, out ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.SimKitPL D Γ (out :: held) Ω :=
  ⟨h.promiseLanded.swapHeld hH hA, h.heldPromiseLanded.pack hH hA hout hnmb⟩

end BorrowCheck.LLBCA

end
