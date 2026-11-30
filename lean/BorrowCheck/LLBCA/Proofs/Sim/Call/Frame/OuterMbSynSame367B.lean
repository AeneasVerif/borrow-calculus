module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynKit360
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynWrite367B

@[expose] public section

/-! # `outer_mb_syn` with its gate and chain read in a fixed environment (round m367B)

Proof-only (`reports/bc3-wB-m367.md`). The borrow twin of round m360A's
`Call/Frame/OuterNFSynKit360.lean`: the stored clause `Env.OuterMbSyn_m353I` with its gate `frz`
and its hiding chain read in a FIXED environment `E` (`Env.OuterMbSynIn_m367B`, the clause at
`E = Ω`), and its binding-update transports, which need no hypothesis on the hidden lifetimes or
the anchor pairs: a write (`update_m367B`), a write at a free slot (`slotWrite_m367B`), a gated
write (`writeGate_m367B`), a leaf (`leaf_m367B`), a same-shape rewrite keeping the initial lifetime
of a rewritten mutable borrow (`update_same_m367B`), a step keeping the outer frames
(`of_outFrames_m367B`). The environment is restored at the end of a run by
`Env.OuterMbSynIn_m367B.toMb_of_sub_m367B` (`frz` and the chains do not shrink).
-/

namespace BorrowCheck.LLBCA

/-- Proof-only (round m367B): **`outer_mb_syn` with the frozen-reached gate and the hiding chain
    read in `E`**. At `E = Ω` it is `Env.OuterMbSyn_m353I Γ Ω` (definitionally). -/
def Env.OuterMbSynIn_m367B (Γ : BC.LftCtx) (E Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∉ Γ.frozen → α₀ ∉ Env.frz Γ E →
    ¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P ∨ root.InsideFoldedHidingChainAlong E P α₀

theorem Env.OuterMbSyn_m353I.toIn_m367B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω) : Env.OuterMbSynIn_m367B Γ Ω Ω := h

theorem Env.OuterMbSynIn_m367B.toMb_m367B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterMbSynIn_m367B Γ Ω Ω) : Env.OuterMbSyn_m353I Γ Ω := h

/-- The environment of the gate and the chain may change when its anchor pairs and hidden
    lifetimes only grow (the gate `frz` and the chains grow). -/
theorem Env.OuterMbSynIn_m367B.env_m367B {Γ : BC.LftCtx} {E E' Ω : Env}
    (h : Env.OuterMbSynIn_m367B Γ E Ω) (hH : ∀ x ∈ E.hidden, x ∈ E'.hidden)
    (hA : ∀ p ∈ E.anchors, p ∈ E'.anchors) : Env.OuterMbSynIn_m367B Γ E' Ω := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hf hfz
  exact Value.synMb_of_chain_m367B
    (h i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hf
      fun hm => hfz (Env.frz_mono_of_anchors subset_rfl hA hm))
    (Env.chain_sub_m354A hH hA)

/-- The pass's end: same hidden lifetimes, anchor pairs up to permutation. -/
theorem Env.OuterMbSynIn_m367B.toMb_of_perm_m367B {Γ : BC.LftCtx} {E Ω : Env}
    (h : Env.OuterMbSynIn_m367B Γ E Ω) (hH : Ω.hidden = E.hidden) (hA : Ω.anchors.Perm E.anchors) :
    Env.OuterMbSyn_m353I Γ Ω :=
  (h.env_m367B (fun x hx => by rw [hH]; exact hx) fun p hp => hA.mem_iff.mpr hp).toMb_m367B

/-! ### The binding-update transports -/

/-- **`Env.OuterMbSynIn_m367B` across the update of one binding by a write** (any frame): the
    subjects not below the write are (up to their content) the old ones; a subject below it (in the
    written node `x`), when the binding is a named one outside the current frame, is buried by
    `hx`. -/
theorem Env.OuterMbSynIn_m367B.update_m367B {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m367B Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hx : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' →
      ∀ Y ℓ α₀ α τ_p_0 τ_p w, Read x Y (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∉ Γ.frozen →
      α₀ ∉ Env.frz Γ E →
      ¬ out.FoldedSpineAlong (W ++ Y) ∨ out.InArlArbContent (W ++ Y) ∨
        out.InsideFoldedHidingChainAlong E (W ++ Y) α₀) :
    Env.OuterMbSynIn_m367B Γ E (Ω.update i out) := by
  intro j x' r P ℓ α₀ α τ_p_0 τ_p w hj hb hr hf hfz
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
      exact hx hj x' rfl Y ℓ α₀ α τ_p_0 τ_p w hn hf hfz
    · obtain ⟨w₀, hr₀⟩ := Write.mutBorrow_back_m248B hw hm hr hWP
      exact Value.synLanded_write_m354A hw hm hWP (h j x' root P ℓ α₀ α τ_p_0 τ_p w₀ hj hget hr₀ hf hfz)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P ℓ α₀ α τ_p_0 τ_p w hj hb hr hf hfz

/-- **`Env.OuterMbSynIn_m367B` across a write at a free slot** (off the folded spines or in
    activated content: every path below it stays so). -/
theorem Env.OuterMbSynIn_m367B.slotWrite_m367B {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m367B Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hs : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' → root.SynFree_m360A W) :
    Env.OuterMbSynIn_m367B Γ E (Ω.update i out) := by
  refine h.update_m367B hget hm hw fun hi x' hx Y _ _ _ _ _ _ _ _ _ => ?_
  rcases (hs hi x' hx).arrival_m360A hm hw Y with h1 | h2
  · exact .inl h1
  · exact .inr (.inl h2)

/-- **`Env.OuterMbSynIn_m367B` across a gated write**: the written node is no mutable borrow
    (`hat`), its deeper subjects are off its folded spines or in its activated content (`hbelow`). -/
theorem Env.OuterMbSynIn_m367B.writeGate_m367B {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m367B Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ e Y ℓ α₀ α τ_p_0 τ_p w, Read x (e :: Y) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hat : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.OuterMbSynIn_m367B Γ E (Ω.update i out) := by
  refine h.update_m367B hget hm hw fun _ _ _ Y ℓ α₀ α τ_p_0 τ_p w hl _ _ => ?_
  cases Y with
  | nil => exact absurd (Read.det (.base rfl rfl) hl) (hat ℓ α₀ α τ_p_0 τ_p w)
  | cons e Y =>
      rcases hbelow e Y ℓ α₀ α τ_p_0 τ_p w hl with hns | harl
      · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2
      · obtain ⟨Q₀, R, v, hEq, hru, hv⟩ := harl
        exact .inr (.inl ⟨W ++ Q₀, R, v, by rw [hEq, List.append_assoc],
          hw.readback.append hru, hv⟩)

/-- **`Env.OuterMbSynIn_m367B` across the write of a leaf** (no folded spine leaves the written
    node, which is no mutable borrow). -/
theorem Env.OuterMbSynIn_m367B.leaf_m367B {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m367B Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxM : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.OuterMbSynIn_m367B Γ E (Ω.update i out) :=
  h.writeGate_m367B hget hm hw (fun e Y _ _ _ _ _ _ _ => .inl (hxS e Y)) hxM

/-- **`Env.OuterMbSynIn_m367B` across a same-shape rewrite of one binding** (any frame): the new
    node, when a mutable borrow, has the old node's initial lifetime (`hM`). -/
theorem Env.OuterMbSynIn_m367B.update_same_m367B {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x n : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m367B Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ ℓ' α' τ_p_0' τ_p' w', n = .mutBorrow ℓ' α₀ α' τ_p_0' τ_p' w') :
    Env.OuterMbSynIn_m367B Γ E (Ω.update i out) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P ℓ α₀ α τ_p_0 τ_p w hle hb hl hf hfz
  rw [Env.curFrame_bindings_length_update] at hle
  rw [Env.bindings_update Ω i out hget] at hb
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hl₀ : ∃ ℓ' α' τ_p_0' τ_p' w', Read root P (.mutBorrow ℓ' α₀ α' τ_p_0' τ_p' w') := by
      obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hl
      rcases hm' with ⟨-, hmx, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨ℓ', α', τ_p_0', τ_p', w', hn⟩ := hM ℓ α₀ α τ_p_0 τ_p w hmx.symm
        exact ⟨ℓ', α', τ_p_0', τ_p', w', hn ▸ hrm'⟩
      · exact ⟨ℓ, α, τ_p_0, τ_p, w, hrm'⟩
      · obtain ⟨w', rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
        exact ⟨ℓ, α, τ_p_0, τ_p, w', hrm'⟩
    obtain ⟨ℓ', α', τ_p_0', τ_p', w', hl₀⟩ := hl₀
    rcases h j x' root P ℓ' α₀ α' τ_p_0' τ_p' w' hle hget hl₀ hf hfz with hns | harl | hfc
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr (.inl (hArl P harl))
    · exact .inr (.inr (hfc.write_same_tuD hw hr hH))
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P ℓ α₀ α τ_p_0 τ_p w hle hb hl hf hfz

/-- `Env.OuterMbSynIn_m367B.update_same_m367B` when the new node is no mutable borrow. -/
theorem Env.OuterMbSynIn_m367B.update_sameNo_m367B {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x n : Value} {W : PathElems}
    (h : Env.OuterMbSynIn_m367B Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hno : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.OuterMbSynIn_m367B Γ E (Ω.update i out) :=
  h.update_same_m367B hget hw hr hH hH' hArl fun ℓ α₀ α τ_p_0 τ_p w hx =>
    absurd hx (hno ℓ α₀ α τ_p_0 τ_p w)

/-- `Env.OuterMbSynIn_m367B` across a step keeping every outer binding. -/
theorem Env.OuterMbSynIn_m367B.of_outFrames_m367B {Γ : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.OuterMbSynIn_m367B Γ E Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings) :
    Env.OuterMbSynIn_m367B Γ E Ω' := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hf hfz
  have hi' : Ω.curFrame.bindings.length ≤
      i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length := Nat.le_add_left _ _
  refine h _ x root P ℓ α₀ α τ_p_0 τ_p w hi' ?_ hr hf hfz
  rw [Env.bindings_outer_m354A Ω hi', Nat.add_sub_cancel, ← hout, ← Env.bindings_outer_m354A Ω' hi]
  exact hb

/-- **Back to the clause** at the run's end: `frz` and the anchor chains of the fixed environment
    are below the target's. -/
theorem Env.OuterMbSynIn_m367B.toMb_of_sub_m367B {Γ : BC.LftCtx} {E Ω : Env}
    (h : Env.OuterMbSynIn_m367B Γ E Ω) (hfz : Env.frz Γ E ⊆ Env.frz Γ Ω)
    (hC : ∀ a, Env.chain E a ⊆ Env.chain Ω a) : Env.OuterMbSyn_m353I Γ Ω := by
  intro i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hf hfrz
  exact Value.synMb_of_chain_m367B
    (h i x root P ℓ α₀ α τ_p_0 τ_p w hi hb hr hf fun hm => hfrz (hfz hm)) hC

/-- **`outer_mb_syn` across a same-shape rewrite of one binding** (any frame; the borrow twin of
    `Env.OuterNFSyn_m349I.update_same_m354A`): a rewritten mutable borrow keeps its initial
    lifetime (`hM`); `frz` and the anchor chains do not shrink. -/
theorem Env.OuterMbSyn_m353I.update_same_m367B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x n : Value} {W : PathElems}
    (h : Env.OuterMbSyn_m353I Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hM : ∀ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ∃ ℓ' α' τ_p_0' τ_p' w', n = .mutBorrow ℓ' α₀ α' τ_p_0' τ_p' w')
    (hfz : Env.frz Γ Ω ⊆ Env.frz Γ (Ω.update i out))
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a) :
    Env.OuterMbSyn_m353I Γ (Ω.update i out) :=
  (h.toIn_m367B.update_same_m367B hget hw hr hH hH' hArl hM).toMb_of_sub_m367B hfz hC

end BorrowCheck.LLBCA

end
