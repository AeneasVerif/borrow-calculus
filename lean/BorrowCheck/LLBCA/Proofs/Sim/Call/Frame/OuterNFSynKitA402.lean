module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynKit360
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SubjA402

@[expose] public section

/-! # V1's `outer_nf_syn` with its chain read in a fixed environment (round m402A)

Proof-only (`reports/bc3-wA-m402.md`). Round m402A switches the stored clause `outer_nf_syn`
(`Env.OuterNFSyn_m349I`) to V1's form: subjects `Value.SubjA_m402A`, conclusion "off the folded
spine or chain-landed" (no activated-content disjunct). This file is the V1 twin of round m360A's
fixed-environment kit (`Call/Frame/OuterNFSynKit360.lean`, whose C2-FD form `Env.OuterNFSynIn_m360A`
is kept as the End run's slot fact `Env.RunSyn_m360A`): `Env.OuterNFSynInA_m402A` and its binding-update
transports, used along the End's metadata End, closing drop, post-phase walk and exit pass.
-/

namespace BorrowCheck.LLBCA

/-- Proof-only (round m402A): **V1's `outer_nf_syn` with the hiding chain and `frz` read in `E`**.
    At `E = Ω` it is `Env.OuterNFSyn_m349I Γ Ω` (definitionally). -/
def Env.OuterNFSynInA_m402A (Γ : BC.LftCtx) (E Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    ((root.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
      (root.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ E)) →
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong E P a

theorem Env.OuterNFSyn_m349I.toInA_m402A {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω) : Env.OuterNFSynInA_m402A Γ Ω Ω := h

theorem Env.OuterNFSynInA_m402A.toNF_m402A {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterNFSynInA_m402A Γ Ω Ω) : Env.OuterNFSyn_m349I Γ Ω := h

/-- V1's clause gives the C2-FD form (with its activated disjunct unused, and on the landing
    subjects only): the run's slot fact at the End's entry. -/
theorem Env.OuterNFSyn_m349I.toIn_m360A {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω) : Env.OuterNFSynIn_m360A Γ Ω Ω := by
  intro i x root P a hi hb hs hf
  rcases h i x root P a hi hb (.inl ⟨hs, hf⟩) with h1 | h2
  · exact .inl h1
  · exact .inr (.inr h2)

/-- The chain environment (and `frz`) may grow. -/
theorem Env.OuterNFSynInA_m402A.chain_m402A {Γ : BC.LftCtx} {E E' Ω : Env}
    (h : Env.OuterNFSynInA_m402A Γ E Ω) (hfz : Env.frz Γ E ⊆ Env.frz Γ E')
    (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) :
    Env.OuterNFSynInA_m402A Γ E' Ω := by
  intro i x root P a hi hb hs
  have hs₀ : (root.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
      (root.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ E) := by
    rcases hs with ⟨hl, hf⟩ | ⟨hrb, hf, hfrz⟩
    · exact .inl ⟨hl, hf⟩
    · exact .inr ⟨hrb, hf, fun hm => hfrz (hfz hm)⟩
  rcases h i x root P a hi hb hs₀ with h1 | h3
  · exact .inl h1
  · exact .inr (h3.of_chain_m354A hC)

/-- The frozen set may grow. -/
theorem Env.OuterNFSynInA_m402A.frozen_m402A {Γ Γ' : BC.LftCtx} {E Ω : Env}
    (h : Env.OuterNFSynInA_m402A Γ E Ω) (hf : Γ.frozen ⊆ Γ'.frozen) :
    Env.OuterNFSynInA_m402A Γ' E Ω := by
  intro i x root P a hi hb hs
  refine h i x root P a hi hb ?_
  rcases hs with ⟨hl, hfr⟩ | ⟨hrb, hfr, hfrz⟩
  · exact .inl ⟨hl, fun hm => hfr (hf hm)⟩
  · exact .inr ⟨hrb, fun hm => hfr (hf hm), fun hm => hfrz (Env.reach_mono hf hm)⟩

/-- `Env.OuterNFSyn_m349I` only reads the frozen set of its context. -/
theorem Env.OuterNFSyn_m349I.frozen_m360A {Γ Γ' : BC.LftCtx} {Ω : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω) (hf : Γ.frozen ⊆ Γ'.frozen) : Env.OuterNFSyn_m349I Γ' Ω :=
  (h.toInA_m402A.frozen_m402A hf).toNF_m402A

/-- **Across the update of one binding by a write** (any frame): the subjects not below the write
    are the old ones; a subject below it (in the written node `x`), when the binding is a named one
    outside the current frame, is landed by `hx`. -/
theorem Env.OuterNFSynInA_m402A.update_m402A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterNFSynInA_m402A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hx : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' →
      ∀ Y a, ((x.LandSubjectAt Y a ∧ a ∉ Γ.frozen) ∨
        (x.RbNeAt_m402A Y a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ E)) →
      ¬ out.FoldedSpineAlong (W ++ Y) ∨ out.InsideFoldedHidingChainAlong E (W ++ Y) a) :
    Env.OuterNFSynInA_m402A Γ E (Ω.update i out) := by
  intro j x' r P a hj hb hs
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : W <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      rcases hs with ⟨hl, hf⟩ | ⟨hrb, hf, hfrz⟩
      · obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hl
        obtain ⟨w, hrw, hwn⟩ := Read.split hrn
        obtain rfl := Read.det hrw hw.readback
        exact hx hj x' rfl Y a (.inl ⟨Value.LandSubjectAt.of_read_tuD hwn hn, hf⟩)
      · obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr_rb, hne⟩ := hrb
        obtain ⟨w, hrw, hwn⟩ := Read.split hr_rb
        obtain rfl := Read.det hrw hw.readback
        exact hx hj x' rfl Y a (.inr ⟨⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hwn, hne⟩, hf, hfrz⟩)
    · have hs₀ : (root.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
          (root.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ E) := by
        rcases hs with ⟨hl, hf⟩ | ⟨hrb, hf, hfrz⟩
        · exact .inl ⟨hl.write_tuD (Write.reverse_tuD hw hm) hWP, hf⟩
        · exact .inr ⟨hrb.write (Write.reverse_tuD hw hm) hWP, hf, hfrz⟩
      exact Value.synLanded_write_m354A hw hm hWP (h j x' root P a hj hget hs₀)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P a hj hb hs

/-- Below a path off the folded spines, every path stays off them across a write there. -/
theorem Value.offSpine_arrival_m402A {root out x u : Value} {W : PathElems}
    (h : ¬ root.FoldedSpineAlong W) (hm : Read root W u) (hw : Write root W x out)
    (Y : PathElems) : ¬ out.FoldedSpineAlong (W ++ Y) := fun hs => h
  ((Value.FoldedSpineAlong.write_at_iff_m360A hm hw).mp
    ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).1)

/-- **Across a write at a slot off the folded spines** (the arrivals). -/
theorem Env.OuterNFSynInA_m402A.slotWrite_m402A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterNFSynInA_m402A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hs : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' → ¬ root.FoldedSpineAlong W) :
    Env.OuterNFSynInA_m402A Γ E (Ω.update i out) :=
  h.update_m402A hget hm hw fun hi x' hx Y _ _ =>
    .inl (Value.offSpine_arrival_m402A (hs hi x' hx) hm hw Y)

/-- **Across a gated write**: the written node's subjects at its root are the old node's (`hatL`,
    `hatR`), its deeper subjects are off its folded spines (`hbelow`). -/
theorem Env.OuterNFSynInA_m402A.writeGate_m402A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterNFSynInA_m402A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ e Y a, x.SubjA_m402A (e :: Y) a → ¬ x.FoldedSpineAlong (e :: Y))
    (hatL : ∀ a, x.LandSubjectAt [] a → u.LandSubjectAt [] a)
    (hatR : ∀ a, x.RbNeAt_m402A [] a → u.SubjA_m402A [] a) :
    Env.OuterNFSynInA_m402A Γ E (Ω.update i out) := by
  refine h.update_m402A hget hm hw fun hi x' hx Y a hs => ?_
  subst hx
  cases Y with
  | nil =>
      rw [List.append_nil]
      have hs₀ : (root.LandSubjectAt W a ∧ a ∉ Γ.frozen) ∨
          (root.RbNeAt_m402A W a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ E) := by
        rcases hs with ⟨hl, hf⟩ | ⟨hrb, hf, hfrz⟩
        · exact .inl ⟨Value.LandSubjectAt.of_read_tuD hm (hatL a hl), hf⟩
        · rcases hatR a hrb with huL | huR
          · exact .inl ⟨Value.LandSubjectAt.of_read_tuD hm huL, hf⟩
          · exact .inr ⟨by simpa using huR.append hm, hf, hfrz⟩
      rcases h i x' root W a hi hget hs₀ with hns | hfc
      · exact .inl fun hs' => hns ((Value.FoldedSpineAlong.write_at_iff_m360A hm hw).mp hs')
      · exact .inr (hfc.write_at_m1w3 hw)
  | cons e Y =>
      have hsA : x.SubjA_m402A (e :: Y) a := by
        rcases hs with ⟨hl, -⟩ | ⟨hrb, -, -⟩
        · exact .inl hl
        · exact .inr hrb
      exact .inl fun hs' => hbelow e Y a hsA ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs').2

/-- **Across the write of a leaf** (no folded spine leaves the written node, which is no
    subject). -/
theorem Env.OuterNFSynInA_m402A.leaf_m402A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterNFSynInA_m402A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ a, ¬ x.SubjA_m402A [] a) :
    Env.OuterNFSynInA_m402A Γ E (Ω.update i out) :=
  h.writeGate_m402A hget hm hw (fun e Y _ _ => hxS e Y)
    (fun a hl => absurd (.inl hl) (hxL a)) (fun a hrb => absurd (.inr hrb) (hxL a))

/-- **Across a same-shape rewrite of one binding** (any frame). -/
theorem Env.OuterNFSynInA_m402A.update_same_m402A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x n : Value} {W : PathElems}
    (h : Env.OuterNFSynInA_m402A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hL : ∀ a, x.HardLoanAt [] a → n.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → n.SoftNode a)
    (hR : ∀ a, x.RbNeAt_m402A [] a → n.RbNeAt_m402A [] a) :
    Env.OuterNFSynInA_m402A Γ E (Ω.update i out) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P a hle hb hs
  rw [Env.curFrame_bindings_length_update] at hle
  rw [Env.bindings_update Ω i out hget] at hb
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hs₀ : (root.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
        (root.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ E) := by
      rcases hs with ⟨hl, hf⟩ | ⟨hrb, hf, hfrz⟩
      · exact .inl ⟨Value.LandSubjectAt.same_back_m402A hwr hrx hH'.1 hL hS hl, hf⟩
      · exact .inr ⟨Value.RbNeAt_m402A.same_back_m402A hwr hrx hH'.1 hR hrb, hf, hfrz⟩
    rcases h j x' root P a hle hget hs₀ with hns | hfc
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr (hfc.write_same_tuD hw hr hH)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P a hle hb hs

/-- `Env.OuterNFSynInA_m402A.update_same_m402A` when the new node is no subject. -/
theorem Env.OuterNFSynInA_m402A.update_sameNo_m402A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x n : Value} {W : PathElems}
    (h : Env.OuterNFSynInA_m402A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hno : ∀ a, ¬ x.SubjA_m402A [] a) : Env.OuterNFSynInA_m402A Γ E (Ω.update i out) :=
  h.update_same_m402A hget hw hr hH hH' (fun a hl => absurd (.inl (.inl hl)) (hno a))
    (fun a hs => absurd (.inl (.inr (Value.softLoanAt_iff.mpr ⟨x, .base rfl rfl, hs⟩))) (hno a))
    fun a hrb => absurd (.inr hrb) (hno a)

/-- Across a step keeping every outer binding (the current frame's length too). -/
theorem Env.OuterNFSynInA_m402A.of_outFrames_m402A {Γ : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.OuterNFSynInA_m402A Γ E Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings) :
    Env.OuterNFSynInA_m402A Γ E Ω' := by
  intro i x root P a hi hb hs
  have hi' : Ω.curFrame.bindings.length ≤
      i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length := Nat.le_add_left _ _
  refine h _ x root P a hi' ?_ hs
  rw [Env.bindings_outer_m354A Ω hi', Nat.add_sub_cancel, ← hout, ← Env.bindings_outer_m354A Ω' hi]
  exact hb

/-- **Across a pointwise binding relation keeping the frames**, whose related values carry the
    gated clause (`hR`). -/
theorem Env.OuterNFSynInA_m402A.of_forall₂_m402A {Γ Γ' : BC.LftCtx} {E E' Ω Ω' : Env}
    {R : Value → Value → Prop} (h : Env.OuterNFSynInA_m402A Γ E Ω)
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hrel : List.Forall₂ (fun p p' : BC.Binder × Value => p.1 = p'.1 ∧ R p.2 p'.2)
      Ω.bindings Ω'.bindings)
    (hR : ∀ v v', R v v' →
      (∀ P a, ((v.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
          (v.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ E)) →
        ¬ v.FoldedSpineAlong P ∨ v.InsideFoldedHidingChainAlong E P a) →
      ∀ P a, ((v'.LandSubjectAt P a ∧ a ∉ Γ'.frozen) ∨
          (v'.RbNeAt_m402A P a ∧ a ∉ Γ'.frozen ∧ a ∉ Env.frz Γ' E')) →
        ¬ v'.FoldedSpineAlong P ∨ v'.InsideFoldedHidingChainAlong E' P a) :
    Env.OuterNFSynInA_m402A Γ' E' Ω' := by
  intro i x root P a hi hb hs
  obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hRv⟩ := List.Forall₂.exists_of_getElem?_right hrel hb
  simp only at hb₀
  subst hb₀
  exact hR v root hRv (fun P' a' hs' => h i x v P' a' (hlen ▸ hi) hsrc hs') P a hs

end BorrowCheck.LLBCA

end
