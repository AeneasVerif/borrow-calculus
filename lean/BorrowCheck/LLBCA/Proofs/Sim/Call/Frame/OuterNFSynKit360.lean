module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynSame354

@[expose] public section

/-! # `outer_nf_syn` with its chain read in a fixed environment (round m360A)

Proof-only (`reports/bc3-wA-m360.md`). The stored clause `Env.OuterNFSyn_m349I` reads its
hiding-chain disjunct in the environment it speaks about. Along a run of steps whose individual
writes may change the hidden lifetimes of a binding (the two writes of a give-back), the chain is
read in a FIXED environment `E` (`Env.OuterNFSynIn_m360A`, the clause at `E = Ω`); the run's end
restores `E` to its target by the chain inclusion of the whole run. The write transports need no
chain hypothesis:
* `Env.OuterNFSynIn_m360A.update_m360A`: a subject not below the write is an old one (as
  `Env.OuterNFSyn_m349I.update_m354A`);
* `Env.OuterNFSynIn_m360A.writeGate_m360A`: a written node whose subjects at its root are the old
  node's and whose deeper subjects are off its folded spines or in its activated content;
* `Env.OuterNFSynIn_m360A.slotWrite_m360A`: a write at a slot off the folded spines or in
  activated content (`Value.SynFree_m360A`, every path below it stays so:
  `Value.SynFree_m360A.arrival_m360A`);
* `Env.OuterNFSynIn_m360A.update_same_m360A`: a same-shape rewrite (as
  `Env.OuterNFSyn_m349I.update_same_m354A`);
* `Env.OuterNFSynIn_m360A.of_forall₂_m360A`: a pointwise binding relation keeping the frames.
-/

namespace BorrowCheck.LLBCA

/-- Proof-only (round m360A): **`outer_nf_syn` with the hiding chain read in `E`**, in design C2-FD's
    form (landing subjects; off spine, in activated content or chain-landed). Round m402A: the stored
    clause is V1's (`Env.OuterNFSyn_m349I`, its fixed-environment form
    `Env.OuterNFSynInA_m402A`, `Call/Frame/OuterNFSynKitA402.lean`); this form is implied by it
    (`Env.OuterNFSyn_m349I.toIn_m360A`) and kept as the End run's slot fact (`Env.RunSyn_m360A`, read by
    the slot burial C1, `Call/Frame/SlotInvEnd374.lean`). -/
def Env.OuterNFSynIn_m360A (Γ : BC.LftCtx) (E Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    root.LandSubjectAt P a → a ∉ Γ.frozen →
    ¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P ∨ root.InsideFoldedHidingChainAlong E P a

/-- Proof-only (round m360A): **a slot no arrival can expose**: off the folded spines or in
    activated content (the chain-free part of the clause's conclusion). -/
def Value.SynFree_m360A (root : Value) (P : PathElems) : Prop :=
  ¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P

/-- The chain environment may grow. -/
theorem Env.OuterNFSynIn_m360A.chain_m360A {Γ : BC.LftCtx} {E E' Ω : Env}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) :
    Env.OuterNFSynIn_m360A Γ E' Ω := by
  intro i x root P a hi hb hs hf
  rcases h i x root P a hi hb hs hf with h1 | h2 | h3
  · exact .inl h1
  · exact .inr (.inl h2)
  · exact .inr (.inr (h3.of_chain_m354A hC))

/-- The frozen set may grow. -/
theorem Env.OuterNFSynIn_m360A.frozen_m360A {Γ Γ' : BC.LftCtx} {E Ω : Env}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hf : Γ.frozen ⊆ Γ'.frozen) :
    Env.OuterNFSynIn_m360A Γ' E Ω :=
  fun i x root P a hi hb hs hfr => h i x root P a hi hb hs fun hm => hfr (hf hm)

/-- A chain-landed position's lifetime is hidden in the binding's environment or in the chain
    environment. -/
theorem Value.InsideFoldedHidingChainAlong.hiddenIn_m360A {E Ω : Env} {i : Nat} {b : BC.Binder}
    {root : Value} {P : PathElems} {a : Lifetime} (hb : Ω.bindings[i]? = some (b, root))
    (h : root.InsideFoldedHidingChainAlong E P a) : a ∈ Ω.hidden ∨ a ∈ E.hidden := by
  obtain ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, -, hr, hm⟩ := h
  rcases hm with hm | ⟨η, -, hη⟩
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
    exact .inl (Env.mem_hidden_of_lookup hl a (hr.hidden_subset a (by simp [Value.hidden, hm])))
  · by_contra hna
    push Not at hna
    rw [Env.chain_eq_empty_of_not_hidden hna.2] at hη
    exact absurd hη (Finset.notMem_empty η)

/-- **The slot fact from the clause**: an outer subject of a lifetime neither frozen nor hidden
    (in the binding's and in the chain environment) is off the folded spines or in activated
    content. -/
theorem Env.OuterNFSynIn_m360A.slot_m360A {Γ : BC.LftCtx} {E Ω : Env}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} (hi : Ω.curFrame.bindings.length ≤ i)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (hf : a ∉ Γ.frozen) (hhΩ : a ∉ Ω.hidden) (hhE : a ∉ E.hidden) : root.SynFree_m360A P := by
  rcases h i x root P a hi hb hsub hf with h1 | h2 | h3
  · exact .inl h1
  · exact .inr h2
  · exact ((h3.hiddenIn_m360A hb).elim hhΩ hhE).elim

/-! ### Value-level write facts -/

/-- A write at `W` keeps the folded spine to `W` both ways (the written node is not crossed). -/
theorem Value.FoldedSpineAlong.write_at_iff_m360A {root out x u : Value} {W : PathElems}
    (hm : Read root W u) (hw : Write root W x out) :
    out.FoldedSpineAlong W ↔ root.FoldedSpineAlong W := by
  have hne : ∀ e Y, W ≠ W ++ e :: Y := fun e Y he => by
    have := congrArg List.length he
    simp at this
  exact ⟨fun hs => Value.FoldedSpineAlong.write_tuD hs (Write.reverse_tuD hw hm) hne,
    fun hs => Value.FoldedSpineAlong.write_tuD hs hw hne⟩

/-- **Below a free slot, whatever is written stays free.** -/
theorem Value.SynFree_m360A.arrival_m360A {root out x u : Value} {W : PathElems}
    (h : root.SynFree_m360A W) (hm : Read root W u) (hw : Write root W x out) (Y : PathElems) :
    out.SynFree_m360A (W ++ Y) := by
  rcases h with hns | harl
  · refine .inl fun hs => hns ?_
    exact (Value.FoldedSpineAlong.write_at_iff_m360A hm hw).mp
      ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).1
  · refine .inr ?_
    obtain ⟨Q₀, R, v, hW, hru, hv⟩ := harl
    have hWQ : ¬ W <+: Q₀ := fun h' => by
      have := h'.length_le
      rw [hW] at this
      simp at this
      omega
    obtain ⟨v', hru', hk⟩ := Write.read_not_below_tuD hw hru hWQ
    refine ⟨Q₀, R ++ Y, v', by simp [hW], hru', ?_⟩
    rcases hk with rfl | ⟨Z, -, hZ, hwZ⟩
    · exact hv
    · rcases hv with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
      · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ hZ
        exact .inl ⟨α, τ_p, β, τ_f, c', rfl⟩
      · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ hZ
        exact .inr ⟨α, τ_p, τ_c, β, τ_f, c', rfl⟩

/-- A free path not below a write stays free. -/
theorem Value.SynFree_m360A.write_m360A {root out x u : Value} {W P : PathElems}
    (h : root.SynFree_m360A P) (hm : Read root W u) (hw : Write root W x out) (hW : ¬ W <+: P) :
    out.SynFree_m360A P := by
  rcases h with hns | harl
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hm)
      fun e Y he => hW ⟨e :: Y, he.symm⟩)
  · exact .inr (harl.write_tuD hw hW)

/-- A free path at a write stays free. -/
theorem Value.SynFree_m360A.write_at_m360A {root out x u : Value} {W : PathElems}
    (h : root.SynFree_m360A W) (hm : Read root W u) (hw : Write root W x out) :
    out.SynFree_m360A W := by
  have h' := h.arrival_m360A hm hw []
  rwa [List.append_nil] at h'

/-- The three syntactic disjuncts of design C2-FD are kept by a write not above the path (the
    form of `Value.synLanded_write_m354A` before round m402A, for the run's slot fact). -/
theorem Value.synLandedC2_write_m402A {E : Env} {root root' x u : Value} {W P : PathElems}
    {a : Lifetime} (hw : Write root W x root') (hm : Read root W u) (hW : ¬ W <+: P)
    (h : ¬ root.FoldedSpineAlong P ∨ root.InArlArbContent P ∨
      root.InsideFoldedHidingChainAlong E P a) :
    ¬ root'.FoldedSpineAlong P ∨ root'.InArlArbContent P ∨
      root'.InsideFoldedHidingChainAlong E P a := by
  rcases h with hns | harl | hfc
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hm)
      fun e Y he => hW ⟨e :: Y, he.symm⟩)
  · exact .inr (.inl (harl.write_tuD hw hW))
  · exact .inr (.inr (hfc.write_tuD hw hW))

/-! ### The binding-update transports -/

/-- **`Env.OuterNFSynIn_m360A` across the update of one binding by a write** (any frame): the
    subjects not below the write are the old ones; a subject below it (in the written node `x`),
    when the binding is a named one outside the current frame, is landed by `hx`. -/
theorem Env.OuterNFSynIn_m360A.update_m360A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hx : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' →
      ∀ Y a, x.LandSubjectAt Y a → a ∉ Γ.frozen →
      ¬ out.FoldedSpineAlong (W ++ Y) ∨ out.InArlArbContent (W ++ Y) ∨
        out.InsideFoldedHidingChainAlong E (W ++ Y) a) :
    Env.OuterNFSynIn_m360A Γ E (Ω.update i out) := by
  intro j x' r P a hj hb hs hf
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i out hget] at hb
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    by_cases hWP : W <+: P
    · obtain ⟨Y, rfl⟩ := hWP
      obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hs
      obtain ⟨w, hrw, hwn⟩ := Read.split hrn
      obtain rfl := Read.det hrw hw.readback
      exact hx hj x' rfl Y a (Value.LandSubjectAt.of_read_tuD hwn hn) hf
    · have hs₀ : root.LandSubjectAt P a :=
        Value.LandSubjectAt.write_tuD hs (Write.reverse_tuD hw hm) hWP
      exact Value.synLandedC2_write_m402A hw hm hWP (h j x' root P a hj hget hs₀ hf)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P a hj hb hs hf

/-- **`Env.OuterNFSynIn_m360A` across a write at a free slot** (the give-backs' arrivals). -/
theorem Env.OuterNFSynIn_m360A.slotWrite_m360A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hs : Ω.curFrame.bindings.length ≤ i → ∀ x', b = .named x' → root.SynFree_m360A W) :
    Env.OuterNFSynIn_m360A Γ E (Ω.update i out) := by
  refine h.update_m360A hget hm hw fun hi x' hx Y a _ _ => ?_
  rcases (hs hi x' hx).arrival_m360A hm hw Y with h1 | h2
  · exact .inl h1
  · exact .inr (.inl h2)

/-- **`Env.OuterNFSynIn_m360A` across a gated write**: the written node's subjects at its root are
    the old node's (`hat`), its deeper subjects are off its folded spines or in its activated
    content (`hbelow`). -/
theorem Env.OuterNFSynIn_m360A.writeGate_m360A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hbelow : ∀ e Y a, x.LandSubjectAt (e :: Y) a →
      ¬ x.FoldedSpineAlong (e :: Y) ∨ x.InArlArbContent (e :: Y))
    (hat : ∀ a, x.LandSubjectAt [] a → u.LandSubjectAt [] a) :
    Env.OuterNFSynIn_m360A Γ E (Ω.update i out) := by
  refine h.update_m360A hget hm hw fun hi x' hx Y a hl hf => ?_
  subst hx
  cases Y with
  | nil =>
      rw [List.append_nil]
      rcases h i x' root W a hi hget (Value.LandSubjectAt.of_read_tuD hm (hat a hl)) hf with
        hns | harl | hfc
      · exact .inl fun hs => hns ((Value.FoldedSpineAlong.write_at_iff_m360A hm hw).mp hs)
      · exact .inr (.inl (harl.write_at_m1w3 hw))
      · exact .inr (.inr (hfc.write_at_m1w3 hw))
  | cons e Y =>
      rcases hbelow e Y a hl with hns | harl
      · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2
      · obtain ⟨Q₀, R, v, hEq, hru, hv⟩ := harl
        exact .inr (.inl ⟨W ++ Q₀, R, v, by rw [hEq, List.append_assoc],
          hw.readback.append hru, hv⟩)

/-- **`Env.OuterNFSynIn_m360A` across the write of a leaf** (no folded spine leaves the written
    node, which is no landing subject). -/
theorem Env.OuterNFSynIn_m360A.leaf_m360A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out u x : Value} {W : PathElems}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : Read root W u) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ a, ¬ x.LandSubjectAt [] a) :
    Env.OuterNFSynIn_m360A Γ E (Ω.update i out) :=
  h.writeGate_m360A hget hm hw (fun e Y _ _ => .inl (hxS e Y)) fun a hl => absurd hl (hxL a)

/-- **`Env.OuterNFSynIn_m360A` across a same-shape rewrite of one binding** (any frame; the twin of
    `Env.OuterNFSyn_m349I.update_same_m354A` with the chain read in `E`). -/
theorem Env.OuterNFSynIn_m360A.update_same_m360A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x n : Value} {W : PathElems}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hL : ∀ a, x.HardLoanAt [] a → n.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → n.SoftNode a) :
    Env.OuterNFSynIn_m360A Γ E (Ω.update i out) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x' r P a hle hb hl hf
  rw [Env.curFrame_bindings_length_update] at hle
  rw [Env.bindings_update Ω i out hget] at hb
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self hlt] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hl₀ : root.LandSubjectAt P a := by
      rcases hl with h' | h'
      · obtain ⟨m, hrm, hm⟩ := h'.split_tuD
        obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
        rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
        · exact .inl (Value.HardLoanAt.of_read_tuD hrm' (hL a hm))
        · exact .inl (Value.HardLoanAt.of_read_tuD hrm' hm)
        · exact .inl (Value.HardLoanAt.of_read_tuD hrm' (hm.fwd_tuD hwZ hZ))
      · obtain ⟨m, hrm, hm⟩ := Value.softLoanAt_iff.mp h'
        obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
        refine .inr (Value.softLoanAt_iff.mpr ⟨m', hrm', ?_⟩)
        rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
        · exact hS a hm
        · exact hm
        · exact hm.fwd_tuD hwZ hZ
    rcases h j x' root P a hle hget hl₀ hf with hns | harl | hfc
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr (.inl (hArl P harl))
    · exact .inr (.inr (hfc.write_same_tuD hw hr hH))
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x' r P a hle hb hl hf

/-- `Env.OuterNFSynIn_m360A.update_same_m360A` when the new node is no landing subject. -/
theorem Env.OuterNFSynIn_m360A.update_sameNo_m360A {Γ : BC.LftCtx} {E Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x n : Value} {W : PathElems}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hno : ∀ a, ¬ x.LandSubjectAt [] a) : Env.OuterNFSynIn_m360A Γ E (Ω.update i out) :=
  h.update_same_m360A hget hw hr hH hH' hArl (fun a hl => absurd (.inl hl) (hno a))
    fun a hs => absurd (.inr (Value.softLoanAt_iff.mpr ⟨x, .base rfl rfl, hs⟩)) (hno a)

/-- `Env.OuterNFSynIn_m360A` across a step keeping every outer binding (the current frame's
    length too). -/
theorem Env.OuterNFSynIn_m360A.of_outFrames_m360A {Γ : BC.LftCtx} {E Ω Ω' : Env}
    (h : Env.OuterNFSynIn_m360A Γ E Ω) (hout : Ω'.outFrames.bindings = Ω.outFrames.bindings) :
    Env.OuterNFSynIn_m360A Γ E Ω' := by
  intro i x root P a hi hb hs hf
  have hi' : Ω.curFrame.bindings.length ≤
      i - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length := Nat.le_add_left _ _
  refine h _ x root P a hi' ?_ hs hf
  rw [Env.bindings_outer_m354A Ω hi', Nat.add_sub_cancel, ← hout, ← Env.bindings_outer_m354A Ω' hi]
  exact hb

/-- **`Env.OuterNFSynIn_m360A` across a pointwise binding relation keeping the frames**, whose
    related values carry the gated clause (`hR`). -/
theorem Env.OuterNFSynIn_m360A.of_forall₂_m360A {Γ Γ' : BC.LftCtx} {E E' Ω Ω' : Env}
    {R : Value → Value → Prop} (h : Env.OuterNFSynIn_m360A Γ E Ω)
    (hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hrel : List.Forall₂ (fun p p' : BC.Binder × Value => p.1 = p'.1 ∧ R p.2 p'.2)
      Ω.bindings Ω'.bindings)
    (hR : ∀ v v', R v v' →
      (∀ P a, v.LandSubjectAt P a → a ∉ Γ.frozen →
        ¬ v.FoldedSpineAlong P ∨ v.InArlArbContent P ∨ v.InsideFoldedHidingChainAlong E P a) →
      ∀ P a, v'.LandSubjectAt P a → a ∉ Γ'.frozen →
        ¬ v'.FoldedSpineAlong P ∨ v'.InArlArbContent P ∨ v'.InsideFoldedHidingChainAlong E' P a) :
    Env.OuterNFSynIn_m360A Γ' E' Ω' := by
  intro i x root P a hi hb hs hf
  obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hRv⟩ := List.Forall₂.exists_of_getElem?_right hrel hb
  simp only at hb₀
  subst hb₀
  exact hR v root hRv (fun P' a' hs' hf' => h i x v P' a' (hlen ▸ hi) hsrc hs' hf') P a hs hf

end BorrowCheck.LLBCA

end
