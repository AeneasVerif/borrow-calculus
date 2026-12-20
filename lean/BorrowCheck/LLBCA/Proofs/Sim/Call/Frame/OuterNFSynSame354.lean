module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SubjA402

@[expose] public section

/-! # `outer_nf_syn` across a same-shape rewrite of one binding (round m354A)

Proof-only (`reports/bc3-wA-m354.md`). The syntactic twin of `Env.LoansLandedOuter.update_same_m98I` /
`Env.LoansLandedOuter.update_fwd_m224B`: a rewrite of one node of a binding (any frame) keeping its
walk head both ways (`Value.WalkHeadEqTuD`: children, folded-spine steps, folds' hidden lists): a
subject of the target is one of the source, its folded spine pulls back, its hiding-chain fold
carries over (round m402A: V1's form, no activated-content disjunct). Instances: NORM (a mutable borrow losing its view), RAISE (a folded value's header), the
layout restore.
-/

namespace BorrowCheck.LLBCA

/-- A same-shape rewrite keeps the landing subjects below the rewritten node. -/
theorem Value.LandSubjectAt.same_back_m402A {root out x n : Value} {W P : PathElems} {a : Lifetime}
    (hwr : Write out W n root) (hrx : Read out W x) (hc : ∀ e, n.childAt e = x.childAt e)
    (hL : ∀ a, x.HardLoanAt [] a → n.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → n.SoftNode a)
    (hl : out.LandSubjectAt P a) : root.LandSubjectAt P a := by
  rcases hl with h' | h'
  · obtain ⟨m, hrm, hm⟩ := h'.split_tuD
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hc hrm
    rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · exact .inl (Value.HardLoanAt.of_read_tuD hrm' (hL a hm))
    · exact .inl (Value.HardLoanAt.of_read_tuD hrm' hm)
    · exact .inl (Value.HardLoanAt.of_read_tuD hrm' (hm.fwd_tuD hwZ hZ))
  · obtain ⟨m, hrm, hm⟩ := Value.softLoanAt_iff.mp h'
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hc hrm
    refine .inr (Value.softLoanAt_iff.mpr ⟨m', hrm', ?_⟩)
    rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · exact hS a hm
    · exact hm
    · exact hm.fwd_tuD hwZ hZ

/-- A same-shape rewrite keeps the `RbNeAt` subjects below the rewritten node. -/
theorem Value.RbNeAt_m402A.same_back_m402A {root out x n : Value} {W P : PathElems} {a : Lifetime}
    (hwr : Write out W n root) (hrx : Read out W x) (hc : ∀ e, n.childAt e = x.childAt e)
    (hR : ∀ a, x.RbNeAt_m402A [] a → n.RbNeAt_m402A [] a)
    (hl : out.RbNeAt_m402A P a) : root.RbNeAt_m402A P a := by
  obtain ⟨m, hrm, hm⟩ := hl.split
  obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hc hrm
  rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
  · have h₂ := (hR a hm).append hrm'
    rwa [List.append_nil] at h₂
  · have h₂ := hm.append hrm'
    rwa [List.append_nil] at h₂
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := hm.nil_cases
    obtain ⟨u, -, hu, -, -⟩ := Write.split (π₀ := Z) (π₁ := []) (by rw [List.append_nil]; exact hwZ)
    exact absurd (Value.resBorrow_read_nil_m402A hu) hZ

/-- A same-shape rewrite keeps the `SubjA` subjects below the rewritten node (read back at the
    same path), given the rewritten node's own (`hL`, `hS`, `hR`). -/
theorem Value.SubjA_m402A.same_back_m402A {root out x n : Value} {W P : PathElems} {a : Lifetime}
    (hwr : Write out W n root) (hrx : Read out W x) (hc : ∀ e, n.childAt e = x.childAt e)
    (hL : ∀ a, x.HardLoanAt [] a → n.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → n.SoftNode a)
    (hR : ∀ a, x.RbNeAt_m402A [] a → n.RbNeAt_m402A [] a)
    (hl : out.SubjA_m402A P a) : root.SubjA_m402A P a := by
  rcases hl with h' | h'
  · exact .inl (Value.LandSubjectAt.same_back_m402A hwr hrx hc hL hS h')
  · exact .inr (Value.RbNeAt_m402A.same_back_m402A hwr hrx hc hR h')

/-- **`outer_nf_syn` across a same-shape rewrite of one binding** (any frame; round m402A: V1's
    form — the subjects include the reserved borrows with distinct lifetimes, `hR`). -/
theorem Env.OuterNFSyn_m349I.update_same_m354A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x n : Value} {W : PathElems}
    (h : Env.OuterNFSyn_m349I Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hL : ∀ a, x.HardLoanAt [] a → n.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → n.SoftNode a)
    (hR : ∀ a, x.RbNeAt_m402A [] a → n.RbNeAt_m402A [] a)
    (hfz : Env.frz Γ Ω ⊆ Env.frz Γ (Ω.update i out))
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a) :
    Env.OuterNFSyn_m349I Γ (Ω.update i out) := by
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
        (root.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) := by
      rcases hs with ⟨hl, hf⟩ | ⟨hrb, hf, hfrz⟩
      · exact .inl ⟨Value.LandSubjectAt.same_back_m402A hwr hrx hH'.1 hL hS hl, hf⟩
      · exact .inr ⟨Value.RbNeAt_m402A.same_back_m402A hwr hrx hH'.1 hR hrb, hf,
          fun h' => hfrz (hfz h')⟩
    rcases h j x' root P a hle hget hs₀ with hns | hfc
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr ((hfc.write_same_tuD hw hr hH).of_chain_m354A hC)
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    have hs₀ : (r.LandSubjectAt P a ∧ a ∉ Γ.frozen) ∨
        (r.RbNeAt_m402A P a ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω) := by
      rcases hs with ⟨hl, hf⟩ | ⟨hrb, hf, hfrz⟩
      · exact .inl ⟨hl, hf⟩
      · exact .inr ⟨hrb, hf, fun h' => hfrz (hfz h')⟩
    rcases h j x' r P a hle hb hs₀ with h1 | h3
    · exact .inl h1
    · exact .inr (h3.of_chain_m354A hC)

end BorrowCheck.LLBCA

end
