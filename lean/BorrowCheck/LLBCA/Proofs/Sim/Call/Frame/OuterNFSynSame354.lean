module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354

@[expose] public section

/-! # `outer_nf_syn` across a same-shape rewrite of one binding (round m354A)

Proof-only (`reports/bc3-wA-m354.md`). The syntactic twin of `Env.LoansLandedOuter.update_same_m98I` /
`Env.LoansLandedOuter.update_fwd_m224B`: a rewrite of one node of a binding (any frame) keeping its
walk head both ways (`Value.WalkHeadEqTuD`: children, folded-spine steps, folds' hidden lists) and
carrying activated content forward (`hArl`; from `Value.AnchorHeadEqTuD` by
`Value.InArlArbContent.write_same_tuD`, or from `Value.HeadFwd_m224B`): a subject of the target is
one of the source, its folded spine pulls back, its activated content and hiding-chain fold carry
over. Instances: NORM (a mutable borrow losing its view), RAISE (a folded value's header), the
layout restore.
-/

namespace BorrowCheck.LLBCA

/-- **`outer_nf_syn` across a same-shape rewrite of one binding** (any frame). -/
theorem Env.OuterNFSyn_m349I.update_same_m354A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root out x n : Value} {W : PathElems}
    (h : Env.OuterNFSyn_m349I Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hH' : Value.WalkHeadEqTuD x n)
    (hArl : ∀ S, root.InArlArbContent S → out.InArlArbContent S)
    (hL : ∀ a, x.HardLoanAt [] a → n.HardLoanAt [] a) (hS : ∀ a, x.SoftNode a → n.SoftNode a)
    (hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i out) a) :
    Env.OuterNFSyn_m349I Γ (Ω.update i out) := by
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
    · exact .inr (.inr ((hfc.write_same_tuD hw hr hH).of_chain_m354A hC))
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hb
    rcases h j x' r P a hle hb hl hf with h1 | h2 | h3
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr (h3.of_chain_m354A hC))

end BorrowCheck.LLBCA

end
