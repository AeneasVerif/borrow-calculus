module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.OperandFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeldLanded
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LoansLandedAnon

/-! # The old landing kits along the call-argument path (round m106I)

Plan item C of `reports/bc3-wC-m79.md`: at a call, the caller's current frame becomes an outer frame
of the callee, so the call entry needs the caller's **old** landing clauses (`Env.LoansLanded`,
`Env.PromiseLandedInv`, current frame included) at the state after the argument operands. The
realization pass establishes them before the statement (`Env.SimInvariant.callRealize_m106I`);
this file transports them, as an explicit hypothesis → conclusion carry (no bridge), through one
operand evaluation, with their held clauses (`Env.HeldLoansLanded`, `Env.HeldPromiseLanded`) for
the values pushed meanwhile:

* `Env.OldKits_m106I` — the four old clauses at `held` over `Ω`;
* the primitive steps: move (`opMove_sim_held2_of_namespace`'s carry), copy and literals
  (`Env.OldKits_m106I.pushPlain_m106I`), packing (`…packTuple_m106I`, `…packCons_m106I`);
* `Call.operand_choices_framed_kit_m106I` — the framed, pinned primitive choices of
  `Call.operand_choices_framed_pinned_of_namespace` carrying the kits too (held-indexed
  realization, `OperandRealizationWithNamespaceH`);
* `Call.operand_sim_held_framed_kit_m106I` — `Call.operand_sim_held_framed_pinned_of_namespace`
  with the carry. -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m106I): **the old landing kits** at `held` over `Ω` — today's (pre-m90I)
    `loans_landed`, `held_loans_landed`, `promise_landed`, `held_promise_landed`. Not an invariant:
    carried along the call-argument path from the realized state (plan item C). -/
def Env.OldKits_m106I (D : BC.DeclCtx) (Γ : BC.LftCtx) (held : List Value) (Ω : Env) : Prop :=
  Env.SimKitP3 D Γ held Ω ∧ Env.SimKitPL D Γ held Ω

/-- At no held value, the old kits are the two named clauses. -/
theorem Env.OldKits_m106I.of_named {Γ : BC.LftCtx} {Ω : Env} (hL : Env.LoansLanded D Γ Ω)
    (hP : Env.PromiseLandedInv D Γ Ω) : Env.OldKits_m106I D Γ [] Ω :=
  ⟨⟨hL, Env.HeldLoansLanded.nil D Ω⟩, ⟨hP, Env.HeldPromiseLanded.nil D Ω⟩⟩

theorem Env.consAnon_cancel_m106I {v : Value} {Ω₁ Ω₂ : Env}
    (h : Env.consAnon v Ω₁ = Env.consAnon v Ω₂) : Ω₁ = Ω₂ := by
  obtain ⟨e₁⟩ := Ω₁
  obtain ⟨e₂⟩ := Ω₂
  simp only [Env.consAnon, Env.mk.injEq, List.cons.injEq, true_and] at h
  rw [h]

/-- Pushing the same held values is injective in the environment below them. -/
theorem Env.consAnonList_cancel_m106I :
    ∀ {held : List Value} {Ω₁ Ω₂ : Env},
      Env.consAnonList held Ω₁ = Env.consAnonList held Ω₂ → Ω₁ = Ω₂
  | [], _, _, h => h
  | _ :: _, _, _, h => Env.consAnonList_cancel_m106I (Env.consAnon_cancel_m106I h)

/-- **The old kits after pushing a plain held value** (a copy or a literal: no hidden lifetime,
    no landing subject, no mutable borrow). -/
theorem Env.OldKits_m106I.pushPlain_m106I {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {u : Value} (h : Env.OldKits_m106I D Γ held Ω) (hu : u.hidden = [])
    (hL : ∀ P a, ¬ u.LandSubjectAt P a)
    (hmb : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read u S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.OldKits_m106I D Γ (u :: held) Ω :=
  ⟨⟨h.1.loansLanded.pushPlain_m98I hu, h.1.heldLoansLanded.push_noHidden hL hu⟩,
    h.2.pushPlain hu hmb⟩

/-- **The old kits after packing the stacked fields into a tuple** (hidden lifetimes and anchor
    pairs kept, `Env.LoansLanded.heldShift_m11`, `Env.HeldLoansLanded.pack`, `Env.SimKitPL.pack`). -/
theorem Env.OldKits_m106I.packTuple_m106I {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {vals : List Value} (h : Env.OldKits_m106I D Γ (vals.reverse ++ held) Ω) :
    Env.OldKits_m106I D Γ (.tuple vals :: held) Ω := by
  have hp := Env.hidden_consAnon_stack_perm (Ω := Env.consAnonList held Ω)
    (w := .tuple vals) (vs := vals) rfl
  rw [← consAnonList_append] at hp
  have hH : ∀ a, a ∈ (Env.consAnonList (.tuple vals :: held) Ω).hidden ↔
      a ∈ (Env.consAnonList (vals.reverse ++ held) Ω).hidden := fun _ => hp.mem_iff
  have hA : ∀ q, q ∈ (Env.consAnonList (.tuple vals :: held) Ω).anchors ↔
      q ∈ (Env.consAnonList (vals.reverse ++ held) Ω).anchors := fun q => by
    simp only [Env.anchors_consAnonList, List.flatMap_cons, Value.anchorList_tuple,
      List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_reverse]
  obtain ⟨hout, hnil⟩ := Value.tuple_packStep (vs := vals)
  exact ⟨⟨h.1.loansLanded.heldShift_m11 hH hA,
      h.1.heldLoansLanded.pack hH (fun q hq => (hA q).mpr hq) hout hnil⟩,
    h.2.pack hH hA hout fun _ _ _ _ _ _ he => Value.noConfusion he⟩

/-- **The old kits after packing the stacked fields into a constructed ADT.** -/
theorem Env.OldKits_m106I.packCons_m106I {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    {vals : List Value} {T : String} {n : Nat} {τargs : List BC.Ty}
    (h : Env.OldKits_m106I D Γ (vals.reverse ++ held) Ω) :
    Env.OldKits_m106I D Γ (.adt T n true none τargs vals [] none false :: held) Ω := by
  have hp := Env.hidden_consAnon_stack_perm (Ω := Env.consAnonList held Ω)
    (w := .adt T n true none τargs vals [] none false) (vs := vals)
    (by simp only [Value.hidden, List.nil_append])
  rw [← consAnonList_append] at hp
  have hH : ∀ a, a ∈ (Env.consAnonList (.adt T n true none τargs vals [] none false :: held)
      Ω).hidden ↔ a ∈ (Env.consAnonList (vals.reverse ++ held) Ω).hidden := fun _ => hp.mem_iff
  have hA : ∀ q, q ∈ (Env.consAnonList (.adt T n true none τargs vals [] none false :: held)
      Ω).anchors ↔ q ∈ (Env.consAnonList (vals.reverse ++ held) Ω).anchors := fun q => by
    simp only [Env.anchors_consAnonList, List.flatMap_cons, Value.anchorList_cons,
      List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_reverse]
  obtain ⟨hout, hnil⟩ := Value.adt_packStep (T := T) (n := n) (c₀ := true) (αs := none)
    (τs := τargs) (vs := vals) (ηs := []) (ζ := none) (φ := false)
  exact ⟨⟨h.1.loansLanded.heldShift_m11 hH hA,
      h.1.heldLoansLanded.pack hH (fun q hq => (hA q).mpr hq) hout hnil⟩,
    h.2.pack hH hA hout fun _ _ _ _ _ _ he => Value.noConfusion he⟩

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- **The framed, pinned primitive choices with the old kits** (round m106I, plan item C): the
    witnesses of `operand_choices_framed_pinned_of_namespace`, whose held-indexed property also
    carries `K → Env.OldKits_m106I` (`K` the kits at the start of the operand). -/
theorem operand_choices_framed_kit_m106I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {ν : SymbolicId → SymbolicId} (saved : Env) (N : Nat) (K : Prop)
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀) :
    OperandRealizationWithNamespaceH D Δ Γ ν (fun held Ω =>
      (((Env.consAnonList held Ω).outFrames = saved ∧
        ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
        Env.AnonPinnedAbove Γ N (Env.consAnonList held Ω) ∧
        Env.AnonPinned2Above Γ N (Env.consAnonList held Ω)) ∧
      (K → Env.OldKits_m106I D Γ held Ω)) := by
  have hpin := (operand_choices_framed_pinned_of_namespace saved N hinj hf hcs hty).toH_m106I
  constructor
  · intro held Ω p τ π Ω_r' hinv hQ hacc hm hw
    obtain ⟨Ω', v, he, hi, hb, ht, hstep, hstep2, hcarry⟩ :=
      opMove_sim_held2_of_namespace hinj hinv hacc hm hw
    have hout : Ω'.outFrames = Ω.outFrames := by
      simpa only [outFrames_consAnonList] using
        move_operand_outFrames hinv.core.wellFormedAndLive.toWellFormed hinv.closedCycles he
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hQ.1.1.1))
    exact ⟨Ω', v, he, hi, hb, ht,
      ⟨⟨hframes, move_operand_var_frozen hQ.1.1.2 he⟩, hstep _ hQ.1.2.1, hstep2 _ hQ.1.2.2⟩,
      fun hK => hcarry (hQ.2 hK)⟩
  · intro held Ω p τ τ' π hinv hQ hacc hc
    obtain ⟨v, he, hi, ht, hv⟩ :=
      opCopy_sim_held_framed_of_namespace hinj hf hcs hty hinv hQ.1.1.2 hacc hc
    have hkit : K → Env.OldKits_m106I D Γ (v :: held) Ω := fun hK => by
      cases he with
      | copy hop hp hcopy henv =>
          exact (hQ.2 hK).pushPlain_m106I hcopy.hidden_nil hcopy.not_hardLoanAt
            fun _ _ _ _ _ _ _ hr => hcopy.noMutOrCyclicBorrow hr rfl
      | move hop | lit hop | literalValue hop | tuple hop | cons hop => cases hop
    exact ⟨Ω, v, he, hi, rfl, ht, ⟨⟨hQ.1.1.1, hv⟩,
      opCopy_anonPinnedStep_of_namespace hinj he hinv.hiddenWf hacc hc ht _ hQ.1.2.1,
      EvalOp.copy_anonPinned2Step he _ hQ.1.2.2⟩, hkit⟩
  · intro held Ω lv hinv hQ
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLit_sim_held_framed_of_namespace (lv := lv) ν hinv hQ.1.1.2
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hQ.1.1.1))
    have hkit : K → Env.OldKits_m106I D Γ (v :: held) Ω' := fun hK => by
      cases he with
      | lit hop hval henv =>
          subst hval
          obtain rfl := Env.consAnonList_cancel_m106I henv
          exact (hQ.2 hK).pushPlain_m106I rfl Value.lit_not_hardLoanAt
            (Read.no_mutBorrow_of_leaf
              (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
              (fun _ _ _ _ _ _ h => by cases h))
      | literalValue hop hval henv =>
          subst hval
          obtain rfl := Env.consAnonList_cancel_m106I henv
          exact (hQ.2 hK).pushPlain_m106I rfl Value.lit_not_hardLoanAt
            (Read.no_mutBorrow_of_leaf
              (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
              (fun _ _ _ _ _ _ h => by cases h))
      | move hop | copy hop | tuple hop | cons hop => cases hop
    exact ⟨Ω', v, he, hi, hb, ht, ⟨⟨hframes, hv⟩, EvalOp.lit_anonPinnedStep he _ hQ.1.2.1,
      EvalOp.lit_anonPinned2Step he _ hQ.1.2.2⟩, hkit⟩
  · intro held Ω lv hinv hQ
    obtain ⟨Ω', v, he, hi, hb, ht, hout, hv⟩ :=
      opLiteralValue_sim_held_framed_of_namespace (lv := lv) ν hinv hQ.1.1.2
    have hframes := (outFrames_consAnonList (v :: held) Ω').trans
      (hout.trans ((outFrames_consAnonList held Ω).symm.trans hQ.1.1.1))
    have hkit : K → Env.OldKits_m106I D Γ (v :: held) Ω' := fun hK => by
      cases he with
      | lit hop hval henv =>
          subst hval
          obtain rfl := Env.consAnonList_cancel_m106I henv
          exact (hQ.2 hK).pushPlain_m106I rfl Value.lit_not_hardLoanAt
            (Read.no_mutBorrow_of_leaf
              (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
              (fun _ _ _ _ _ _ h => by cases h))
      | literalValue hop hval henv =>
          subst hval
          obtain rfl := Env.consAnonList_cancel_m106I henv
          exact (hQ.2 hK).pushPlain_m106I rfl Value.lit_not_hardLoanAt
            (Read.no_mutBorrow_of_leaf
              (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
              (fun _ _ _ _ _ _ h => by cases h))
      | move hop | copy hop | tuple hop | cons hop => cases hop
    exact ⟨Ω', v, he, hi, hb, ht, ⟨⟨hframes, hv⟩, EvalOp.lit_anonPinnedStep he _ hQ.1.2.1,
      EvalOp.lit_anonPinned2Step he _ hQ.1.2.2⟩, hkit⟩
  · intro held Ω vals hQ
    exact ⟨hpin.tuple hQ.1, fun hK => (hQ.2 hK).packTuple_m106I⟩
  · intro held Ω vals T n τargs hQ
    exact ⟨hpin.cons hQ.1, fun hK => (hQ.2 hK).packCons_m106I⟩

/-- **`operand_sim_held_framed_pinned_of_namespace` with the old kits carried** (round m106I,
    plan item C): the old landing kits at the operand's source give them at its target. -/
theorem operand_sim_held_framed_kit_m106I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {held : List Value} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {op : BC.Operand} {τ : BC.Ty} {Ω_r' : BC.Env}
    (hinj : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hbc : BC.EvalOp D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (operandWithSymbolicIds ν op) τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hp : Env.HeldPinned Γ held Ω) (hp2 : Env.HeldPinned2 Γ held Ω) :
    ∃ Ω' v,
      EvalOp D Δ Γ (Env.consAnonList held Ω) op v (Env.consAnonList held Ω') ∧
      Env.SimInvariant D Δ Γ (v :: held) Ω' ∧
      Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
      Ω'.outFrames = Ω.outFrames ∧
      (∀ b ∈ (Env.consAnonList (v :: held) Ω').bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      Env.HeldPinned Γ (v :: held) Ω' ∧ Env.HeldPinned2 Γ (v :: held) Ω' ∧
      (Env.OldKits_m106I D Γ held Ω → Env.OldKits_m106I D Γ (v :: held) Ω') := by
  rw [operandWithSymbolicIds_eq_self] at hbc
  obtain ⟨Ω', v, he, hi, hb, ht, ⟨⟨hout, hv⟩, hP⟩, hK⟩ :=
    operand_sim_held_realization_of_namespaceH_m106I
      (operand_choices_framed_kit_m106I Ω.outFrames Ω.bindings.length
        (Env.OldKits_m106I D Γ held Ω) hinj hf hcs hty)
      hbc hinv rfl ⟨⟨⟨outFrames_consAnonList held Ω, hvars⟩,
        Env.AnonPinnedAbove.of_heldPinned hp, Env.AnonPinned2Above.of_heldPinned2 hp2⟩, id⟩
  have hlen : Ω'.bindings.length = Ω.bindings.length := by
    have h := EvalOp.bindings_length he
    simp only [Env.bindings_consAnonList, List.length_append] at h
    omega
  rw [← hlen] at hP
  exact ⟨Ω', v, he, hi, hb, ht,
    (outFrames_consAnonList (v :: held) Ω').symm.trans hout, hv, hP.1.heldPinned,
    hP.2.heldPinned2, hK⟩

end BorrowCheck.LLBCA.Call

end
