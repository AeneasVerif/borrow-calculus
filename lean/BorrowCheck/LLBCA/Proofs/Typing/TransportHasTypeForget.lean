module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportChainForgetA

@[expose] public section

/-!
# N3 under a positional typing

A value `v` typed at `τ` by the positional typing (budget `Y`), and a `chain_forget` of `τ`
binding lifetimes of `Z`, give the LLBCα forgettability of `v` at `Y ⊎ Z`
(`HasTypeY.forgetA`). The induction follows the typing derivation: HasType-Tail prefixes its
chain (binding lifetimes of its own part of the budget) to the `chain_forget`, the structural
rules decompose the `chain_forget` of the type (`chainForget.tuple_inv_mu`, …), and the leaves
(HasType-Exact) are the D-chain core with the funding kept apart (`ChainTransportA`). This is
the shape of N3 at the payloads stored with a typing (cyclic mutable borrow, activated
reserved borrow / loan, fields of folded ADTs), where the BC forgettability of the type binds
nothing (`Z = ∅`).

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- A chain in a context binding nothing holds in `ext` of its lifetime context: removing the
    consumed lifetimes only relaxes the guards. -/
theorem Chain.toExt {Γe : BC.ExtLftCtx} {Γ : BC.LftCtx} {Y : LftMultiset} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} (h : Chain D Δ Γe Y Α m a b)
    (hc : Γe.ctx = Γ) (hx : Γe.exists = ∅) : Chain D Δ (.ext Γ) Y Α m a b := by
  obtain ⟨Γ₀, X₀, C₀⟩ := Γe
  simp only at hc hx
  subst hc hx
  refine h.map (fun _ => le_rfl) (fun X _ _ _ hab => ?_)
  simp only [BC.ExtLftCtx.withExists, BC.ExtLftCtx.ext] at hab ⊢
  exact BC.ExtSubtype.drop_consumed (Finset.empty_subset _) hab

/-- Prefixing a chain to a `chain_forget` in `ext(Γ)`: the budgets add up. -/
theorem chainForget.prepend {Γ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y₂ Z : Multiset Lifetime} {inside : Bool} {τ τ' : BC.Value}
    (hc : Chain D Δ (.ext Γ) Y₂ Α .regular τ τ')
    (h : chainForget D Δ (.ext Γ) μ Α Z inside τ') :
    chainForget D Δ (.ext Γ) μ Α (Y₂ + Z) inside τ := by
  obtain ⟨Y₁, X, τ'', hY, _, hch, hf⟩ := h
  refine ⟨Y₂ + Y₁, X, τ'', ?_, by simp [BC.ExtLftCtx.ext], ?_, hf⟩
  · rw [add_assoc]
    exact add_le_add le_rfl hY
  · refine Chain.append hc hch (fun γ => ?_)
    simp only [LftMultiset.count_ofMultiset, Multiset.count_add]
    exact le_rfl

private theorem sum_zipWith_add : ∀ (l m : List (Multiset Lifetime)), l.length = m.length →
    (List.zipWith (· + ·) l m).sum = l.sum + m.sum
  | [], [], _ => by simp
  | a :: l, b :: m, h => by
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [sum_zipWith_add l m (by simpa using h)]
      exact add_add_add_comm _ _ _ _
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A hidden budget for a chain prefixed by a typing chain binding hidden lifetimes. -/
private theorem HiddenBudget.add_hidden {Γ : LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y Z : Multiset Lifetime} (hY : ∀ γ ∈ Y, γ ∈ Γ.hidden) (hb : HiddenBudget Γ μ Α Z) :
    HiddenBudget Γ μ Α (Y + Z) := by
  refine ⟨fun γ hγ => ?_, hb.2.1, hb.2.2⟩
  rcases Multiset.mem_add.mp hγ with hγ | hγ
  case inl => exact hY γ hγ
  case inr => exact hb.1 γ hγ

/-- **N3 under a positional typing** (`ChainTransportA` at the leaves): a value typed at `τ` with
    budget `Y` and a `chain_forget` of `τ` binding lifetimes of `Z` give the forgettability of the
    value at `Y ⊎ Z`. The typing is in a context binding nothing over the lifetime context `Γ`
    (its consumed lifetimes only restrict its chains). -/
theorem HasTypeY.forgetA (hD : D.WellFormed) {Γ : LftCtx} {Γe : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value} (h : HasTypeY D Δ Γe Α Y U v τ) :
    Γe.ctx = (Γ : BC.LftCtx) → Γe.exists = ∅ →
    (∀ w : Value, sizeOf w ≤ sizeOf v → ChainTransportA D Δ Γ w) →
    v.toBC.WellFormed D Δ.toBC →
    ∀ (μ : Option Lifetime) (Z : Multiset Lifetime) (inside : Bool),
      HiddenBudget Γ μ Α Z → (∀ γ ∈ Y, γ ∈ Γ.hidden) → v.HiddenDistinct →
      chainForget D Δ (.ext Γ) μ Α Z inside τ →
      Forgettable D Δ (.ext Γ) μ Α (Y + Z) inside v := by
  induction h with
  | exact htgt hfund _ =>
    intro _ _ hA _ μ Z inside hb _ hdist hc
    subst htgt
    exact hA _ le_rfl μ _ _ Z inside hb hfund hdist hc
  | @tail Γe Α Y U Y₁ U₁ Y₂ v τ τ' hty hch hY _ _ _ _ ih =>
    intro hctx hx hA hw μ Z inside hb hYH hdist hc
    have hY₂ : ∀ γ ∈ Y₂, γ ∈ Γ.hidden := fun γ hγ =>
      hYH γ (Multiset.mem_of_le (le_trans (Multiset.le_add_left _ _) hY) hγ)
    have hY₁ : ∀ γ ∈ Y₁, γ ∈ Γ.hidden := fun γ hγ =>
      hYH γ (Multiset.mem_of_le (le_trans (Multiset.le_add_right _ _) hY) hγ)
    have hc' := chainForget.prepend (hch.toExt hctx hx) hc
    have hf := ih hctx hx hA hw μ (Y₂ + Z) inside (HiddenBudget.add_hidden hY₂ hb) hY₁ hdist hc'
    refine hf.mono_budget ?_
    rw [← add_assoc]
    exact add_le_add hY le_rfl
  | @tuple Γe Α Y U source target vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs
      hall ih =>
    intro hctx hx hA hw μ Z inside hb hYH hdist hc
    subst hsrc htgt
    simp only [Value.toBC, BC.Value.WellFormed.tuple_iff] at hw
    have hwv : ∀ i (hi : i < vs.length), vs[i].toBC.WellFormed D Δ.toBC := fun i hi =>
      hw _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
    have hwτ : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC := by
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      have hiv : i < vs.length := by omega
      exact ((hall i hiv hi (by omega) (by omega)).toChain (by simpa [BC.ExtLftCtx.withConsumed]
        using hx)).wf_fwd hD (hwv i hiv)
    obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
    obtain ⟨Zs, hlenZ, hsumZ, hcomp⟩ := hc.tuple_inv_mu hD hlive hΑZ hwτ hnb
    have hlenYZ : (List.zipWith (· + ·) Ys Zs).length = vs.length := by
      simp [hlenY, hlenZ, hlen]
    have hget : ∀ i (hiY : i < Ys.length) (hiZ : i < Zs.length)
        (hi : i < (List.zipWith (· + ·) Ys Zs).length),
        (List.zipWith (· + ·) Ys Zs)[i] = Ys[i] + Zs[i] :=
      fun i _ _ _ => List.getElem_zipWith ..
    have hsum' : lftBudgetSum (List.zipWith (· + ·) Ys Zs) ≤ Y + Z := by
      unfold lftBudgetSum at hsum hsumZ ⊢
      rw [sum_zipWith_add Ys Zs (by omega)]
      exact add_le_add hsum hsumZ
    refine Forgettable.tupleY rfl hlenYZ hsum' ?_ ?_
    · intro i hi hi'
      have hiY : i < Ys.length := by omega
      have hiZ : i < Zs.length := by omega
      rw [hget i hiY hiZ hi']
      exact le_trans (hfund i hi hiY) (Multiset.le_add_right _ _)
    · intro i hi hi'
      have hiY : i < Ys.length := by omega
      have hiZ : i < Zs.length := by omega
      have hiU : i < Us.length := by omega
      have hiτ : i < τs.length := by omega
      rw [hget i hiY hiZ hi']
      have hZi : Zs[i] ≤ Z := le_trans (lftBudgetSum_ge hiZ) hsumZ
      have hYi : Ys[i] ≤ Y := le_trans (lftBudgetSum_ge hiY) hsum
      exact ih i hi hiτ hiY hiU (by simpa [BC.ExtLftCtx.withConsumed] using hctx)
        (by simpa [BC.ExtLftCtx.withConsumed] using hx)
        (fun w hw' => hA w (le_trans hw' (le_of_lt (by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.tuple.sizeOf_spec]
          omega))))
        (hwv i hi) μ Zs[i] inside (hb.mono hZi)
        (fun γ hγ => hYH γ (Multiset.mem_of_le hYi hγ))
        (hdist.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
        (hcomp i hiτ hiZ)
  | cons =>
    intros
    -- TODO(exadt-w3): HasType-Cons: the constructor head decomposition of `chain_forget`
    -- (the chain may fold the constructor, binding its existentials; the folded ADT is then
    -- forgotten by ExtForgettable-Adt, whose field types must be shown forgettable), then
    -- Forgettable-Adt (`cons = true`) with the fields' budgets `Ys_k ⊎ Z_k`.
    sorry
  | mutBorrow =>
    intros
    -- TODO(exadt-w3): HasType-MutableBorrow: from the `chain_forget` of `&β mut τ'_p τ'_c`, the
    -- kill chain (`chainForget.mutBorrow_kill`, in `kill(Γ, β)` for the type's lifetime `β ≤ α`)
    -- composed with the content typing and the promise step `τ'_p ≤ τ_p`, and the content's
    -- `chain_forget` (`spine_content` / `spine_content_out`) for `ih`; needs the kill chain in
    -- `kill(Γ, α)` for the value's lifetime `α`, the forgettability at `μ^? = α` from the one at
    -- `β`, and at `inside = true` every lifetime of `Z` above `β`.
    sorry
  | resLoan =>
    intros
    -- TODO(exadt-w3): HasType-ReservedLoan: as HasType-MutableBorrow, with the future part
    -- (`chainForget.resLoan_future_mu`) composed with the stored future step.
    sorry
  | shrLoanHidden hsrc _ ih =>
    intro hctx hx hA hw μ Z inside hb hYH hdist hc
    subst hsrc
    refine .shrLoan rfl (fun h => absurd h Bool.false_ne_true) ?_
    rw [if_neg Bool.false_ne_true]
    exact ih hctx hx (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.shrLoan.sizeOf_spec]; omega)))
      (by simpa only [Value.toBC] using hw) μ Z inside hb hYH
      (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) hc
  | ghost hsrc _ ih =>
    intro hctx hx hA hw μ Z inside hb hYH hdist hc
    subst hsrc
    exact .ghost rfl (ih hctx hx (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.ghost.sizeOf_spec]; omega)))
      (by simpa only [Value.toBC] using hw) μ Z inside hb hYH
      (hdist.read (.ghost rfl rfl (.base rfl rfl))) hc)
  | box hsrc htgt hty ih =>
    intro hctx hx hA hw μ Z inside hb hYH hdist hc
    subst hsrc htgt
    simp only [Value.toBC, BC.Value.WellFormed.box_iff] at hw
    obtain ⟨hlive, _, hnb⟩ := hb.side
    have hwτ := (hty.toChain hx).wf_fwd hD hw
    exact .box rfl (ih hctx hx (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.box.sizeOf_spec]; omega))) hw μ Z true
      hb hYH (hdist.read (.derefBox rfl rfl (.base rfl rfl))) (hc.box_inv_mu hD hlive hwτ hnb))
  | bot =>
    intros
    -- TODO(exadt-w3): HasType-Bot: the stored forgettability (at `μ^? = ∅`, outside a borrow,
    -- in the typing's context) at `μ^?`, `inside` and in `ext(Γ)` (consumed lifetimes dropped):
    -- the `∅ → μ^?` change strengthens the contexts `Γ ∪ {μ^? ≤ η⃗}` of Forgettable-Adt.
    sorry
  | ifThenElseTrue hsrc htgt hYv _ _ _ _ hty ih =>
    intro hctx hx hA hw μ Z inside hb hYH hdist hc
    subst hsrc htgt
    simp only [Value.toBC, if_true, BC.Value.WellFormed.ifThenElse_iff] at hw
    obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
    have hwτ' := (hty.toChain hx).wf_fwd hD hw.2.1
    have hf := ih hctx hx (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.ifThenElse.sizeOf_spec]; omega))) hw.2.1 μ Z inside hb
      (fun γ hγ => hYH γ (Multiset.mem_of_le hYv hγ))
      (hdist.read (.ifThenElse rfl rfl (.base rfl rfl))) (hc.ite_inv_mu hD false hlive hΑZ hwτ' hnb)
    exact .ifThenElse rfl (hf.mono_budget (add_le_add hYv le_rfl))
      ((hc.ite_inv_mu hD true hlive hΑZ hw.2.2 hnb).mono_budget (Multiset.le_add_left _ _))
  | ifThenElseFalse hsrc htgt hYv _ _ _ _ hty ih =>
    intro hctx hx hA hw μ Z inside hb hYH hdist hc
    subst hsrc htgt
    simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.WellFormed.ifThenElse_iff] at hw
    obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
    have hwτ' := (hty.toChain hx).wf_fwd hD hw.2.2
    have hf := ih hctx hx (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.ifThenElse.sizeOf_spec]; omega))) hw.2.2 μ Z inside hb
      (fun γ hγ => hYH γ (Multiset.mem_of_le hYv hγ))
      (hdist.read (.ifThenElse rfl rfl (.base rfl rfl))) (hc.ite_inv_mu hD true hlive hΑZ hwτ' hnb)
    exact .ifThenElse rfl (hf.mono_budget (add_le_add hYv le_rfl))
      ((hc.ite_inv_mu hD false hlive hΑZ hw.2.1 hnb).mono_budget (Multiset.le_add_left _ _))

end BorrowCheck.LLBCA

end
