module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportChainForget
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetTuple
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct

@[expose] public section

/-!
# N3 with the funding kept apart from the binders

`ChainTransport` reads the budget of `chain_forget` both as the lifetimes the chain binds and as
the funding of the value's hidden lifetimes; it is FALSE at tuples (TransportChainForget.lean).
`ChainTransportA` keeps them apart: the value's hidden lifetimes are funded by `F`, the chain
binds lifetimes of `Z`, and forgettability is concluded at `F ⊎ Z`. This is the shape of every
use of N3 under a positional typing: HasType-Tail binds lifetimes of a budget added to the one
funding the value (`Y₁ ⊎ Y₂ ⊆ Y`), and at the roots (`F = hidden(v)`) the BC forgettability of
the type binds nothing (`Z = ∅`).

Proof-only. -/

namespace BorrowCheck.LLBCA

/-- The D-chain core of N3 for the value `v` with the funding `F` of its hidden lifetimes kept
    apart from the lifetimes `Z` the chain binds. Proof-only. -/
def ChainTransportA (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value) : Prop :=
  ∀ (μ : Option Lifetime) (Α : BC.LftSet) (F Z : Multiset Lifetime) (inside : Bool),
    HiddenBudget Γ μ Α (F + Z) → v.hiddenOf ≤ F → v.HiddenDistinct →
      chainForget D Δ (.ext Γ) μ Α Z inside v.toBC →
        Forgettable D Δ (.ext Γ) μ Α (F + Z) inside v

namespace HiddenBudget

variable {Γ : LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}

/-- The side conditions hold at a smaller budget. -/
theorem mono {Y Y' : Multiset Lifetime} (h : HiddenBudget Γ μ Α Y') (hY : Y ≤ Y') :
    HiddenBudget Γ μ Α Y :=
  ⟨fun γ hγ => h.1 γ (Multiset.mem_of_le hY hγ), h.2.1, h.2.2⟩

end HiddenBudget

namespace ChainTransportA

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- A one-budget transport is a transport with the funding kept apart: the chain's budget grows
    to `F ⊎ Z`. -/
theorem of_chainTransport {v : Value} (h : ChainTransport D Δ Γ v) : ChainTransportA D Δ Γ v :=
  fun μ Α F Z inside hb _ _ hc =>
    h μ Α (F + Z) inside hb (hc.mono_budget (Multiset.le_add_left _ _))

/-- **N3 at a tuple**: the components' chains bind parts `Z_i` of `Z` (`chainForget.tuple_inv_mu`),
    and each component is funded by its own hidden lifetimes, which add up to those of the tuple
    (hidden-distinctness), so that `⊎ (hidden(v_i) ⊎ Z_i) ⊆ F ⊎ Z`. -/
theorem tuple (hD : D.WellFormed) {vs : List Value}
    (hw : ∀ τ ∈ vs.map Value.toBC, τ.WellFormed D Δ.toBC)
    (ih : ∀ i (hi : i < vs.length), ChainTransportA D Δ Γ vs[i]) :
    ChainTransportA D Δ Γ (.tuple vs) := by
  intro μ Α F Z inside hb hF hdist h
  simp only [Value.toBC] at h
  have hbZ := hb.mono (Multiset.le_add_left Z F)
  obtain ⟨hlive, hΑZ, hnb⟩ := hbZ.side
  obtain ⟨Zs, hlenZ, hsumZ, hcomp⟩ := h.tuple_inv_mu hD hlive hΑZ hw hnb
  have hlenZ' : Zs.length = vs.length := by simpa using hlenZ
  have hsumH : (vs.map Value.hiddenOf).sum ≤ F := by
    rw [← hdist.hiddenOf_tuple]
    exact hF
  have hlenY : (List.zipWith (· + ·) (vs.map Value.hiddenOf) Zs).length = vs.length := by
    simp [hlenZ']
  have hget : ∀ i (hi : i < vs.length) (hiZ : i < Zs.length)
      (hiY : i < (List.zipWith (· + ·) (vs.map Value.hiddenOf) Zs).length),
      (List.zipWith (· + ·) (vs.map Value.hiddenOf) Zs)[i] = vs[i].hiddenOf + Zs[i] := by
    intro i hi hiZ hiY
    rw [List.getElem_zipWith, List.getElem_map]
  have hsumY : lftBudgetSum (List.zipWith (· + ·) (vs.map Value.hiddenOf) Zs) ≤ F + Z := by
    have heq : ∀ (l m : List (Multiset Lifetime)),
        l.length = m.length → (List.zipWith (· + ·) l m).sum = l.sum + m.sum := by
      intro l
      induction l with
      | nil =>
          intro m hm
          cases m with
          | nil => simp
          | cons => simp at hm
      | cons a l ihl =>
          intro m hm
          cases m with
          | nil => simp at hm
          | cons b m =>
              simp only [List.zipWith_cons_cons, List.sum_cons]
              rw [ihl m (by simpa using hm)]
              exact add_add_add_comm _ _ _ _
    unfold lftBudgetSum
    rw [heq _ _ (by simp [hlenZ'])]
    exact add_le_add hsumH hsumZ
  refine Forgettable.tupleY rfl hlenY hsumY ?_ ?_
  · intro i hi hi'
    have hiZ : i < Zs.length := by omega
    rw [hget i hi hiZ hi']
    exact Multiset.le_add_right _ _
  · intro i hi hi'
    have hiZ : i < Zs.length := by omega
    have hiτ : i < (vs.map Value.toBC).length := by simpa using hi
    rw [hget i hi hiZ hi']
    have hci := hcomp i hiτ hiZ
    rw [List.getElem_map] at hci
    have hHi : vs[i].hiddenOf ≤ F :=
      le_trans (by
        unfold lftBudgetSum at *
        have := lftBudgetSum_ge (Ys := vs.map Value.hiddenOf) (i := i) (by simpa using hi)
        simpa only [lftBudgetSum, List.getElem_map] using this) hsumH
    have hZi : Zs[i] ≤ Z := le_trans (lftBudgetSum_ge hiZ) hsumZ
    exact ih i hi μ Α vs[i].hiddenOf Zs[i] inside (hb.mono (add_le_add hHi hZi)) le_rfl
      (hdist.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))) hci

/-- The hidden lifetimes of a wrapper's child are among the wrapper's. -/
private theorem child_hidden_le {u c : Value} {F : Multiset Lifetime} (hle : c.hiddenOf ≤ u.hiddenOf)
    (hF : u.hiddenOf ≤ F) : c.hiddenOf ≤ F :=
  le_trans hle hF

theorem ghost {v : Value} (ηs : List Lifetime) (ih : ChainTransportA D Δ Γ v) :
    ChainTransportA D Δ Γ (.ghost v ηs) := by
  intro μ Α F Z inside hb hF hdist h
  simp only [Value.toBC] at h
  exact .ghost rfl (ih μ Α F Z inside hb (child_hidden_le (by
      simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
      exact Multiset.le_add_right _ _) hF)
    (hdist.read (.ghost rfl rfl (.base rfl rfl))) h)

theorem shrLoan_hidden {v : Value} (ℓ : LoanId) (α : Option Lifetime)
    (ih : ChainTransportA D Δ Γ v) : ChainTransportA D Δ Γ (.shrLoan false ℓ α v) := by
  intro μ Α F Z inside hb hF hdist h
  simp only [Value.toBC] at h
  refine .shrLoan rfl (fun h => absurd h Bool.false_ne_true) ?_
  rw [if_neg Bool.false_ne_true]
  exact ih μ Α F Z inside hb (child_hidden_le (by
      simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hF)
    (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) h

/-- A visible shared loan whose lifetime is not hidden. -/
theorem shrLoan_vis {v : Value} (ℓ : LoanId) {α : Option Lifetime}
    (hα : ∀ a, α = some a → a ∉ Γ.hidden) (ih : ChainTransportA D Δ Γ v) :
    ChainTransportA D Δ Γ (.shrLoan true ℓ α v) := by
  intro μ Α F Z inside hb hF hdist h
  simp only [Value.toBC] at h
  refine .shrLoan rfl (fun _ => ?_) ?_
  · cases inside with
    | true => exact Or.inl rfl
    | false => exact Or.inr h.shrLoan_side
  · rw [if_pos rfl]
    exact ih μ (insert α Α) F Z inside (hb.insert hα) (child_hidden_le (by
        simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hF)
      (hdist.read (.shrLoan rfl rfl (.base rfl rfl))) h.of_shrLoan_ext

theorem fakeMutLoan {v : Value} (α : Option Lifetime) (ih : ChainTransportA D Δ Γ v) :
    ChainTransportA D Δ Γ (.fakeMutLoan α v) := by
  intro μ Α F Z inside hb hF hdist h
  simp only [Value.toBC] at h
  refine .fakeMutLoan rfl ?_ (ih μ Α F Z inside hb (child_hidden_le (by
      simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hF)
    (hdist.read (.fakeMutLoan rfl rfl (.base rfl rfl))) h.of_mutLoan_ext)
  cases inside with
  | true => exact Or.inl rfl
  | false => exact Or.inr h.mutLoan_dead

/-- A box whose content's image is well formed. -/
theorem box (hD : D.WellFormed) {v : Value} (hw : v.toBC.WellFormed D Δ.toBC)
    (ih : ChainTransportA D Δ Γ v) : ChainTransportA D Δ Γ (.box v) := by
  intro μ Α F Z inside hb hF hdist h
  simp only [Value.toBC] at h
  obtain ⟨hlive, _, hnb⟩ := (hb.mono (Multiset.le_add_left Z F)).side
  exact .box rfl (ih μ Α F Z true hb (child_hidden_le (by
      simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hF)
    (hdist.read (.derefBox rfl rfl (.base rfl rfl))) (h.box_inv_mu hD hlive hw hnb))

/-- An if-then-else whose branches' images are well formed. -/
theorem ifThenElse (hD : D.WellFormed) (s : SymbolId) (b : Bool) {v : Value} (τ_i_0 τ : BC.Value)
    (hw : v.toBC.WellFormed D Δ.toBC) (hwτ : τ.WellFormed D Δ.toBC)
    (ih : ChainTransportA D Δ Γ v) : ChainTransportA D Δ Γ (.ifThenElse s b v τ_i_0 τ) := by
  intro μ Α F Z inside hb hF hdist h
  obtain ⟨hlive, hΑY, hnb⟩ := (hb.mono (Multiset.le_add_left Z F)).side
  have hF' : v.hiddenOf ≤ F :=
    child_hidden_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hF
  have hd := hdist.read (.ifThenElse rfl rfl (.base rfl rfl))
  cases b with
  | true =>
    simp only [Value.toBC, if_true] at h
    exact .ifThenElse rfl (ih μ Α F Z inside hb hF' hd (h.ite_inv_mu hD false hlive hΑY hw hnb))
      ((h.ite_inv_mu hD true hlive hΑY hwτ hnb).mono_budget (Multiset.le_add_left Z F))
  | false =>
    simp only [Value.toBC] at h
    exact .ifThenElse rfl (ih μ Α F Z inside hb hF' hd (h.ite_inv_mu hD true hlive hΑY hw hnb))
      ((h.ite_inv_mu hD false hlive hΑY hwτ hnb).mono_budget (Multiset.le_add_left Z F))

/-- **N3 at a mutable borrow** with the funding kept apart (`ChainTransport.mutBorrow`): the
    chain's binders `Z` are those of the kill chain and of the content's chain. -/
theorem mutBorrow (hD : D.WellFormed) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value} (ih : ChainTransportA D Δ Γ v_c)
    (hle : BC.LftLe (Γ : BC.LftCtx) α (some α₀)) (hα : ∀ a, α = some a → a ∉ Γ.hidden)
    (hw : (BC.Value.mutBorrow α τ_p v_c.toBC).WellFormed D Δ.toBC)
    {μ : Option Lifetime} {Α : BC.LftSet} {F Z : Multiset Lifetime} {inside : Bool}
    (hb : HiddenBudget Γ μ Α (F + Z))
    (habove : inside = true → ∀ x ∈ Z, BC.LftLe (Γ : BC.LftCtx) α (some x))
    (hF : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).hiddenOf ≤ F)
    (hdist : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).HiddenDistinct)
    (h : chainForget D Δ (.ext Γ) μ Α Z inside (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).toBC) :
    Forgettable D Δ (.ext Γ) μ Α (F + Z) inside (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) := by
  simp only [Value.toBC] at h
  have hbZ := hb.mono (Multiset.le_add_left Z F)
  have hkill := chainForget.mutBorrow_kill hD h hw (budget_hidden_kill hbZ.1 hα)
  have hnb : ∀ x ∈ Z, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) α :=
    fun x hx => LftCtx.not_le_of_hidden (hbZ.1 x hx) hα
  have hc : chainForget D Δ (.ext Γ) α (BC.LftSet.filterLe (Γ : BC.LftCtx) (some α₀) Α) Z true
      v_c.toBC := by
    cases inside with
    | true => exact chainForget.mutBorrow_content hD _ h hw (habove rfl) hnb
    | false =>
      refine chainForget.change_alpha_core (S := Z.toFinset)
        (chainForget.spine_content_out hD (.mutBorrow rfl) h hw hnb)
        (.of_kept fun γ hγ => Or.inr (BC.LftSet.filterLe_le Α hle hγ))
        (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
        (fun _ ha => Multiset.mem_toFinset.mpr ha)
  exact .mutBorrow rfl (Multiset.le_add_left Z F) (by simp [BC.ExtLftCtx.ext]) hkill
    (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
    (ih α _ F Z true (hb.filterLe hα (some α₀))
      (child_hidden_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hF)
      (hdist.read (.derefMutBorrow rfl rfl (.base rfl rfl))) hc)

/-- **N3 at a reserved loan** (`res = true`) with the funding kept apart
    (`ChainTransport.resLoan`). -/
theorem resLoan (hD : D.WellFormed) {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Value} {τs : List BC.Value} {vis : Bool} {v_c : Value}
    (ih : ChainTransportA D Δ Γ v_c)
    (hle : BC.LftLe (Γ : BC.LftCtx) α (some α₀)) (hα : ∀ a, α = some a → a ∉ Γ.hidden)
    (hw : (BC.Value.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs)).WellFormed D Δ.toBC)
    (hwf : (BC.Value.mutLoan β (latestFuture τ_f τs)).WellFormed D Δ.toBC)
    {μ : Option Lifetime} {Α : BC.LftSet} {F Z : Multiset Lifetime} {inside : Bool}
    (hb : HiddenBudget Γ μ Α (F + Z))
    (habove : inside = true → ∀ x ∈ Z, BC.LftLe (Γ : BC.LftCtx) α (some x))
    (hF : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).hiddenOf ≤ F)
    (hdist : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).HiddenDistinct)
    (h : chainForget D Δ (.ext Γ) μ Α Z inside
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC) :
    Forgettable D Δ (.ext Γ) μ Α (F + Z) inside
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) := by
  simp only [Value.toBC] at h
  have hbZ := hb.mono (Multiset.le_add_left Z F)
  obtain ⟨hlive, hΑY, hnbμ⟩ := hbZ.side
  have hkill := chainForget.resLoan_kill hD h hw (budget_hidden_kill hbZ.1 hα)
  have hnb : ∀ x ∈ Z, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) α :=
    fun x hx => LftCtx.not_le_of_hidden (hbZ.1 x hx) hα
  have hc : chainForget D Δ (.ext Γ) α (BC.LftSet.filterLe (Γ : BC.LftCtx) (some α₀) Α) Z true
      v_c.toBC := by
    cases inside with
    | true => exact chainForget.resLoan_content hD _ h hw (habove rfl) hnb
    | false =>
      refine chainForget.change_alpha_core (S := Z.toFinset)
        (chainForget.spine_content_out hD (.resLoanCore rfl) h hw hnb)
        (.of_kept fun γ hγ => Or.inr (BC.LftSet.filterLe_le Α hle hγ))
        (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
        (fun _ ha => Multiset.mem_toFinset.mpr ha)
  exact .resLoan rfl (Multiset.le_add_left Z F) (by simp [BC.ExtLftCtx.ext]) hkill
    (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
    (ih α _ F Z true (hb.filterLe hα (some α₀))
      (child_hidden_le (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hF)
      (hdist.read (.resLoan rfl rfl (.base rfl rfl))) hc)
    ((h.resLoan_future_mu hD hlive hΑY hwf hnbμ).mono_budget (Multiset.le_add_left Z F))

end ChainTransportA

end BorrowCheck.LLBCA

end
