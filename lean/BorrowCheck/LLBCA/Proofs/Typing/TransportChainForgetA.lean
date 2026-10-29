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

end ChainTransportA

end BorrowCheck.LLBCA

end
