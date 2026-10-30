module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportChainForget
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetTuple
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenConeMono

@[expose] public section

/-!
# N3 with the funding kept apart from the binders

`ChainTransport` reads the budget of `chain_forget` both as the lifetimes the chain binds and as
the funding of the value's hidden lifetimes; it is FALSE at tuples (TransportChainForget.lean).
`ChainTransportW` keeps them apart: the value's hidden lifetimes are funded by `F`, the chain
binds lifetimes of `Z`, and forgettability is concluded at `F ⊎ Z`. This is the shape of every
use of N3 under a positional typing: HasType-Tail binds lifetimes of a budget added to the one
funding the value (`Y₁ ⊎ Y₂ ⊆ Y`), and at the roots (`F = hidden(v)`) the BC forgettability of
the type binds nothing (`Z = ∅`). The statement is indexed by the well-formedness of the value
(as `transportForgettableBackward_aux`), whose stored typings and forgettabilities the payload
cases read; the per-form lemmas are here, the global induction (`chainTransportW`, mutual with
`HasTypeY.forgetA`) in TransportHasTypeForget.lean.

Proof-only. -/

namespace BorrowCheck.LLBCA

/-- The side conditions of N3 read at every node of `v`: the current lifetime of every mutable
    borrow and of every reserved loan (`res = true`) is not hidden (the budget is then not below
    it), and the lifetime of every visible shared loan is not hidden (it enters the index).
    Proof-only. -/
def TransportSide (Γ : LftCtx) (v : Value) : Prop :=
  ∀ P w, Read v P w →
    (∀ ℓ α₀ α τ_p_0 τ_p v_c, w = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      ∀ a, α = some a → a ∉ Γ.hidden) ∧
    (∀ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs, w = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      ∀ a, α = some a → a ∉ Γ.hidden) ∧
    (∀ ℓ α v_c, w = .shrLoan true ℓ α v_c → ∀ a, α = some a → a ∉ Γ.hidden)

namespace TransportSide

variable {Γ : LftCtx} {v : Value}

theorem read {P : PathElems} {c : Value} (h : TransportSide Γ v) (hr : Read v P c) :
    TransportSide Γ c :=
  fun _ w hr' => h _ w (hr.append hr')

theorem here (h : TransportSide Γ v) :
    (∀ ℓ α₀ α τ_p_0 τ_p v_c, v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c →
      ∀ a, α = some a → a ∉ Γ.hidden) ∧
    (∀ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs, v = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      ∀ a, α = some a → a ∉ Γ.hidden) ∧
    (∀ ℓ α v_c, v = .shrLoan true ℓ α v_c → ∀ a, α = some a → a ∉ Γ.hidden) :=
  h [] v (.base rfl rfl)

end TransportSide

/-- The D-chain core of N3 for the value `v`, indexed by its well-formedness (as
    `transportForgettableBackward_aux`): `v` well formed at `Αw`, retargeted into the index `Α`
    with witnesses outside `S` (`AlphaRetargetHidden`; `S` covers the budgets and the hidden
    lifetimes of `v`), the funding `F` of the hidden lifetimes of `v` kept apart from the
    lifetimes `Z` the chain binds, and the forgettability concluded at `F ⊎ Z`. As in
    HasType-Exact, the lifetimes `own(v)` held by the root of `v` need no funding (forgettability
    does not descend into them). The side conditions (`HiddenBudgetB`, `TransportSide`, the hidden
    lifetimes of `v` hidden in `Γ`) concern the chain's budget and the lifetimes read in `v`.

    At a cyclic mutable borrow root, `own(CMB) = hidden(v_c)` is exempt from `F`, and
    Forgettable-CyclicMutableBorrow funds its content with `hidden(v_c)` on top of the node's
    budgets; the CMB case of `chainTransportW` still needs no hidden lifetime of the content and
    of `Z` below a lifetime of the index `Α_c` (`forgetA_cmbContent`, a TODO(exadt-w4) there).

    At a constructor application (`cons = true`), ExtForgettable-Cons-Exists may bind the
    existential lifetimes of the constructor to hidden lifetimes `γ⃗` of the budget and assume
    `μ^? ≤ γ⃗` in the fields; Forgettable-Adt binds them likewise (`ChainTransportW.consAdt`).
    Proof-only. -/
def ChainTransportW (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value) : Prop :=
  ∀ (μ : Option Lifetime) (Α Αw : BC.LftSet) (S : Finset Lifetime) (F Z : Multiset Lifetime)
    (inside allowDead : Bool),
    v.WellFormed D Δ Γ Αw allowDead → AlphaRetargetHidden Γ S Αw Α →
    (∀ a ∈ F + Z, a ∈ S) → (∀ a ∈ v.hiddenOf, a ∈ S) → (∀ a ∈ v.hiddenOf, a ∈ Γ.hidden) →
    HiddenBudgetB Γ μ Α Z → BelowNone Γ Α v.hiddenOf.toFinset → TransportSide Γ v →
    v.hiddenOf - (v.own : Multiset Lifetime) ≤ F → v.HiddenDistinct →
      chainForget D Δ (.ext Γ) μ Α Z inside v.toBC →
        Forgettable D Δ (.ext Γ) μ Α (F + Z) inside v

/-- In a weakening that gives no lifetime of `X` a new upper bound. -/
theorem BelowNone.of_cone {Γ Γ' : LftCtx} {Α : BC.LftSet} {X : Finset Lifetime}
    (h : BelowNone Γ Α X) (hc : ConeOn X Γ Γ') : BelowNone Γ' Α X :=
  fun x hx e he a ha hle => h x hx e he a ha (hc x hx _ hle)

/-- In an LLBCα context with the same hidden lifetimes that gives no budget lifetime a new upper
    bound. -/
theorem HiddenBudgetB.of_cone {Γ Γ' : LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} (h : HiddenBudgetB Γ μ Α Y) (hH : Γ'.hidden = Γ.hidden)
    (hc : ConeOn Y.toFinset Γ Γ') : HiddenBudgetB Γ' μ Α Y := by
  refine ⟨fun γ hγ => ?_, h.2.1.of_cone hc, fun a ha => ?_⟩
  · rw [hH]
    exact h.1 γ hγ
  · rw [hH]
    exact h.2.2 a ha

namespace HiddenBudget

variable {Γ : LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}

/-- The side conditions hold at a smaller budget. -/
theorem mono {Y Y' : Multiset Lifetime} (h : HiddenBudget Γ μ Α Y') (hY : Y ≤ Y') :
    HiddenBudget Γ μ Α Y :=
  ⟨fun γ hγ => h.1 γ (Multiset.mem_of_le hY hγ), h.2.1, h.2.2⟩

end HiddenBudget

namespace ChainTransportW

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- A one-budget transport is a transport with the funding kept apart, the budget growing from
    `Z` to `F ⊎ Z`. -/
theorem of_chainTransport {v : Value} (h : ChainTransport D Δ Γ v) : ChainTransportW D Δ Γ v :=
  fun μ Α _ _ _ Z inside _ _ _ _ _ _ hb _ _ _ _ hc =>
    (h μ Α Z inside hb hc).mono_budget (Multiset.le_add_left _ _)

/-- The cover of a wrapper's hidden lifetimes covers its child's. -/
private theorem child_cover {u c : Value} {S : Finset Lifetime} (hle : c.hiddenOf ≤ u.hiddenOf)
    (hS : ∀ a ∈ u.hiddenOf, a ∈ S) : ∀ a ∈ c.hiddenOf, a ∈ S :=
  fun a ha => hS a (Multiset.mem_of_le hle ha)

/-- No hidden lifetime of a child is below the index when none of its parent's is. -/
private theorem child_below {Γ : LftCtx} {Α : BC.LftSet} {u c : Value}
    (hle : c.hiddenOf ≤ u.hiddenOf) (h : BelowNone Γ Α u.hiddenOf.toFinset) :
    BelowNone Γ Α c.hiddenOf.toFinset :=
  h.mono fun _ hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx))

/-- **N3 at a tuple**: the components' chains bind parts `Z_i` of `Z` (`chainForget.tuple_inv_mu`),
    and each component is funded by its own hidden lifetimes, which add up to those of the tuple
    (hidden-distinctness), so that `⊎ (hidden(v_i) ⊎ Z_i) ⊆ F ⊎ Z`. -/
theorem tuple (hD : D.WellFormed) {vs : List Value}
    (ih : ∀ i (hi : i < vs.length), ChainTransportW D Δ Γ vs[i]) :
    ChainTransportW D Δ Γ (.tuple vs) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
  have hw : ∀ τ ∈ vs.map Value.toBC, τ.WellFormed D Δ.toBC := by
    have hw := Value.WellFormed.toBC_wf hD hwf
    simpa only [Value.toBC, BC.Value.WellFormed.tuple_iff] using hw
  simp only [Value.toBC] at h
  simp only [Value.own, Multiset.coe_nil, tsub_zero] at hF
  obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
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
    have hZi : Zs[i] ≤ Z := le_trans (lftBudgetSum_ge hiZ) hsumZ
    have hHi : vs[i].hiddenOf ≤ (Value.tuple vs).hiddenOf := by
      rw [hdist.hiddenOf_tuple]
      have := lftBudgetSum_ge (Ys := vs.map Value.hiddenOf) (i := i) (by simpa using hi)
      simpa [lftBudgetSum] using this
    have hr : Read (.tuple vs) [.field i] vs[i] :=
      .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
    refine ih i hi μ Α Αw S vs[i].hiddenOf Zs[i] inside allowDead
      (Values.WellFormed.get hwf i hi) hret (fun a ha => ?_) (child_cover hHi hH) (child_cover hHi hHH)
      (hb.mono hZi) (child_below hHi hBv) (hside.read hr) (Multiset.sub_le_self _ _)
      (hdist.read hr) hci
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact hH a (Multiset.mem_of_le hHi ha)
    · exact hS a (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_le hZi ha)))

/-- The funding of a wrapper (holding no lifetime itself) funds its child. -/
private theorem child_hidden_le {u c : Value} {F : Multiset Lifetime} (hle : c.hiddenOf ≤ u.hiddenOf)
    (hown : u.own = []) (hF : u.hiddenOf - (u.own : Multiset Lifetime) ≤ F) :
    c.hiddenOf - (c.own : Multiset Lifetime) ≤ F := by
  rw [hown, Multiset.coe_nil, tsub_zero] at hF
  exact le_trans (Multiset.sub_le_self _ _) (le_trans hle hF)

theorem ghost {v : Value} (ηs : List Lifetime) (ih : ChainTransportW D Δ Γ v) :
    ChainTransportW D Δ Γ (.ghost v ηs) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
  simp only [Value.toBC] at h
  have hle : v.hiddenOf ≤ (Value.ghost v ηs).hiddenOf := by
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
    exact Multiset.le_add_right _ _
  have hF' : v.hiddenOf - (v.own : Multiset Lifetime) ≤ F := by
    refine le_trans (Multiset.sub_le_self _ _) (le_trans ?_ hF)
    refine Multiset.le_iff_count.mpr fun γ => ?_
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own, Multiset.count_sub,
      Multiset.count_add]
    omega
  have hr : Read (.ghost v ηs) [.loan] v := .ghost rfl rfl (.base rfl rfl)
  exact .ghost rfl (ih μ Α Αw S F Z inside allowDead hwf hret hS (child_cover hle hH) (child_cover hle hHH) hb
    (child_below hle hBv) (hside.read hr) hF' (hdist.read hr) h)

theorem shrLoan_hidden {v : Value} (ℓ : LoanId) (α : Option Lifetime)
    (ih : ChainTransportW D Δ Γ v) : ChainTransportW D Δ Γ (.shrLoan false ℓ α v) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
  simp only [Value.toBC] at h
  have hle : v.hiddenOf ≤ (Value.shrLoan false ℓ α v).hiddenOf := by
    simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  have hr : Read (.shrLoan false ℓ α v) [.loan] v := .shrLoan rfl rfl (.base rfl rfl)
  refine .shrLoan rfl (fun h => absurd h Bool.false_ne_true) ?_
  rw [if_neg Bool.false_ne_true]
  exact ih μ Α Αw S F Z inside allowDead hwf.2 hret hS (child_cover hle hH) (child_cover hle hHH) hb
    (child_below hle hBv) (hside.read hr) (child_hidden_le hle rfl hF) (hdist.read hr) h

/-- A visible shared loan (its lifetime is not hidden, `TransportSide`). -/
theorem shrLoan_vis {v : Value} (ℓ : LoanId) {α : Option Lifetime}
    (ih : ChainTransportW D Δ Γ v) : ChainTransportW D Δ Γ (.shrLoan true ℓ α v) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
  simp only [Value.toBC] at h
  have hα := hside.here.2.2 ℓ α v rfl
  have hle : v.hiddenOf ≤ (Value.shrLoan true ℓ α v).hiddenOf := by
    simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  have hr : Read (.shrLoan true ℓ α v) [.loan] v := .shrLoan rfl rfl (.base rfl rfl)
  refine .shrLoan rfl (fun _ => ?_) ?_
  · cases inside with
    | true => exact Or.inl rfl
    | false => exact Or.inr h.shrLoan_side
  · rw [if_pos rfl]
    exact ih μ (insert α Α) (insert α Αw) S F Z inside allowDead hwf.2 (hret.insert α) hS
      (child_cover hle hH) (child_cover hle hHH) (hb.insert hα)
      (child_below hle ((hBv.insert (fun x hx => hHH x (Multiset.mem_toFinset.mp hx))) hα))
      (hside.read hr) (child_hidden_le hle rfl hF)
      (hdist.read hr) h.of_shrLoan_ext

theorem fakeMutLoan {v : Value} (α : Option Lifetime) (ih : ChainTransportW D Δ Γ v) :
    ChainTransportW D Δ Γ (.fakeMutLoan α v) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
  simp only [Value.toBC] at h
  have hle : v.hiddenOf ≤ (Value.fakeMutLoan α v).hiddenOf := by
    simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  have hr : Read (.fakeMutLoan α v) [.loan] v := .fakeMutLoan rfl rfl (.base rfl rfl)
  refine .fakeMutLoan rfl ?_ (ih μ Α Αw S F Z inside allowDead hwf hret hS (child_cover hle hH) (child_cover hle hHH)
    hb (child_below hle hBv) (hside.read hr) (child_hidden_le hle rfl hF) (hdist.read hr)
    h.of_mutLoan_ext)
  cases inside with
  | true => exact Or.inl rfl
  | false => exact Or.inr h.mutLoan_dead

theorem box (hD : D.WellFormed) {v : Value} (ih : ChainTransportW D Δ Γ v) :
    ChainTransportW D Δ Γ (.box v) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
  simp only [Value.toBC] at h
  obtain ⟨hlive, _, hnb⟩ := hb.side
  have hle : v.hiddenOf ≤ (Value.box v).hiddenOf := by
    simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  have hr : Read (.box v) [.deref] v := .derefBox rfl rfl (.base rfl rfl)
  have hw : v.toBC.WellFormed D Δ.toBC := Value.WellFormed.toBC_wf (v := v) hD hwf
  exact .box rfl (ih μ Α Αw S F Z true allowDead hwf hret hS (child_cover hle hH) (child_cover hle hHH) hb
    (child_below hle hBv) (hside.read hr) (child_hidden_le hle rfl hF) (hdist.read hr)
    (h.box_inv_mu hD hlive hw hnb))

theorem ifThenElse (hD : D.WellFormed) (s : SymbolId) (b : Bool) {v : Value} (τ_i_0 τ : BC.Value)
    (ih : ChainTransportW D Δ Γ v) : ChainTransportW D Δ Γ (.ifThenElse s b v τ_i_0 τ) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
  obtain ⟨hlive, hΑY, hnb⟩ := hb.side
  have hle : v.hiddenOf ≤ (Value.ifThenElse s b v τ_i_0 τ).hiddenOf := by
    simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  have hr : Read (.ifThenElse s b v τ_i_0 τ) [.ifThenElse] v := .ifThenElse rfl rfl (.base rfl rfl)
  have hw : v.toBC.WellFormed D Δ.toBC := Value.WellFormed.toBC_wf hD hwf.1
  have hwτ : τ.WellFormed D Δ.toBC := hwf.2.1
  have ih' := ih μ Α Αw S F Z inside allowDead hwf.1 hret hS (child_cover hle hH) (child_cover hle hHH) hb
    (child_below hle hBv) (hside.read hr) (child_hidden_le hle rfl hF) (hdist.read hr)
  cases b with
  | true =>
    simp only [Value.toBC, if_true] at h
    exact .ifThenElse rfl (ih' (h.ite_inv_mu hD false hlive hΑY hw hnb))
      ((h.ite_inv_mu hD true hlive hΑY hwτ hnb).mono_budget (Multiset.le_add_left Z F))
  | false =>
    simp only [Value.toBC] at h
    exact .ifThenElse rfl (ih' (h.ite_inv_mu hD true hlive hΑY hw hnb))
      ((h.ite_inv_mu hD false hlive hΑY hwτ hnb).mono_budget (Multiset.le_add_left Z F))

/-- **N3 at a mutable borrow** with the funding kept apart (`ChainTransport.mutBorrow`): the
    chain's binders `Z` are those of the kill chain and of the content's chain. -/
theorem mutBorrow (hD : D.WellFormed) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value} (ih : ChainTransportW D Δ Γ v_c) :
    ChainTransportW D Δ Γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
  have hw : (BC.Value.mutBorrow α τ_p v_c.toBC).WellFormed D Δ.toBC := by
    simpa only [Value.toBC] using Value.WellFormed.toBC_wf hD hwf
  have hle : BC.LftLe (Γ : BC.LftCtx) α (some α₀) := hwf.1
  have hα := hside.here.1 ℓ α₀ α τ_p_0 τ_p v_c rfl
  simp only [Value.toBC] at h
  have hkill := chainForget.mutBorrow_kill hD h hw (budget_hidden_kill hb.1 hα)
  have hnb : ∀ x ∈ Z, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) α :=
    fun x hx => LftCtx.not_le_of_hidden (hb.1 x hx) hα
  have hc : chainForget D Δ (.ext Γ) α (BC.LftSet.filterLe (Γ : BC.LftCtx) (some α₀) Α) Z true
      v_c.toBC :=
    chainForget.mutBorrow_content hD _ (fun _ hγ => BC.LftSet.filterLe_le Α hle hγ) h hw hnb
  have hlec : v_c.hiddenOf ≤ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).hiddenOf := by
    simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  have hr : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) [.deref] v_c :=
    .derefMutBorrow rfl rfl (.base rfl rfl)
  exact .mutBorrow rfl (Multiset.le_add_left Z F) (by simp [BC.ExtLftCtx.ext]) hkill
    (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
    (ih α _ _ S F Z true allowDead hwf.2.2.2.1 (hret.filterLe (some α₀)) hS
      (child_cover hlec hH) (child_cover hlec hHH) (hb.filterLe hα (some α₀))
      (child_below hlec (hBv.filterLe (some α₀))) (hside.read hr)
      (child_hidden_le hlec rfl hF) (hdist.read hr) hc)

/-- **N3 at a reserved loan** (`res = true`) with the funding kept apart
    (`ChainTransport.resLoan`). -/
theorem resLoan (hD : D.WellFormed) {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Value} {τs : List BC.Value} {vis : Bool} {v_c : Value}
    (ih : ChainTransportW D Δ Γ v_c) :
    ChainTransportW D Δ Γ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
  have hw : (BC.Value.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs)).WellFormed D Δ.toBC := by
    simpa only [Value.toBC] using Value.WellFormed.toBC_wf hD hwf
  have hwf' : (BC.Value.mutLoan β (latestFuture τ_f τs)).WellFormed D Δ.toBC := by
    obtain ⟨-, -, -, -, hτf, -, hβ⟩ := BC.Value.WellFormed.resLoan_iff.mp hw
    exact BC.Value.WellFormed.mutLoan_iff.mpr ⟨hτf, hβ⟩
  have hle : BC.LftLe (Γ : BC.LftCtx) α (some α₀) := hwf.1
  have hα := hside.here.2.1 ℓ α₀ α τ_p v_c vis β₀ β τ_f τs rfl
  simp only [Value.toBC] at h
  obtain ⟨hlive, hΑY, hnbμ⟩ := hb.side
  have hkill := chainForget.resLoan_kill hD h hw (budget_hidden_kill hb.1 hα)
  have hnb : ∀ x ∈ Z, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) α :=
    fun x hx => LftCtx.not_le_of_hidden (hb.1 x hx) hα
  have hc : chainForget D Δ (.ext Γ) α (BC.LftSet.filterLe (Γ : BC.LftCtx) (some α₀) Α) Z true
      v_c.toBC :=
    chainForget.resLoan_content hD _ (fun _ hγ => BC.LftSet.filterLe_le Α hle hγ) h hw hnb
  have hlec : v_c.hiddenOf ≤ (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).hiddenOf := by
    simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  have hr : Read (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) [.loan] v_c :=
    .resLoan rfl rfl (.base rfl rfl)
  exact .resLoan rfl (Multiset.le_add_left Z F) (by simp [BC.ExtLftCtx.ext]) hkill
    (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
    (ih α _ _ S F Z true allowDead hwf.2.2.2.1 (hret.filterLe (some α₀)) hS
      (child_cover hlec hH) (child_cover hlec hHH) (hb.filterLe hα (some α₀))
      (child_below hlec (hBv.filterLe (some α₀))) (hside.read hr)
      (child_hidden_le hlec rfl hF) (hdist.read hr) hc)
    ((h.resLoan_future_mu hD hlive hΑY hwf' hnbμ).mono_budget (Multiset.le_add_left Z F))

end ChainTransportW

end BorrowCheck.LLBCA

end
