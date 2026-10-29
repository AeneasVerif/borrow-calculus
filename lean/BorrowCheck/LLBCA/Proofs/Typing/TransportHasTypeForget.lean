module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportChainForgetA
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableInside
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetCons

@[expose] public section

/-!
# N3 under a positional typing

A value `v` typed at `τ` by the positional typing (budget `Y`), and a `chain_forget` of `τ`
binding lifetimes of `Z`, give the LLBCα forgettability of `v` at `Y ⊎ Z`
(`HasTypeY.forgetA`). The induction follows the typing derivation: HasType-Tail prefixes its
chain (binding lifetimes of its own part of the budget) to the `chain_forget`, the structural
rules decompose the `chain_forget` of the type (`chainForget.tuple_inv_mu`, …), and the leaves
(HasType-Exact) are the D-chain core with the funding kept apart (`ChainTransportW`). This is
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

/-- **Changing `μ₀` into a longer `μ^?`** in `chain_forget` when no lifetime of the budget is below
    `μ^?` (`BC.ExtForgettable.le_mu`). -/
theorem chainForget.le_mu (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {μ₀ μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τ : BC.Value}
    (hw : τ.WellFormed D Δ.toBC) (hle : BC.LftLe Γ₀ μ₀ μ)
    (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) μ)
    (h : chainForget D Δ (.ext Γ₀) μ₀ Α Y inside τ) :
    chainForget D Δ (.ext Γ₀) μ Α Y inside τ := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  refine ⟨Y₁, X, τ', hY, hc, hch,
    BC.ExtForgettable.le_mu hD (hch.wf_fwd hD hw) (fun _ _ => Finset.notMem_empty _) ?_ hle hf⟩
  intro x hx
  simp only [BC.ExtLftCtx.withExists, BC.ExtLftCtx.ext, Finset.empty_union] at hx ⊢
  exact hnb x (Multiset.mem_of_le hY (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx))))

/-- **Lifting a kill chain** from `kill(ext(Γ₀), β^?)` into `kill(ext(Γ₀), β₀)` for `β^? ≤ β₀`,
    when the chain binds no live lifetime below `β₀` (`ExtSubtype.lift_kill`). -/
theorem Chain.lift_kill (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {β β₀ : Option Lifetime}
    {Y : LftMultiset} {a b : BC.Value}
    (h : Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill β) Y ∅ .regular a b)
    (hw : a.WellFormed D Δ.toBC) (hβ : BC.LftLe Γ₀ β β₀)
    (hY : ∀ x, 0 < Y.count x → BC.LftLe Γ₀ (some x) β₀ → BC.LftDead Γ₀ (some x)) :
    Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill β₀) Y ∅ .regular a b := by
  rw [BC.ExtLftCtx.kill_ext] at h ⊢
  refine h.mapInv (fun c => c.WellFormed D Δ.toBC) id hw (fun _ => le_rfl) ?_
  intro X hX c c' hc hcc'
  rw [Chain.ext_ctx] at hcc' ⊢
  have hc' : c'.WellFormed D Δ.toBC := hcc'.wf_fwd hD hc
  exact ⟨hc', ExtSubtype.lift_kill hD hβ (fun x hx => hY x (hX x hx))
    (fun y hy => absurd hy (Finset.notMem_empty _)) hc hc' hcc'⟩

/-- A step in the sealed context over `Γ₀` at `∅` is a step in `kill(ext(Γ₀), α^?)`. -/
theorem ExtSubtype.seal_to_kill (hD : D.WellFormed) {Γe : BC.ExtLftCtx} {Γ₀ : BC.LftCtx}
    {α : Option Lifetime} {a b : BC.Value} (hctx : Γe.ctx = Γ₀)
    (hwa : a.WellFormed D Δ.toBC) (hwb : b.WellFormed D Δ.toBC)
    (h : BC.ExtSubtype D Δ.toBC Γe.seal ∅ .regular a b) :
    BC.ExtSubtype D Δ.toBC ((BC.ExtLftCtx.ext Γ₀).kill α) ∅ .regular a b := by
  rw [BC.ExtLftCtx.kill_ext]
  refine BC.ExtSubtype.mono_gen.1 h hD hwa hwb _ ∅ .regular
    ⟨?_, ?_, Finset.empty_subset _, ?_, fun _ hx' => ?_⟩ (Or.inr fun γ hγ => ?_)
    (fun y hy => absurd hy (Finset.notMem_empty _)) (BC.ExtSubtypeMode.Relax.refl _)
    (BC.ExtSubtypeMode.ModeOk.regular _)
  · simp only [BC.ExtLftCtx.seal, BC.ExtLftCtx.ext, hctx]
    exact BC.Ctx.Le.kill_self Γ₀ α
  · simp [BC.ExtLftCtx.seal, BC.ExtLftCtx.ext]
  · simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]
  · simp [BC.ExtLftCtx.seal] at hx'
  · simp [BC.ExtLftCtx.seal] at hγ

/-- Retargeting the index of a chain in `ext(Γ)` whose binders are covered by `S`
    (`chainForgetAt.change_alpha_core`). -/
theorem Chain.change_alpha_core {Γ : BC.LftCtx} {Y : Multiset Lifetime} {Α Α' : BC.LftSet}
    {m : BC.ExtSubtypeMode} {a b : BC.Value} {S : Finset Lifetime}
    (h : Chain D Δ (.ext Γ) Y Α m a b) (hΑ : AlphaRetargetHidden Γ S Α Α')
    (hY : ∀ a ∈ Y, a ∈ S) : Chain D Δ (.ext Γ) Y Α' m a b := by
  refine h.map (fun _ => le_rfl) (fun X' hX' a b hab => ?_)
  refine hab.retarget_alpha (fun β hβ => ?_)
  rcases hΑ β hβ with hd | hm | ⟨γ, hγ, hγS, hle⟩
  case inl => exact Or.inl hd
  case inr.inl => exact Or.inr (Or.inl hm)
  case inr.inr =>
    refine Or.inr (Or.inr ⟨γ, hγ, fun x hx hfx => ?_, hle⟩)
    simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, BC.ExtLftCtx.ext,
      Finset.empty_union, Finset.union_empty] at hfx
    exact hγS x hx (hY x (hX'.mem_ofMultiset hfx))

/-- The field context `Γ₀ ∪ {μ^? ≤ η⃗}` of Forgettable-Adt gives no lifetime of `E` a new upper
    bound when no lifetime of `E` is below `μ^?` in `Γ₀` and `η⃗ ⊆ E`. -/
theorem ExtConeLe.ext_extend_leEach {E : Finset Lifetime} {Γ₀ : BC.LftCtx}
    {μ : Option Lifetime} {ηs : List Lifetime}
    (hμ : ∀ x ∈ E, ¬ BC.LftLe Γ₀ (some x) μ) (hηs : ∀ η ∈ ηs, η ∈ E) :
    ExtConeLe E (.ext Γ₀) (.ext (Γ₀.extend [] (BC.LftOptConstraint.leEach μ ηs))) := by
  have hμE : MuChange E (.ext Γ₀) none μ := Or.inr ⟨.deadLe .empty, hμ⟩
  have hE := (MuChange.extendC
    (⟨rfl, rfl, rfl, BC.Ctx.Le.refl _, fun _ _ _ hδ => hδ⟩ : ExtConeLe E (.ext Γ₀) (.ext Γ₀))
    hμE hηs).1
  simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend_ext,
    BC.LftCtx.extend_nil_leEach_none] at hE
  exact hE

/-- **N3 at a constructor application** (`cons = true`): the fields' chains bind parts `Z_k` of
    `Z` (`chainForget.cons_inv_mu`), each field is funded by its own hidden lifetimes, which add up
    to those of the value but its hidden list `η⃗ = own(v)` (hidden-distinctness), and the fields
    are moved into the field context `Γ ∪ {μ^? ≤ η⃗}` of Forgettable-Adt, which gives no hidden
    lifetime a new upper bound (`μ^?` is not hidden). -/
theorem ChainTransportW.consAdt (hD : D.WellFormed) {Γ : LftCtx} {T : String} {n : Nat}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} (ih : ∀ i (hi : i < vs.length), ChainTransportW D Δ Γ vs[i]) :
    ChainTransportW D Δ Γ (.adt T n true αs? τs vs ηs) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hside hF hdist h
  have hwc := Value.WellFormed.toBC_wf hD hwf
  simp only [Value.toBC] at h hwc
  have hwτ : ∀ τ ∈ vs.map Value.toBC, τ.WellFormed D Δ.toBC :=
    (BC.Value.WellFormed.cons_iff.mp hwc).2.2
  obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
  obtain ⟨Zs, hlenZ, hsumZ, hcomp⟩ := h.cons_inv_mu hD hwc hlive hΑZ hwτ hnb
  have hlenZ' : Zs.length = vs.length := by simpa using hlenZ
  have hsumH : (vs.map Value.hiddenOf).sum ≤ F := by
    simp only [Value.own] at hF
    rw [hdist.hiddenOf_adt, add_tsub_cancel_left] at hF
    exact hF
  obtain ⟨⟨T_d, hd, hshape, _, hlenτ, hn, _, hfl⟩, hwvs, _⟩ := hwf
  have hlenvs : vs.length = (T_d.ctor n).fields.length := by
    have := (hfl _ rfl).1
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using this
  have hlenY : (List.zipWith (· + ·) (vs.map Value.hiddenOf) Zs).length = vs.length := by
    simp [hlenZ']
  have hget : ∀ i (hi : i < vs.length) (hiZ : i < Zs.length)
      (hiY : i < (List.zipWith (· + ·) (vs.map Value.hiddenOf) Zs).length),
      (List.zipWith (· + ·) (vs.map Value.hiddenOf) Zs)[i] = vs[i].hiddenOf + Zs[i] := by
    intro i hi hiZ hiY
    rw [List.getElem_zipWith, List.getElem_map]
  have hsumY : lftBudgetSum (List.zipWith (· + ·) (vs.map Value.hiddenOf) Zs) ≤ F + Z := by
    unfold lftBudgetSum
    rw [sum_zipWith_add _ _ (by simp [hlenZ'])]
    exact add_le_add hsumH hsumZ
  let E : Finset Lifetime := ((Value.adt T n true αs? τs vs ηs).hiddenOf + Z).toFinset
  have hEH : ∀ x ∈ E, x ∈ Γ.hidden := by
    intro x hx
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx) with hx | hx
    case inl => exact hHH x hx
    case inr => exact hb.1 x hx
  have hμE : ∀ x ∈ E, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ :=
    fun x hx => LftCtx.not_le_of_hidden (hEH x hx) hb.2.2
  have hηE : ∀ η ∈ ηs, η ∈ E := fun η hη => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr
    (Or.inl (by
      simp only [Value.hiddenOf, Value.hiddenAdt, Multiset.mem_add, Finset.mem_val,
        Finset.mem_union, List.mem_toFinset]
      exact Or.inl (Or.inr hη))))
  have hR := ExtConeLe.ext_extend_leEach (Γ₀ := (Γ : BC.LftCtx)) hμE hηE
  refine Forgettable.adtY rfl hd hshape hlenτ.symm hn hlenvs (fun h => absurd h (by simp)) rfl
    hlenY (fun _ => ⟨hsumY, fun i hi hi' => ?_⟩) (fun h => absurd h (by simp))
    (fun i hi hi' => ?_)
  · have hiZ : i < Zs.length := by omega
    rw [hget i hi hiZ hi']
    exact Multiset.le_add_right _ _
  · have hiZ : i < Zs.length := by omega
    have hiτ : i < (vs.map Value.toBC).length := by simpa using hi
    rw [hget i hi hiZ hi']
    have hci := hcomp i hiτ hiZ
    rw [List.getElem_map] at hci
    have hZi : Zs[i] ≤ Z := le_trans (lftBudgetSum_ge hiZ) hsumZ
    have hr : Read (.adt T n true αs? τs vs ηs) [.field i] vs[i] :=
      .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
    have hHi : ∀ E' : Finset Lifetime, (∀ x ∈ (Value.adt T n true αs? τs vs ηs).hiddenOf,
        x ∈ E') → ∀ x ∈ vs[i].hiddenOf, x ∈ E' := fun E' hE' =>
      Value.hiddenOf_child_sub (u := .adt T n true αs? τs vs ηs) (e := .field i)
        (List.getElem?_eq_getElem hi) hE'
    have hf := ih i hi μ Α Αw S vs[i].hiddenOf Zs[i] inside allowDead
      (Values.WellFormed.get hwvs i hi) hret (fun a ha => by
        rcases Multiset.mem_add.mp ha with ha | ha
        case inl => exact hHi S hH a ha
        case inr => exact hS a (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_le hZi ha))))
      (hHi S hH) (fun a ha => hHH a (by
        have := hHi ((Value.adt T n true αs? τs vs ηs).hiddenOf.toFinset)
          (fun x hx => Multiset.mem_toFinset.mpr hx) a ha
        exact Multiset.mem_toFinset.mp this))
      (hb.mono hZi) (hside.read hr) (Multiset.sub_le_self _ _) (hdist.read hr) hci
    have hf' := Forgettable.mono_cone hD hf hR (LLBCA.LftSet.Retarget.refl' _)
      (fun a ha => by
        rcases Multiset.mem_add.mp ha with ha | ha
        case inl =>
          exact hHi E (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hx)))
            a ha
        case inr =>
          exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr
            (Or.inr (Multiset.mem_of_le hZi ha))))
      (hHi E (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hx))))
      ⟨_, _, _, Values.WellFormed.get hwvs i hi⟩
    have heq : (((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
        (BC.LftOptConstraint.leEach μ ηs)).withConsumed
        (if true = true then ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
          (BC.LftOptConstraint.leEach μ ηs)).consumed else ∅)) =
        .ext ((Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ ηs)) := by
      simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withConsumed,
        BC.ExtLftCtx.ext]
    rw [heq]
    exact hf'

/-- **N3 under a positional typing**, indexed by well-formedness (`ChainTransportW` at the
    leaves): a value typed at `τ` (index `Αt`) with budget `Y` and a `chain_forget` of `τ`
    binding lifetimes of `Z` give the forgettability of the value at `Y ⊎ Z`. The typing is in
    a context binding nothing over the lifetime context `Γ` (its consumed lifetimes only
    restrict its chains); its index and the well-formedness index of the value are retargeted
    into the forgettability index `Α` (witnesses outside `S`, which covers the budgets and the
    hidden lifetimes of the value and is made of hidden lifetimes); the binding budget of the
    typing is within its funding (`U ≤ Y`, as every premise typing of HasType is). -/
theorem HasTypeY.forgetA (hD : D.WellFormed) {Γ : LftCtx} {Γe : BC.ExtLftCtx} {Αt : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value} (h : HasTypeY D Δ Γe Αt Y U v τ) :
    Γe.ctx = (Γ : BC.LftCtx) → Γe.exists = ∅ →
    (∀ w : Value, sizeOf w ≤ sizeOf v → ChainTransportW D Δ Γ w) →
    ∀ (μ : Option Lifetime) (Α Αw : BC.LftSet) (S : Finset Lifetime) (Z : Multiset Lifetime)
      (inside allowDead : Bool),
      v.WellFormed D Δ Γ Αw allowDead → AlphaRetargetHidden Γ S Αw Α →
      AlphaRetargetHidden Γ S Αt Α → (∀ a ∈ Y + Z, a ∈ S) → (∀ a ∈ v.hiddenOf, a ∈ S) →
      HiddenBudget Γ μ Α Z → (∀ γ ∈ Y, γ ∈ Γ.hidden) → TransportSide Γ v →
      v.HiddenDistinct → U ≤ Y → (∀ a ∈ S, a ∈ Γ.hidden) →
      chainForget D Δ (.ext Γ) μ Α Z inside τ →
      Forgettable D Δ (.ext Γ) μ Α (Y + Z) inside v := by
  induction h with
  | exact htgt hfund _ =>
    intro _ _ hA μ Α Αw S Z inside allowDead hwf hret _ hS hH hb _ hside hdist hUY hSH hc
    subst htgt
    exact hA _ le_rfl μ Α Αw S _ Z inside allowDead hwf hret hS hH
      (fun a ha => hSH a (hH a ha)) hb hside hfund hdist hc
  | @tail Γe Αt Y U Y₁ U₁ Y₂ v τ τ' hty hch hY _ hU₁ _ _ ih =>
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    have hY₂le : Y₂ ≤ Y := le_trans (Multiset.le_add_left _ _) hY
    have hY₂ : ∀ γ ∈ Y₂, γ ∈ Γ.hidden := fun γ hγ => hYH γ (Multiset.mem_of_le hY₂le hγ)
    have hY₁ : ∀ γ ∈ Y₁, γ ∈ Γ.hidden := fun γ hγ =>
      hYH γ (Multiset.mem_of_le (le_trans (Multiset.le_add_right _ _) hY) hγ)
    have hle : Y₁ + (Y₂ + Z) ≤ Y + Z := by
      rw [← add_assoc]
      exact add_le_add hY le_rfl
    have hc' := chainForget.prepend ((hch.toExt hctx hx).change_alpha_core hrett
      (fun a ha => hS a (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hY₂le ha))))) hc
    have hf := ih hctx hx hA μ Α Αw S (Y₂ + Z) inside allowDead hwf hret hrett
      (fun a ha => hS a (Multiset.mem_of_le hle ha)) hH (HiddenBudget.add_hidden hY₂ hb) hY₁
      hside hdist hU₁ hSH hc'
    exact hf.mono_budget hle
  | @tuple Γe Αt Y U source target vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs
      hall ih =>
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    subst hsrc htgt
    have hw := Value.WellFormed.toBC_wf hD hwf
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
      have hYZi : Ys[i] + Zs[i] ≤ Y + Z := add_le_add hYi hZi
      have hHi : vs[i].hiddenOf ≤ (Value.tuple vs).hiddenOf := by
        rw [hdist.hiddenOf_tuple]
        have := lftBudgetSum_ge (Ys := vs.map Value.hiddenOf) (i := i) (by simpa using hi)
        simpa [lftBudgetSum] using this
      have hr : Read (.tuple vs) [.field i] vs[i] :=
        .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
      exact ih i hi hiτ hiY hiU (by simpa [BC.ExtLftCtx.withConsumed] using hctx)
        (by simpa [BC.ExtLftCtx.withConsumed] using hx)
        (fun w hw' => hA w (le_trans hw' (le_of_lt (by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.tuple.sizeOf_spec]
          omega))))
        μ Α Αw S Zs[i] inside allowDead (Values.WellFormed.get hwf i hi) hret hrett
        (fun a ha => hS a (Multiset.mem_of_le hYZi ha))
        (fun a ha => hH a (Multiset.mem_of_le hHi ha)) (hb.mono hZi)
        (fun γ hγ => hYH γ (Multiset.mem_of_le hYi hγ)) (hside.read hr)
        (hdist.read hr) (hUs i hiU hiY) hSH (hcomp i hiτ hiZ)
  | @cons Γe Αt Y U source target T n αs? τs υs ηs τs' Ys Us hsrc htgt hlenτ' hlenY hsum hfund
      hlenU hsumU hUs hall ih =>
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    subst hsrc htgt
    have hty : HasTypeY D Δ Γe Αt Y U (.adt T n true αs? τs υs ηs) (.cons T n τs τs') :=
      .cons rfl rfl hlenτ' hlenY hsum hfund hlenU hsumU hUs hall
    have hwc : (BC.Value.cons T n τs τs').WellFormed D Δ.toBC :=
      (hty.toChain hx).wf_fwd hD (Value.WellFormed.toBC_wf hD hwf)
    have hwτ : ∀ τ ∈ τs', τ.WellFormed D Δ.toBC := (BC.Value.WellFormed.cons_iff.mp hwc).2.2
    obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
    obtain ⟨Zs, hlenZ, hsumZ, hcomp⟩ := hc.cons_inv_mu hD hwc hlive hΑZ hwτ hnb
    obtain ⟨⟨T_d, hd, hshape, _, hlenτ, hn, _, hfl⟩, hwvs, _⟩ := hwf
    have hlenvs : υs.length = (T_d.ctor n).fields.length := by
      have := (hfl _ rfl).1
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using this
    have hlenYZ : (List.zipWith (· + ·) Ys Zs).length = υs.length := by
      simp [hlenY, hlenZ, hlenτ']
    have hget : ∀ i (hiY : i < Ys.length) (hiZ : i < Zs.length)
        (hi : i < (List.zipWith (· + ·) Ys Zs).length),
        (List.zipWith (· + ·) Ys Zs)[i] = Ys[i] + Zs[i] :=
      fun i _ _ _ => List.getElem_zipWith ..
    have hsum' : lftBudgetSum (List.zipWith (· + ·) Ys Zs) ≤ Y + Z := by
      unfold lftBudgetSum at hsum hsumZ ⊢
      rw [sum_zipWith_add Ys Zs (by omega)]
      exact add_le_add hsum hsumZ
    have hμS : ∀ x ∈ S, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ :=
      fun x hx => LftCtx.not_le_of_hidden (hSH x hx) hb.2.2
    have hηS : ∀ η ∈ ηs, η ∈ S := fun η hη => hH η (by
      simp only [Value.hiddenOf, Value.hiddenAdt, Multiset.mem_add, Finset.mem_val,
        Finset.mem_union, List.mem_toFinset]
      exact Or.inl (Or.inr hη))
    have hR := ExtConeLe.ext_extend_leEach (Γ₀ := (Γ : BC.LftCtx)) hμS hηS
    refine Forgettable.adtY rfl hd hshape hlenτ.symm hn hlenvs (fun h => absurd h (by simp)) rfl
      hlenYZ (fun _ => ⟨hsum', fun i hi hi' => ?_⟩) (fun h => absurd h (by simp))
      (fun i hi hi' => ?_)
    · have hiY : i < Ys.length := by omega
      have hiZ : i < Zs.length := by omega
      rw [hget i hiY hiZ hi']
      exact le_trans (hfund i hi hiY) (Multiset.le_add_right _ _)
    · have hiY : i < Ys.length := by omega
      have hiZ : i < Zs.length := by omega
      have hiU : i < Us.length := by omega
      have hiτ : i < τs'.length := by omega
      rw [hget i hiY hiZ hi']
      have hZi : Zs[i] ≤ Z := le_trans (lftBudgetSum_ge hiZ) hsumZ
      have hYi : Ys[i] ≤ Y := le_trans (lftBudgetSum_ge hiY) hsum
      have hYZi : Ys[i] + Zs[i] ≤ Y + Z := add_le_add hYi hZi
      have hr : Read (.adt T n true αs? τs υs ηs) [.field i] υs[i] :=
        .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
      have hHi : ∀ x ∈ υs[i].hiddenOf, x ∈ S :=
        Value.hiddenOf_child_sub (u := .adt T n true αs? τs υs ηs) (e := .field i)
          (List.getElem?_eq_getElem hi) hH
      have hf := ih i hi hiτ hiY hiU (by simpa [BC.ExtLftCtx.withConsumed] using hctx)
        (by simpa [BC.ExtLftCtx.withConsumed] using hx)
        (fun w hw' => hA w (le_trans hw' (le_of_lt (by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.adt.sizeOf_spec]
          omega))))
        μ Α Αw S Zs[i] inside allowDead (Values.WellFormed.get hwvs i hi) hret hrett
        (fun a ha => hS a (Multiset.mem_of_le hYZi ha)) hHi (hb.mono hZi)
        (fun γ hγ => hYH γ (Multiset.mem_of_le hYi hγ)) (hside.read hr)
        (hdist.read hr) (hUs i hiU hiY) hSH (hcomp i hiτ hiZ)
      have hf' := Forgettable.mono_cone hD hf hR (LLBCA.LftSet.Retarget.refl' _)
        (fun a ha => hS a (Multiset.mem_of_le hYZi ha)) hHi
        ⟨_, _, _, Values.WellFormed.get hwvs i hi⟩
      have heq : (((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
          (BC.LftOptConstraint.leEach μ ηs)).withConsumed
          (if true = true then ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
            (BC.LftOptConstraint.leEach μ ηs)).consumed else ∅)) =
          .ext ((Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ ηs)) := by
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withConsumed,
          BC.ExtLftCtx.ext]
      rw [heq]
      exact hf'
  | @mutBorrow Γe Αt Y U Y_c U_c source target ℓ α₀ α β τ_p_0 τ_p τ'_p τ'_c v_c hsrc htgt hαβ
      _ hsub _ _ hYc _ hUcY _ hty ih =>
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    subst hsrc htgt
    obtain ⟨Γc, Xc, Cc⟩ := Γe
    simp only at hctx hx
    subst hctx hx
    have hβα : BC.LftLe (Γ : BC.LftCtx) β α := hαβ
    have hle : BC.LftLe (Γ : BC.LftCtx) α (some α₀) := hwf.1
    have hα := hside.here.1 ℓ α₀ α τ_p_0 τ_p v_c rfl
    have hnbα : ∀ x ∈ Y + Z, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) α := fun x hx =>
      LftCtx.not_le_of_hidden (by
        rcases Multiset.mem_add.mp hx with hx | hx
        case inl => exact hYH x hx
        case inr => exact hb.1 x hx) hα
    have hnbβ : ∀ x ∈ Z, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) β := fun x hx hxβ =>
      hnbα x (Multiset.mem_add.mpr (Or.inr hx)) (hxβ.trans hβα)
    -- the image of the value and the type are well formed
    have hwv := Value.WellFormed.toBC_wf hD hwf
    have hwt : (BC.Value.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC :=
      ((HasTypeY.mutBorrow rfl rfl hαβ ‹_› hsub ‹_› ‹_› hYc ‹_› hUcY ‹_› hty).toChain
        rfl).wf_fwd hD hwv
    have hwv' : (BC.Value.mutBorrow α τ_p v_c.toBC).WellFormed D Δ.toBC := by
      simpa only [Value.toBC] using hwv
    rw [BC.Value.WellFormed.mutBorrow_iff] at hwt hwv'
    -- the kill chain `v_c ≤* τ'_c ≤* τ'_p ≤ τ_p` in `kill(Γ, α)`
    have hkillβ := chainForget.mutBorrow_kill hD hc (BC.Value.WellFormed.mutBorrow_iff.mpr hwt)
      (fun x hx hxβ => absurd hxβ (hnbβ x hx))
    have hkillα := hkillβ.lift_kill hD hwt.2.2.1 hβα (fun x hx hxα => absurd hxα (hnbα x
      (Multiset.mem_add.mpr (Or.inr (Multiset.count_pos.mp
        (by simpa [LftMultiset.count_ofMultiset] using hx))))))
    have htyc := (hty.toChain rfl).toExt rfl rfl
    have htyk : Chain D Δ ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).kill α) U_c ∅ .regular
        v_c.toBC τ'_c := by
      refine Chain.kill_filterLe hD htyc hwv'.2.2.1 (fun x hx hxα => absurd hxα (hnbα x ?_))
      refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le (le_trans hUcY hYc) ?_))
      exact Multiset.count_pos.mp (by simpa [LftMultiset.count_ofMultiset] using hx)
    have hsubk := ExtSubtype.seal_to_kill (α := α) hD rfl hwt.2.1 hwv'.2.1 hsub
    have hchain : Chain D Δ ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).kill α) (U_c + Z) ∅ .regular
        v_c.toBC τ_p :=
      Chain.append htyk (hkillα.snoc hsubk) (fun γ => by
        simp only [LftMultiset.count_ofMultiset, Multiset.count_add]
        exact le_rfl)
    -- the content's `chain_forget` at `μ^? = α`
    have hcβ : chainForget D Δ (.ext Γ) β (BC.LftSet.filterLe (Γ : BC.LftCtx) (some α₀) Α) Z
        true τ'_c :=
      chainForget.mutBorrow_content hD _ (fun _ hγ => BC.LftSet.filterLe_le Α (hβα.trans hle) hγ)
        hc (BC.Value.WellFormed.mutBorrow_iff.mpr hwt) hnbβ
    have hcα := chainForget.le_mu hD hwt.2.2.1 hβα
      (fun x hx => hnbα x (Multiset.mem_add.mpr (Or.inr hx))) hcβ
    -- the content, by induction on its typing
    have hlec : v_c.hiddenOf ≤ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).hiddenOf := by
      simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
    have hr : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) [.deref] v_c :=
      .derefMutBorrow rfl rfl (.base rfl rfl)
    have hYZ : Y_c + Z ≤ Y + Z := add_le_add hYc le_rfl
    have hfc := ih rfl rfl (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.mutBorrow.sizeOf_spec]; omega)))
      α _ _ S Z true allowDead hwf.2.2.2.1 (hret.filterLe (some α₀))
      (fun γ hγ => hrett.filterLe (some α₀) γ (BC.LftSet.filterLe_le Αt hle hγ))
      (fun a ha => hS a (Multiset.mem_of_le hYZ ha)) (fun a ha => hH a (Multiset.mem_of_le hlec ha))
      (hb.filterLe hα (some α₀)) (fun γ hγ => hYH γ (Multiset.mem_of_le hYc hγ))
      (hside.read hr) (hdist.read hr) hUcY hSH hcα
    exact .mutBorrow rfl (add_le_add (le_trans hUcY hYc) le_rfl) (by simp [BC.ExtLftCtx.ext])
      hchain (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
      (hfc.mono_budget hYZ)
  | @resLoan Γe Αt Y U Y_c U_c source target ℓ α₀ β₀ α α' β β' vis τ_p τ'_p τ'_c τ_f τ'_f τ_s
      v_c hsrc htgt hαα' hββ' _ hsubp hsubf _ _ _ _ hYc _ hUcY _ hty ih =>
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    subst hsrc htgt
    obtain ⟨Γc, Xc, Cc⟩ := Γe
    simp only at hctx hx
    subst hctx hx
    have hα'α : BC.LftLe (Γ : BC.LftCtx) α' α := hαα'
    have hle : BC.LftLe (Γ : BC.LftCtx) α (some α₀) := hwf.1
    have hα := hside.here.2.1 ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s rfl
    obtain ⟨hlive, hΑZ, hnbμ⟩ := hb.side
    have hnbα : ∀ x ∈ Y + Z, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) α := fun x hx =>
      LftCtx.not_le_of_hidden (by
        rcases Multiset.mem_add.mp hx with hx | hx
        case inl => exact hYH x hx
        case inr => exact hb.1 x hx) hα
    have hnbα' : ∀ x ∈ Z, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) α' := fun x hx hxα' =>
      hnbα x (Multiset.mem_add.mpr (Or.inr hx)) (hxα'.trans hα'α)
    -- the image of the value and the type are well formed
    have hwv := Value.WellFormed.toBC_wf hD hwf
    have hwt0 := ((HasTypeY.resLoan rfl rfl hαα' hββ' ‹_› hsubp hsubf ‹_› ‹_› ‹_› ‹_› hYc ‹_›
      hUcY ‹_› hty).toChain rfl).wf_fwd hD hwv
    have hwt := BC.Value.WellFormed.resLoan_iff.mp hwt0
    have hwv' : (BC.Value.resLoan α τ_p v_c.toBC β (latestFuture τ_f τ_s)).WellFormed
        D Δ.toBC := by
      simpa only [Value.toBC] using hwv
    rw [BC.Value.WellFormed.resLoan_iff] at hwv'
    -- the kill chain `v_c ≤* τ'_c ≤* τ'_p ≤ τ_p` in `kill(Γ, α)`
    have hkillα' := chainForget.resLoan_kill hD hc hwt0
      (fun x hx hxα' => absurd hxα' (hnbα' x hx))
    have hkillα := hkillα'.lift_kill hD hwt.2.2.2.1 hα'α (fun x hx hxα => absurd hxα (hnbα x
      (Multiset.mem_add.mpr (Or.inr (Multiset.count_pos.mp
        (by simpa [LftMultiset.count_ofMultiset] using hx))))))
    have htyc := (hty.toChain rfl).toExt rfl rfl
    have htyk : Chain D Δ ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).kill α) U_c ∅ .regular
        v_c.toBC τ'_c := by
      refine Chain.kill_filterLe hD htyc hwv'.2.2.2.1 (fun x hx hxα => absurd hxα (hnbα x ?_))
      refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le (le_trans hUcY hYc) ?_))
      exact Multiset.count_pos.mp (by simpa [LftMultiset.count_ofMultiset] using hx)
    have hsubk := ExtSubtype.seal_to_kill (α := α) hD rfl hwt.2.2.1 hwv'.2.2.1 hsubp
    have hchain : Chain D Δ ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).kill α) (U_c + Z) ∅ .regular
        v_c.toBC τ_p :=
      Chain.append htyk (hkillα.snoc hsubk) (fun γ => by
        simp only [LftMultiset.count_ofMultiset, Multiset.count_add]
        exact le_rfl)
    -- the content's `chain_forget` at `μ^? = α`
    have hcα' : chainForget D Δ (.ext Γ) α' (BC.LftSet.filterLe (Γ : BC.LftCtx) (some α₀) Α) Z
        true τ'_c :=
      chainForget.resLoan_content hD _ (fun _ hγ => BC.LftSet.filterLe_le Α (hα'α.trans hle) hγ)
        hc hwt0 hnbα'
    have hcα := chainForget.le_mu hD hwt.2.2.2.1 hα'α
      (fun x hx => hnbα x (Multiset.mem_add.mpr (Or.inr hx))) hcα'
    -- the content, by induction on its typing
    have hlec : v_c.hiddenOf ≤
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s).hiddenOf := by
      simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
    have hr : Read (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s) [.loan] v_c :=
      .resLoan rfl rfl (.base rfl rfl)
    have hYZ : Y_c + Z ≤ Y + Z := add_le_add hYc le_rfl
    have hfc := ih rfl rfl (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.resLoan.sizeOf_spec]; omega)))
      α _ _ S Z true allowDead hwf.2.2.2.1 (hret.filterLe (some α₀))
      (fun γ hγ => hrett.filterLe (some α₀) γ (BC.LftSet.filterLe_le Αt hle hγ))
      (fun a ha => hS a (Multiset.mem_of_le hYZ ha)) (fun a ha => hH a (Multiset.mem_of_le hlec ha))
      (hb.filterLe hα (some α₀)) (fun γ hγ => hYH γ (Multiset.mem_of_le hYc hγ))
      (hside.read hr) (hdist.read hr) hUcY hSH hcα
    -- the future part: `mutLoan β latest(τ_f, τ⃗) ≤ mutLoan β' τ'_f` prefixed
    have hfut := chainForget.resLoan_future_mu hD hc hlive hΑZ
      (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hwt.2.2.2.2.1, hwt.2.2.2.2.2.2⟩) hnbμ
    have hstep : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular
        (.mutLoan β (latestFuture τ_f τ_s)) (.mutLoan β' τ'_f) := by
      refine .mutLoan rfl rfl hββ' ⟨BC.ExtLftCtx.notForbidden_ext _ _,
        BC.ExtLftCtx.notForbidden_ext _ _⟩ ?_
      rw [BC.ExtLftCtx.seal_ext]
      refine (BC.ExtSubtype.unseal hsubf).retarget_alpha_ext (fun γ hγ => ?_)
      rcases hrett γ hγ with hd | hm | ⟨δ, hδ, _, hγδ⟩
      case inl => exact Or.inl hd
      case inr.inl => exact Or.inr ⟨γ, hm, BC.LftLe.refl rfl⟩
      case inr.inr => exact Or.inr ⟨δ, hδ, hγδ⟩
    have hfut' : chainForget D Δ (.ext Γ) μ Α Z inside (.mutLoan β (latestFuture τ_f τ_s)) := by
      obtain ⟨Y₁, X, τ', hY', hc', hch', hf'⟩ := hfut
      exact ⟨Y₁, X, τ', hY', hc', Chain.cons hstep hch', hf'⟩
    exact .resLoan rfl (add_le_add (le_trans hUcY hYc) le_rfl) (by simp [BC.ExtLftCtx.ext])
      hchain (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
      (hfc.mono_budget hYZ) (hfut'.mono_budget (Multiset.le_add_left Z Y))
  | @shrLoanHidden Γe Αt Y U source v τ ℓ α hsrc _ ih =>
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    subst hsrc
    have hr : Read (.shrLoan false ℓ α v) [.loan] v := .shrLoan rfl rfl (.base rfl rfl)
    refine .shrLoan rfl (fun h => absurd h Bool.false_ne_true) ?_
    rw [if_neg Bool.false_ne_true]
    exact ih hctx hx (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.shrLoan.sizeOf_spec]; omega)))
      μ Α Αw S Z inside allowDead hwf.2 hret hrett hS
      (fun a ha => hH a (by simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using ha))
      hb hYH (hside.read hr) (hdist.read hr) hUY hSH hc
  | @ghost Γe Αt Y U source v τ ηs hsrc _ ih =>
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    subst hsrc
    have hr : Read (.ghost v ηs) [.loan] v := .ghost rfl rfl (.base rfl rfl)
    exact .ghost rfl (ih hctx hx (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.ghost.sizeOf_spec]; omega)))
      μ Α Αw S Z inside allowDead hwf hret hrett hS
      (fun a ha => hH a (by
        simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Multiset.mem_add] at ha ⊢
        rcases ha with ha | ha
        case inl => exact Or.inl ha
        case inr => exact Or.inr (Or.inl ha)))
      hb hYH (hside.read hr) (hdist.read hr) hUY hSH hc)
  | @box Γe Αt Y U source v target τ hsrc htgt hty ih =>
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    subst hsrc htgt
    have hw := Value.WellFormed.toBC_wf (v := v) hD hwf
    obtain ⟨hlive, _, hnb⟩ := hb.side
    have hwτ := (hty.toChain hx).wf_fwd hD hw
    have hr : Read (.box v) [.deref] v := .derefBox rfl rfl (.base rfl rfl)
    exact .box rfl (ih hctx hx (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.box.sizeOf_spec]; omega)))
      μ Α Αw S Z true allowDead hwf hret hrett hS
      (fun a ha => hH a (by simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using ha))
      hb hYH (hside.read hr) (hdist.read hr) hUY hSH (hc.box_inv_mu hD hlive hwτ hnb))
  | @bot Γe Αt Y U Y₁ v target τ_b τ' X htgt _ _ _ _ _ hfv _ _ =>
    -- the stored forgettability (at `μ^? = ∅`, outside a borrow, in the typing's context) in
    -- `ext(Γ)` (consumed lifetimes dropped), at the index `Α`, at `μ^?` (the folded fields move
    -- to `Γ ∪ {μ^? ≤ η⃗}`, `ForgettableU.mono_cone_mu`: hidden lifetimes are below no lifetime
    -- that is not hidden) and at `inside`
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    subst htgt
    obtain ⟨Γc, Xc, Cc⟩ := Γe
    simp only at hctx hx
    subst hctx hx
    have hYS : ∀ a ∈ Y, a ∈ S := fun a ha => hS a (Multiset.mem_add.mpr (Or.inl ha))
    have h₁ : ForgettableU D Δ (.ext Γ) none Αt Y U false v :=
      hfv.equiv ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, rfl, Finset.empty_subset _⟩
    have h₂ := h₁.change_alpha_core hrett (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
      hYS (fun a ha => hYS a (Multiset.mem_of_le hUY ha)) hH
    have hE : ∀ x ∈ Y.toFinset ∪ v.hiddenOf.toFinset, x ∈ Γ.hidden := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      case inl => exact hSH x (hYS x (Multiset.mem_toFinset.mp hx))
      case inr => exact hSH x (hH x (Multiset.mem_toFinset.mp hx))
    have h₃ : ForgettableU D Δ (.ext Γ) μ Α Y U false v :=
      h₂.mono_cone_mu hD (E := Y.toFinset ∪ v.hiddenOf.toFinset)
        ⟨rfl, rfl, rfl, BC.Ctx.Le.refl _, fun _ _ _ h => h⟩
        (Or.inr ⟨.deadLe .empty, fun x hx => LftCtx.not_le_of_hidden (hE x hx) hb.2.2⟩)
        (LftSet.Retarget.refl' _) hUY
        (fun x hx => Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hx))
        (fun x hx => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx)) ⟨_, _, _, hwf⟩
    have hYZ : Y ≤ Y + Z := Multiset.le_add_right _ _
    cases inside with
    | false => exact h₃.mono_budget hYZ (hUY.trans hYZ)
    | true => exact h₃.inside_true.mono_budget hYZ (hUY.trans hYZ)
  | @ifThenElseTrue Γe Αt Y U Y_v U_v source v target τ_i_0 τ τ' s hsrc htgt hYv _ hUv _ _ hty ih =>
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    subst hsrc htgt
    have hw := hwf.2.1
    have hwv := Value.WellFormed.toBC_wf hD hwf.1
    obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
    have hwτ' := (hty.toChain hx).wf_fwd hD hwv
    have hle : Y_v + Z ≤ Y + Z := add_le_add hYv le_rfl
    have hr : Read (.ifThenElse s true v τ_i_0 τ) [.ifThenElse] v :=
      .ifThenElse rfl rfl (.base rfl rfl)
    have hf := ih hctx hx (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.ifThenElse.sizeOf_spec]; omega))) μ Α Αw S Z inside allowDead hwf.1 hret
      hrett (fun a ha => hS a (Multiset.mem_of_le hle ha))
      (fun a ha => hH a (by simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using ha)) hb
      (fun γ hγ => hYH γ (Multiset.mem_of_le hYv hγ)) (hside.read hr) (hdist.read hr) hUv hSH
      (hc.ite_inv_mu hD false hlive hΑZ hwτ' hnb)
    exact .ifThenElse rfl (hf.mono_budget hle)
      ((hc.ite_inv_mu hD true hlive hΑZ hw hnb).mono_budget (Multiset.le_add_left _ _))
  | @ifThenElseFalse Γe Αt Y U Y_v U_v source v target τ_i_0 τ τ' s hsrc htgt hYv _ hUv _ _ hty
      ih =>
    intro hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hYH hside hdist hUY
      hSH hc
    subst hsrc htgt
    have hw := hwf.2.1
    have hwv := Value.WellFormed.toBC_wf hD hwf.1
    obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
    have hwτ' := (hty.toChain hx).wf_fwd hD hwv
    have hle : Y_v + Z ≤ Y + Z := add_le_add hYv le_rfl
    have hr : Read (.ifThenElse s false v τ_i_0 τ) [.ifThenElse] v :=
      .ifThenElse rfl rfl (.base rfl rfl)
    have hf := ih hctx hx (fun w hw' => hA w (le_trans hw' (by
        simp only [Value.ifThenElse.sizeOf_spec]; omega))) μ Α Αw S Z inside allowDead hwf.1 hret
      hrett (fun a ha => hS a (Multiset.mem_of_le hle ha))
      (fun a ha => hH a (by simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using ha)) hb
      (fun γ hγ => hYH γ (Multiset.mem_of_le hYv hγ)) (hside.read hr) (hdist.read hr) hUv hSH
      (hc.ite_inv_mu hD true hlive hΑZ hwτ' hnb)
    exact .ifThenElse rfl (hf.mono_budget hle)
      ((hc.ite_inv_mu hD false hlive hΑZ hw hnb).mono_budget (Multiset.le_add_left _ _))

/-- Retargeting with witnesses outside `S` is retargeting with witnesses outside a smaller set. -/
private theorem AlphaRetargetHidden.shrink {Γ : BC.LftCtx} {S S' : Finset Lifetime}
    {Α Α' : BC.LftSet} (h : AlphaRetargetHidden Γ S Α Α') (hS : S' ⊆ S) :
    AlphaRetargetHidden Γ S' Α Α' := by
  intro β hβ
  rcases h β hβ with hd | hm | ⟨γ, hγ, hout, hle⟩
  case inl => exact Or.inl hd
  case inr.inl => exact Or.inr (Or.inl hm)
  case inr.inr => exact Or.inr (Or.inr ⟨γ, hγ, fun a ha has => hout a ha (hS has), hle⟩)

/-- **N3, the global transport** (`ChainTransportW` for every value), by strong induction on the
    size of the value, mutual with `HasTypeY.forgetA` (the payloads stored with a typing). -/
theorem chainTransportW (hD : D.WellFormed) {Γ : LftCtx} :
    ∀ n (v : Value), sizeOf v < n → ChainTransportW D Δ Γ v := by
  intro n
  induction n with
  | zero =>
    intro v hs
    omega
  | succ n ih =>
    intro v hs
    have ihs : ∀ w : Value, sizeOf w < sizeOf v → ChainTransportW D Δ Γ w :=
      fun w hw => ih w (by omega)
    cases v with
    | lit q lv => exact .of_chainTransport (.lit q lv)
    | var name inner => exact .of_chainTransport (.var name inner)
    | tuple vs =>
      exact .tuple hD fun i hi => ihs _ (by
        have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.tuple.sizeOf_spec]
        omega)
    | mutLoan vis ℓ α₀ α τ_f τs =>
      cases vis with
      | true => exact .of_chainTransport (.mutLoan_vis ℓ α₀ α τ_f τs)
      | false =>
        intro μ Α Αw S F Z inside allowDead hwf
        exact ChainTransportW.of_chainTransport (.mutLoan_hidden ℓ α₀ α τ_f τs (hwf.2.1 rfl))
          μ Α Αw S F Z inside allowDead hwf
    | mutBorrow ℓ α₀ α τ_p_0 τ_p v_c =>
      exact .mutBorrow hD (ihs _ (by simp only [Value.mutBorrow.sizeOf_spec]; omega))
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs =>
      intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hside hF hdist h
      exact .deadMutBorrow rfl (BC.ExtLftCtx.notForbidden_ext _ _)
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      cases vis with
      | true => exact .of_chainTransport (.cyclicMutLoan_vis ℓ Α_c α τ_f τs)
      | false =>
        intro μ Α Αw S F Z inside allowDead hwf
        exact ChainTransportW.of_chainTransport (.cyclicMutLoan_hidden ℓ Α_c α τ_f τs (hwf.1 rfl))
          μ Α Αw S F Z inside allowDead hwf
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c =>
      -- the content from its OWN stored typing `has_type(v_c, τ_c)` at `∅` (`HasTypeY.forgetA`
      -- at the WF index `Α_c`, funded by `hidden(v_c)`) and the `chain_forget` of `τ_c` given by
      -- the content decomposition of the image's `chain_forget` (`β` is dead by WF: the kill is
      -- the identity, `β` is not hidden, and the content index `filterLe(Γ, β, Α)` is made of
      -- dead lifetimes, hence retargets into `Α_c`); the kill chain from the image's
      intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hside hF hdist h
      have hlt : sizeOf v_c <
          sizeOf (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) := by
        simp only [Value.cyclicMutBorrow.sizeOf_spec]
        omega
      have hle : v_c.hiddenOf ≤
          (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).hiddenOf := by
        simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
      have hβd : BC.LftDead (Γ : BC.LftCtx) β := hwf.2.1
      have hβH : ∀ a, β = some a → a ∉ Γ.hidden := fun a ha hah =>
        LftCtx.not_dead_of_hidden hah (ha ▸ hβd)
      have hw : (BC.Value.mutBorrow β τ_p τ_c).WellFormed D Δ.toBC := by
        simpa only [Value.toBC] using Value.WellFormed.toBC_wf hD hwf
      simp only [Value.toBC] at h
      have hkill := chainForget.mutBorrow_kill hD h hw (budget_hidden_kill hb.1 hβH)
      rw [BC.ExtLftCtx.kill_ext, BC.LftCtx.kill_eq_of_dead hβd] at hkill
      have hc₀ : chainForget D Δ (.ext Γ) β (BC.LftSet.filterLe (Γ : BC.LftCtx) β Α) Z true
          τ_c :=
        chainForget.mutBorrow_content hD _ (fun _ hy => hy) h hw
          (fun x hx => LftCtx.not_le_of_hidden (hb.1 x hx) hβH)
      let S' : Finset Lifetime := (v_c.hiddenOf + Z).toFinset
      have hc : chainForget D Δ (.ext Γ) β Α_c Z true τ_c :=
        hc₀.change_alpha_core (S := S')
          (.of_kept fun _ hy => Or.inl (BC.LftSet.dead_of_mem_filterLe hβd hy))
          (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
          (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr ha)))
      have hr : Read (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) [.cycle] v_c :=
        .cyclicMutBorrow rfl rfl (.base rfl rfl)
      have hSH : ∀ a ∈ S', a ∈ Γ.hidden := fun a ha => by
        rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
        case inl => exact hHH a (Multiset.mem_of_le hle ha)
        case inr => exact hb.1 a ha
      by_cases hΑc : ∀ γ ∈ Α_c, ∀ a, γ = some a → a ∉ Γ.hidden
      · case pos =>
        have hfb := HasTypeY.forgetA hD hwf.2.2.1 rfl rfl
          (fun w hw' => ihs w (lt_of_le_of_lt hw' hlt)) β Α_c Α_c S' Z true true hwf.2.2.2.1
          (.of_kept fun _ hγ => Or.inr hγ) (.of_kept fun _ hγ => absurd hγ (Finset.notMem_empty _))
          (fun a ha => Multiset.mem_toFinset.mpr ha)
          (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha)))
          ⟨hb.1, hΑc, hβH⟩ (fun γ hγ => hHH γ (Multiset.mem_of_le hle hγ)) (hside.read hr)
          (hdist.read hr) le_rfl hSH hc
        by_cases hfund : v_c.hiddenOf ≤ F
        · case pos =>
          exact .cyclicMutBorrow rfl (Multiset.le_add_left Z F) (by simp [BC.ExtLftCtx.ext])
            hkill (hfb.mono_budget (add_le_add hfund le_rfl))
        · case neg =>
          -- TODO(exadt-w4): funding of the CMB content. Forgettable-CyclicMutableBorrow checks
          -- `v_c` at the node's budget `F ⊎ Z`, and the content transport above concludes at
          -- `hidden(v_c) ⊎ Z`; but `own(CMB) = hidden(v_c)` is not funded by `F`
          -- (`hF : hidden(v) - own(v) ≤ F`). Missing: `hidden(v_c) ⊎ Z ≤ F ⊎ Z`. This is FALSE
          -- in general, so `ChainTransportW` is FALSE at a CMB root as stated (counterexample in
          -- the docstring of `ChainTransportW`). Needs the route (b) restatement: the CMB's own
          -- hidden lifetimes funded at the node (e.g. a `hidden(v_c) ≤ F` hypothesis for a CMB
          -- root, then supplied by `HasTypeY.forgetA`'s HasType-Exact case, where the leaf
          -- budget can be `0` in the Tail-over-Exact / mutable-borrow-content configurations:
          -- the content's own lifetimes must not be double-counted with the chain's binders).
          sorry
      · case neg =>
        -- TODO(exadt-w4): `HiddenBudget Γ β Α_c Z` for `HasTypeY.forgetA` at the content needs
        -- the index `Α_c` of the cyclic pair free of hidden lifetimes; `Α_c` may hold one (an
        -- enclosing shared loan of a folded self-referential value, session 31 Q2), and the
        -- head decompositions of `forgetA` read `∀ γ ∈ Α_c, γ ∉ binders`. Missing: either that
        -- fact for cyclic pairs (an invariant: owner decision), or a variant of `forgetA` whose
        -- index side condition only concerns the lifetimes the transport binds (route (b)).
        sorry
    | virtualMutLoan α₀ α inner τ_f τs =>
      intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hside hF hdist h
      have hle : inner.hiddenOf ≤ (Value.virtualMutLoan α₀ α inner τ_f τs).hiddenOf := by
        simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
      have hiF : inner.hiddenOf ≤ F + Z := by
        have hF' := hF
        simp only [Value.own, Multiset.coe_nil, tsub_zero] at hF'
        exact le_trans (le_trans hle hF') (Multiset.le_add_right F Z)
      simp only [Value.toBC] at h
      refine .virtualMutLoan rfl (h.mono_budget (Multiset.le_add_left Z F)) ?_
      cases inside with
      | true =>
        -- the content from its stored forgettability `Forgettable₀ (ext Γ) Αw true inner`,
        -- retargeted into `Α` and moved from `μ^? = ∅` to `μ^?` (`ForgettableU.mono_cone_mu`)
        have hiS : ∀ a ∈ inner.hiddenOf, a ∈ S := fun a ha => hH a (Multiset.mem_of_le hle ha)
        have hiH : ∀ a ∈ inner.hiddenOf, a ∈ Γ.hidden := fun a ha =>
          hHH a (Multiset.mem_of_le hle ha)
        have h₁ := hwf.2.2.2.2.1.change_alpha_core hret
          (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hiS hiS
        have h₂ : ForgettableU D Δ (.ext Γ) μ Α inner.hiddenOf inner.hiddenOf true inner :=
          ForgettableU.mono_cone_mu hD (E := inner.hiddenOf.toFinset) h₁
            ⟨rfl, rfl, rfl, BC.Ctx.Le.refl _, fun _ _ _ h => h⟩
            (Or.inr ⟨.deadLe .empty, fun x hx =>
              LftCtx.not_le_of_hidden (hiH x (Multiset.mem_toFinset.mp hx)) hb.2.2⟩)
            (LftSet.Retarget.refl' _) le_rfl (fun x hx => Multiset.mem_toFinset.mpr hx)
            (fun x hx => Multiset.mem_toFinset.mpr hx) ⟨_, _, _, hwf.1⟩
        exact h₂.mono_budget hiF hiF
      | false =>
        -- the content from its stored typing `has_type(inner, τ_f)` in `kill(Γ, α₀) = Γ`
        -- (`α`, hence `α₀`, is dead outside a borrow) by `HasTypeY.forgetA`, with the
        -- `chain_forget` of `τ_f`: the image's, prefixed by the future-view sequence
        have hlt : sizeOf inner < sizeOf (Value.virtualMutLoan α₀ α inner τ_f τs) := by
          simp only [Value.virtualMutLoan.sizeOf_spec]
          omega
        have hαd : BC.LftDead (Γ : BC.LftCtx) (some α) := h.mutLoan_dead
        have hα₀d : BC.LftDead (Γ : BC.LftCtx) (some α₀) := hαd.leDead hwf.2.1
        have htype := hwf.2.2.1
        rw [LftCtx.kill_eq_of_dead hα₀d] at htype
        have hpre : Chain D Δ (.ext Γ) (0 : Multiset Lifetime) Α .regular τ_f
            (latestFuture τ_f τs) :=
          (Chain.of_ext hwf.2.2.2.1.baseToLatest).change_alpha_core hret
            (fun a ha => by simp at ha)
        have hc := chainForget.prepend hpre (chainForget.of_mutLoan_ext (β := some α) h)
        rw [zero_add] at hc
        have hr : Read (.virtualMutLoan α₀ α inner τ_f τs) [.loan] inner :=
          .virtualMutLoan rfl rfl (.base rfl rfl)
        let S' : Finset Lifetime := (inner.hiddenOf + Z).toFinset
        have hS'S : S' ⊆ S := by
          intro a ha
          rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
          case inl => exact hH a (Multiset.mem_of_le hle ha)
          case inr => exact hS a (Multiset.mem_add.mpr (Or.inr ha))
        have hret' := hret.shrink hS'S
        have hfb := HasTypeY.forgetA hD htype rfl rfl
          (fun w hw' => ihs w (lt_of_le_of_lt hw' hlt)) μ Α Αw S' Z false allowDead hwf.1
          hret' hret' (fun a ha => Multiset.mem_toFinset.mpr ha)
          (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha))) hb
          (fun γ hγ => hHH γ (Multiset.mem_of_le hle hγ)) (hside.read hr) (hdist.read hr) le_rfl
          (fun a ha => by
            rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
            case inl => exact hHH a (Multiset.mem_of_le hle ha)
            case inr => exact hb.1 a ha) hc
        have hbF : inner.hiddenOf ≤ F := by
          have hF' := hF
          simp only [Value.own, Multiset.coe_nil, tsub_zero] at hF'
          exact le_trans hle hF'
        exact hfb.mono_budget (add_le_add hbF le_rfl)
    | fakeMutLoan α inner =>
      exact .fakeMutLoan α (ihs _ (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
    | shrLoan vis ℓ α inner =>
      have hlt : sizeOf inner < sizeOf (Value.shrLoan vis ℓ α inner) := by
        simp only [Value.shrLoan.sizeOf_spec]
        omega
      cases vis with
      | true => exact .shrLoan_vis ℓ (ihs _ hlt)
      | false => exact .shrLoan_hidden ℓ α (ihs _ hlt)
    | shrBorrow ℓ α₀ τ₀ α τ => exact .of_chainTransport (.shrBorrow ℓ α₀ τ₀ α τ)
    | deadShrBorrow α τ₀ τ => exact .of_chainTransport (.deadShrBorrow α τ₀ τ)
    | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      exact .of_chainTransport (.resBorrow res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs)
    | activatedResBorrow α τ_p β τ_f v_b =>
      -- the payload from its stored typing `has_type(v_b, &β mut τ_f τ_p)` at `Αw`
      -- (`HasTypeY.forgetA`, with the hidden lifetimes of the payload as the cover) and the
      -- `chain_forget` of `&β mut τ_f τ_p`: the image's, prefixed by
      -- ExtSubtype-ReservedBorrow-Right
      intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hside hF hdist h
      have hlt : sizeOf v_b < sizeOf (Value.activatedResBorrow α τ_p β τ_f v_b) := by
        simp only [Value.activatedResBorrow.sizeOf_spec]
        omega
      have hle : v_b.hiddenOf ≤ (Value.activatedResBorrow α τ_p β τ_f v_b).hiddenOf := by
        simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
      have hbF : v_b.hiddenOf ≤ F := by
        have hF' := hF
        simp only [Value.own, Multiset.coe_nil, tsub_zero] at hF'
        exact le_trans hle hF'
      have hr : Read (.activatedResBorrow α τ_p β τ_f v_b) [.loan] v_b :=
        .activatedResBorrow rfl rfl (.base rfl rfl)
      simp only [Value.toBC] at h
      have nf := BC.ExtLftCtx.notForbidden_ext (Γ : BC.LftCtx)
      have hpre : Chain D Δ (.ext Γ) (0 : Multiset Lifetime) Α .regular
          (.mutBorrow β τ_f τ_p) (.resBorrow α τ_p β τ_f) :=
        Chain.of_ext (.resBorrowRight rfl rfl ⟨nf _, nf _⟩)
      have hc := chainForget.prepend hpre h
      rw [zero_add] at hc
      let S' : Finset Lifetime := (v_b.hiddenOf + Z).toFinset
      have hS'S : S' ⊆ S := by
        intro a ha
        rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
        case inl => exact hH a (Multiset.mem_of_le hle ha)
        case inr => exact hS a (Multiset.mem_add.mpr (Or.inr ha))
      have hret' := hret.shrink hS'S
      have hfb := HasTypeY.forgetA hD hwf.2.2 rfl rfl
        (fun w hw' => ihs w (lt_of_le_of_lt hw' hlt)) μ Α Αw S' Z inside allowDead hwf.2.1
        hret' hret' (fun a ha => Multiset.mem_toFinset.mpr ha)
        (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha))) hb
        (fun γ hγ => hHH γ (Multiset.mem_of_le hle hγ)) (hside.read hr) (hdist.read hr) le_rfl
        (fun a ha => by
          rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
          case inl => exact hHH a (Multiset.mem_of_le hle ha)
          case inr => exact hb.1 a ha) hc
      exact .activatedResBorrow rfl (h.mono_budget (Multiset.le_add_left Z F))
        (hfb.mono_budget (add_le_add hbF le_rfl))
    | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      exact .of_chainTransport (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
    | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases res with
      | true =>
        exact .resLoan hD (ihs _ (by simp only [Value.resLoan.sizeOf_spec]; omega))
      | false =>
        -- the content from its stored forgettability at the dead `μ^? = α`, the kill chain from
        -- its stored typing (`kill(Γ, α) = Γ`), the future part from the image's
        -- `chain_forget`; the content is funded by `F`
        intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hside hF hdist h
        obtain ⟨hd, ht, hfc⟩ := hwf.2.2.2.2.2.2.2.1 rfl
        have hle : v_c.hiddenOf ≤
            (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).hiddenOf := by
          simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
        have hcF : v_c.hiddenOf ≤ F + Z := by
          have hF' := hF
          simp only [Value.own, Multiset.coe_nil, tsub_zero] at hF'
          exact le_trans (le_trans hle hF') (Multiset.le_add_right F Z)
        have hfuture : chainForget D Δ (.ext Γ) μ Α Z inside
            (.mutLoan β (latestFuture τ_f τs)) := by
          cases vis with
          | false =>
            simp only [Value.toBC] at h
            exact chainForget.of_dead_mutLoan (hwf.2.2.2.2.2.2.2.2.1 rfl) h
          | true =>
            simp only [Value.toBC] at h
            exact h
        have hchain : Chain D Δ ((BC.ExtLftCtx.ext Γ).kill α) v_c.hiddenOf ∅ .regular
            v_c.toBC τ_p := by
          rw [BC.ExtLftCtx.kill_ext, BC.LftCtx.kill_eq_of_dead hd]
          exact ht.toChain
        have hdead : BC.LftDead (BC.ExtLftCtx.ext (Γ : BC.LftCtx)).ctx α := hd
        have hcS : ∀ a ∈ v_c.hiddenOf, a ∈ S := fun a ha => hH a (Multiset.mem_of_le hle ha)
        exact .resLoan rfl hcF (by simp [BC.ExtLftCtx.ext]) hchain
          (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
          ((Forgettable.none_mu_dead hdead (hfc.change_alpha_core (hret.filterLe (some α₀))
            (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hcS hcS)).mono_budget hcF)
          (hfuture.mono_budget (Multiset.le_add_left Z F))
    | activatedResLoan α τ_p τ_c β τ_f v_l ηs =>
      -- the payload from its stored typing `has_type(v_l, mutLoan β τ_f)` at `Αw`
      -- (`HasTypeY.forgetA`) and the `chain_forget` of `mutLoan β τ_f`: the image's, prefixed by
      -- ExtSubtype-ReservedLoan-Dead-Right (`α` is dead)
      intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hside hF hdist h
      have hlt : sizeOf v_l < sizeOf (Value.activatedResLoan α τ_p τ_c β τ_f v_l ηs) := by
        simp only [Value.activatedResLoan.sizeOf_spec]
        omega
      have hle : v_l.hiddenOf ≤ (Value.activatedResLoan α τ_p τ_c β τ_f v_l ηs).hiddenOf := by
        simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
        exact Multiset.le_add_right _ _
      have hlF : v_l.hiddenOf ≤ F := by
        have heq : (Value.activatedResLoan α τ_p τ_c β τ_f v_l ηs).hiddenOf -
            ((Value.activatedResLoan α τ_p τ_c β τ_f v_l ηs).own : Multiset Lifetime) =
            v_l.hiddenOf := by
          simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own, ← add_assoc]
          exact add_tsub_cancel_right _ _
        rw [heq] at hF
        exact hF
      have hr : Read (.activatedResLoan α τ_p τ_c β τ_f v_l ηs) [.loan] v_l :=
        .activatedResLoan rfl rfl (.base rfl rfl)
      simp only [Value.toBC] at h
      obtain ⟨hcpc, hcpf, -, -, -, -, -⟩ := BC.Value.WellFormed.resLoan_iff.mp hwf.2.1
      have nf := BC.ExtLftCtx.notForbidden_ext (Γ : BC.LftCtx)
      have nτ := BC.ExtLftCtx.noForbidden_ext (Γ : BC.LftCtx)
      have hpre : Chain D Δ (.ext Γ) (0 : Multiset Lifetime) Α .regular
          (.mutLoan β τ_f) (.resLoan α τ_p τ_c β τ_f) :=
        Chain.of_ext (.resLoanDeadRight rfl rfl (by simp) hwf.1 (nf _) (nτ _) (nτ _) hcpc
          (hcpc.symm.trans hcpf))
      have hc := chainForget.prepend hpre h
      rw [zero_add] at hc
      let S' : Finset Lifetime := (v_l.hiddenOf + Z).toFinset
      have hS'S : S' ⊆ S := by
        intro a ha
        rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
        case inl => exact hH a (Multiset.mem_of_le hle ha)
        case inr => exact hS a (Multiset.mem_add.mpr (Or.inr ha))
      have hret' := hret.shrink hS'S
      have hfl := HasTypeY.forgetA hD hwf.2.2.2 rfl rfl
        (fun w hw' => ihs w (lt_of_le_of_lt hw' hlt)) μ Α Αw S' Z inside allowDead hwf.2.2.1
        hret' hret' (fun a ha => Multiset.mem_toFinset.mpr ha)
        (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha))) hb
        (fun γ hγ => hHH γ (Multiset.mem_of_le hle hγ)) (hside.read hr) (hdist.read hr) le_rfl
        (fun a ha => by
          rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
          case inl => exact hHH a (Multiset.mem_of_le hle ha)
          case inr => exact hb.1 a ha) hc
      exact .activatedResLoan rfl (nf _) (hc.mono_budget (Multiset.le_add_left Z F))
        (hfl.mono_budget (add_le_add hlF le_rfl))
    | ghost v₀ ηs =>
      exact .ghost ηs (ihs _ (by simp only [Value.ghost.sizeOf_spec]; omega))
    | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      cases vis with
      | true => exact .of_chainTransport (.cyclicResLoan_vis ℓ Α_c β₀ β τ_f τs v_c)
      | false =>
        intro μ Α Αw S F Z inside allowDead hwf
        exact ChainTransportW.of_chainTransport
          (.cyclicResLoan_hidden ℓ Α_c β₀ β τ_f τs v_c (hwf.2.1 rfl))
          μ Α Αw S F Z inside allowDead hwf
    | box inner =>
      exact .box hD (ihs _ (by simp only [Value.box.sizeOf_spec]; omega))
    | adt T m cons αs τs vs ηs =>
      cases cons with
      | true =>
        exact .consAdt hD (fun i hi => ihs _ (by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.adt.sizeOf_spec]
          omega))
      | false =>
        -- TODO(exadt-w4): N3 at a folded ADT (`cons = false`): the `chain_forget` of
        -- `T<α⃗, τ⃗>` is a premise of Forgettable-Adt as is; the fields need their typings
        -- (`HasTypeY.forgetA`) and the forgettability of their declared types
        -- `T_d.fieldTypes n α⃗ τ⃗ η⃗` in `ext(Γ) ∪ {μ^? ≤ η⃗}`, which
        -- `BC.ExtForgettable.adt_fieldTypes` gives from the ExtForgettable-Adt premises of
        -- `T<α⃗', τ⃗'>` — but the given `chain_forget` may first rewrite the arguments (and unfold
        -- the ADT) before forgetting it: missing, the backward transport of ExtAdtLftForgettable
        -- and of the type-argument forgettability along such a chain. (The `ConsSpine`
        -- decomposition of ChainForgetCons.lean, started at the folded `T<α⃗, τ⃗>` with the
        -- instantiation `η⃗`, gives the fields `chain_forget`s binding parts of `Z`, while
        -- Forgettable-Adt funds the fields of a folded ADT as roots, `Y_k = hidden(v_k)`.)
        sorry
    | bot inner τ => exact .of_chainTransport (.bot inner τ)
    | fnPtr f τs τ_fn τ_fn_0 => exact .of_chainTransport (.fnPtr f τs τ_fn τ_fn_0)
    | ifThenElse s b inner τ_i_0 τ =>
      exact .ifThenElse hD s b τ_i_0 τ (ihs _ (by simp only [Value.ifThenElse.sizeOf_spec]; omega))

end BorrowCheck.LLBCA

end
