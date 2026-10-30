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

/-- `BelowNone` of a sum of budgets. -/
private theorem BelowNone.add {Γ : LftCtx} {Α : BC.LftSet} {A B : Multiset Lifetime}
    (hA : BelowNone Γ Α A.toFinset) (hB : BelowNone Γ Α B.toFinset) :
    BelowNone Γ Α (A + B).toFinset := by
  intro x hx
  rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx) with hx | hx
  case inl => exact hA x (Multiset.mem_toFinset.mpr hx)
  case inr => exact hB x (Multiset.mem_toFinset.mpr hx)

/-- `BelowNone` of a budget covered by `S`. -/
private theorem BelowNone.of_cover {Γ : LftCtx} {Α : BC.LftSet} {S : Finset Lifetime}
    {A : Multiset Lifetime} (h : BelowNone Γ Α S) (hA : ∀ a ∈ A, a ∈ S) :
    BelowNone Γ Α A.toFinset :=
  h.mono fun _ hx => hA _ (Multiset.mem_toFinset.mp hx)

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

/-! ### The binders of a constructor application (ExtForgettable-Cons-Exists)

Forgetting a constructor application at a live `μ^?` may bind its existential lifetimes `γ⃗` to
hidden lifetimes of the budget and assume `μ^? ≤ γ⃗` in its fields; Forgettable-Adt assumes the
same (`cons = true`). The fields are transported in the LLBCα context `Γ ∪ {μ^? ≤ γ⃗}`, which
keeps the hidden lifetimes of `Γ`, and then moved into the field context
`Γ ∪ {μ^? ≤ η⃗} ∪ {μ^? ≤ γ⃗}` of Forgettable-Adt. -/

open Classical in
/-- An extension by constraints `μ^? ≤ γ` with live `γ⃗` kills nothing, hence keeps the frozen
    lifetimes. -/
theorem BC.LftCtx.extend_leEach_frozen {Γ : BC.LftCtx} {μ : Option Lifetime}
    {γs : List Lifetime} (hγ : ∀ γ ∈ γs, γ ∈ Γ.live) :
    (Γ.extend [] (BC.LftOptConstraint.leEach μ γs)).frozen = Γ.frozen := by
  rw [BC.LftCtx.extend_eq_killSet]
  show Finset.filter _ Γ.frozen = _
  apply Finset.filter_true_of_mem
  rintro x - ⟨k, hk, -⟩
  obtain ⟨-, c, hc, -, hdk⟩ := BC.LftCtx.mem_extendKilled.mp hk
  simp only [BC.LftOptConstraint.leEach, List.mem_map] at hc
  obtain ⟨γ, hγ', rfl⟩ := hc
  exact BC.LftDead.some_iff.mp hdk (BC.LftCtx.mem_extendPre_live.mpr (Or.inl (hγ γ hγ')))

/-- `Γ ∪ {μ^? ≤ γ⃗}` is an LLBCα lifetime context with the live, frozen and hidden lifetimes of
    `Γ`, when `μ^?` is not hidden and `γ⃗` are live. Proof-only. -/
theorem LftCtx.exists_extend_leEach (Γ : LftCtx) {μ : Option Lifetime} {γs : List Lifetime}
    (hμ : ∀ a, μ = some a → a ∉ Γ.hidden) (hγ : ∀ γ ∈ γs, γ ∈ (Γ : BC.LftCtx).live) :
    ∃ Γ' : LftCtx, (Γ' : BC.LftCtx) = (Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ γs) ∧
      Γ'.hidden = Γ.hidden ∧ (Γ' : BC.LftCtx).live = (Γ : BC.LftCtx).live := by
  have hC : ∀ c ∈ BC.LftOptConstraint.leEach μ γs, ∃ y, c.longer = some y ∧
      (y ∈ (Γ : BC.LftCtx).live ∨ y ∈ ([] : List Lifetime)) := by
    intro c hc
    simp only [BC.LftOptConstraint.leEach, List.mem_map] at hc
    obtain ⟨γ, hγ', rfl⟩ := hc
    exact ⟨γ, rfl, Or.inl (hγ γ hγ')⟩
  have hlive : ((Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ γs)).live =
      (Γ : BC.LftCtx).live := by
    ext x
    constructor
    · intro hx
      rcases BC.LftCtx.mem_extend_live hx with hx | hx
      case inl => exact hx
      case inr => exact absurd hx List.not_mem_nil
    · intro hx
      exact BC.LftCtx.mem_extend_live_of_longer hC (Or.inl hx)
  refine ⟨⟨(Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ γs), Γ.hidden, ?_, ?_, ?_⟩,
    rfl, rfl, hlive⟩
  · intro x hx
    rw [hlive]
    exact Γ.hiddenLive hx
  · show Γ.hidden ∩ ((Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ γs)).frozen = ∅
    rw [BC.LftCtx.extend_leEach_frozen hγ]
    exact Γ.hiddenFrozen
  · intro c hc hs
    rw [BC.LftCtx.extend_eq_killSet] at hc
    simp only [BC.LftCtx.killSet, Finset.mem_filter] at hc
    rcases BC.LftCtx.mem_extendPre_constraints (u := c.shorter) (v := c.longer) hc.1 with
      h | ⟨⟨c', hc', hs', -⟩, -⟩
    · exact Γ.hiddenConstraints _ h hs
    · simp only [BC.LftOptConstraint.leEach, List.mem_map] at hc'
      obtain ⟨γ, -, rfl⟩ := hc'
      exact absurd hs (hμ _ hs')

/-- The cones of the binder contexts: `Γ ∪ {μ^? ≤ γ⃗}` and `Γ ∪ {μ^? ≤ η⃗ ++ γ⃗}` give no lifetime
    of `E` (covering `η⃗`, `γ⃗`, and above none of which is `μ^?`) a new upper bound, and the
    second weakens the first. -/
theorem ExtConeLe.binders {E : Finset Lifetime} {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {ηs γs : List Lifetime} (hμ : ∀ x ∈ E, ¬ BC.LftLe Γ₀ (some x) μ)
    (hηs : ∀ η ∈ ηs, η ∈ E) (hγs : ∀ γ ∈ γs, γ ∈ E) :
    ExtConeLe E (.ext Γ₀) (.ext (Γ₀.extend [] (BC.LftOptConstraint.leEach μ γs))) ∧
      ExtConeLe E (.ext (Γ₀.extend [] (BC.LftOptConstraint.leEach μ γs)))
        (.ext (Γ₀.extend [] (BC.LftOptConstraint.leEach μ (ηs ++ γs)))) := by
  have hηγ : ∀ x ∈ ηs ++ γs, x ∈ E := fun x hx =>
    (List.mem_append.mp hx).elim (hηs x) (hγs x)
  have h₁ := ExtConeLe.ext_extend_leEach (Γ₀ := Γ₀) hμ hγs
  have h₂ := ExtConeLe.ext_extend_leEach (Γ₀ := Γ₀) hμ hηγ
  have hsat : (Γ₀.extend [] (BC.LftOptConstraint.leEach μ (ηs ++ γs))).SatisfiesList
      (BC.LftOptConstraint.leEach μ γs) := by
    intro c hc
    simp only [BC.LftOptConstraint.leEach, List.mem_map] at hc
    obtain ⟨γ, hγ, rfl⟩ := hc
    exact BC.LftCtx.extend_satisfies_of_mem Γ₀ [] (c := ⟨μ, some γ⟩)
      (by simp only [BC.LftOptConstraint.leEach, List.mem_map, List.mem_append]
          exact ⟨γ, Or.inr hγ, rfl⟩)
  refine ⟨h₁, rfl, rfl, rfl, BC.LftCtx.extend_ctxLe_of_satisfies Γ₀ [] hsat, ?_⟩
  intro x hx δ hδ
  exact (BC.Ctx.Le.self_extend_nil _ _).lftLe (h₂.2.2.2.2 x hx δ hδ)

/-- A `chainForgetExt` whose chain context weakens into the context of its forgettability, under
    the cone condition on its budget, is a `chain_forget` there. -/
theorem chainForgetExt.lift (hD : D.WellFormed) {E : Finset Lifetime} {Γ₀ Γ₁ : BC.LftCtx}
    (hR : ExtConeLe E (.ext Γ₀) (.ext Γ₁)) {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {τ : BC.Value} (hY : ∀ x ∈ Y, x ∈ E)
    (hw : τ.WellFormed D Δ.toBC) (h : chainForgetExt D Δ Γ₀ Γ₁ μ Α Y inside τ) :
    chainForget D Δ (.ext Γ₁) μ Α Y inside τ := by
  obtain ⟨Y₁, X, τ', hle, hch, hxf⟩ := h
  refine ⟨Y₁, X, τ', hle, by simp [BC.ExtLftCtx.ext], ?_, ?_⟩
  · exact hR.chain hD (fun x hx => hY x (Multiset.mem_of_le hle (Multiset.mem_add.mpr
      (Or.inl hx)))) (fun _ _ => Finset.notMem_empty _) (LLBCA.LftSet.Retarget.refl' _) hw hch
  · rw [extCtx_withExists]
    exact hxf

/-- The hypotheses of the transport of a field, moved into `Γ' = Γ ∪ {μ^? ≤ γ⃗}`
    (`LftCtx.exists_extend_leEach`): only the hidden lifetimes are read, and the lifetime
    context weakens under the cone condition. -/
theorem Value.WellFormed.to_binders (hD : D.WellFormed) {Γ Γ' : LftCtx} {E : Finset Lifetime}
    (hle : BC.Ctx.Le Γ Γ') (hcone : ConeOn E Γ Γ') (hH : Γ'.hidden = Γ.hidden)
    (hL : (Γ' : BC.LftCtx).live = (Γ : BC.LftCtx).live)
    (hF : (Γ' : BC.LftCtx).frozen = (Γ : BC.LftCtx).frozen) {v : Value} {Α : BC.LftSet}
    {allowDead : Bool} (hvE : ∀ x ∈ v.hiddenOf, x ∈ E) (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ' Α allowDead :=
  Value.WellFormed.mono_cone hD hle hcone (by rw [hF]) (by rw [hH])
    (fun _ α hd => by
      cases hd with
      | mem hn => exact .mem (by rw [← hL]; exact hn)
      | empty => exact .empty) hvE hwf

theorem HiddenBudget.of_hidden_eq {Γ Γ' : LftCtx} (hH : Γ'.hidden = Γ.hidden)
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} (h : HiddenBudget Γ μ Α Y) :
    HiddenBudget Γ' μ Α Y := by
  unfold HiddenBudget
  rw [hH]
  exact h

theorem TransportSide.of_hidden_eq {Γ Γ' : LftCtx} (hH : Γ'.hidden = Γ.hidden) {v : Value}
    (h : TransportSide Γ v) : TransportSide Γ' v := by
  unfold TransportSide
  rw [hH]
  exact h

/-- **N3 at a constructor application** (`cons = true`): the fields' chains bind parts `Z_k` of
    `Z`, and the constructor application binds its existential lifetimes `γ⃗` (pairwise
    distinct, disjoint from the `Z_k`) when its forgettability is ExtForgettable-Cons-Exists at
    a live `μ^?` (`chainForget.cons_inv_mu`); each field is funded by its own hidden lifetimes,
    which add up to those of the value but its hidden list `η⃗ = own(v)` (hidden-distinctness),
    transported in `Γ ∪ {μ^? ≤ γ⃗}` and moved into the field context
    `Γ ∪ {μ^? ≤ η⃗} ∪ {μ^? ≤ γ⃗}` of Forgettable-Adt binding `γ⃗`, which gives no hidden lifetime
    a new upper bound (`μ^?` is not hidden). -/
theorem ChainTransportW.consAdt (hD : D.WellFormed) {Γ : LftCtx} {T : String} {n : Nat}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime}
    (ih : ∀ i (hi : i < vs.length) (Γ' : LftCtx), ChainTransportW D Δ Γ' vs[i]) :
    ChainTransportW D Δ Γ (.adt T n true αs? τs vs ηs) := by
  intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
  have hwc := Value.WellFormed.toBC_wf hD hwf
  simp only [Value.toBC] at h hwc
  have hwτ : ∀ τ ∈ vs.map Value.toBC, τ.WellFormed D Δ.toBC :=
    (BC.Value.WellFormed.cons_iff.mp hwc).2.2
  obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
  obtain ⟨γs, Zs, hlenZ, hsumZ, hnd, hγT, hcomp⟩ :=
    h.cons_inv_mu hD hwc hlive hΑZ hwτ hnb
  have hlenZ' : Zs.length = vs.length := by simpa using hlenZ
  have hsumZ' : lftBudgetSum Zs ≤ Z := le_trans (Multiset.le_add_left _ _) hsumZ
  have hγZ : ∀ γ ∈ γs, γ ∈ Z := fun γ hγ =>
    Multiset.mem_of_le hsumZ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hγ)))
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
    exact add_le_add hsumH hsumZ'
  have hγsum : (γs : Multiset Lifetime) +
      lftBudgetSum (List.zipWith (· + ·) (vs.map Value.hiddenOf) Zs) ≤ F + Z := by
    unfold lftBudgetSum at hsumZ ⊢
    rw [sum_zipWith_add _ _ (by simp [hlenZ']), add_left_comm]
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
  have hγE : ∀ γ ∈ γs, γ ∈ E := fun γ hγ =>
    Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr (hγZ γ hγ)))
  have hγL : ∀ γ ∈ γs, γ ∈ (Γ : BC.LftCtx).live := fun γ hγ => by
    by_contra hn
    exact hlive γ (hγZ γ hγ) (.mem hn)
  obtain ⟨Γp, hΓp, hHp, hLp⟩ := LftCtx.exists_extend_leEach Γ hb.2.2 hγL
  obtain ⟨hRp, hRt⟩ := ExtConeLe.binders (Γ₀ := (Γ : BC.LftCtx)) hμE hηE hγE
  have hFp : (Γp : BC.LftCtx).frozen = (Γ : BC.LftCtx).frozen := by
    rw [hΓp]
    exact BC.LftCtx.extend_leEach_frozen hγL
  have hleP : BC.Ctx.Le (Γ : BC.LftCtx) (Γp : BC.LftCtx) := by
    rw [hΓp]
    exact BC.Ctx.Le.self_extend_nil _ _
  have hconeP : ConeOn E (Γ : BC.LftCtx) (Γp : BC.LftCtx) := by
    rw [hΓp]
    exact hRp.2.2.2.2
  refine .adt (γs := γs) rfl hd hshape hlenτ.symm hn hlenvs (fun h => absurd h (by simp))
    (fun h => absurd h (by simp)) (fun hne => ?_) (by simp [BC.ExtLftCtx.ext]) rfl hlenY hlenY
    (fun _ => ⟨hsumY, hγsum, fun i hi hi' => ?_⟩) (fun h => absurd h (by simp))
    (fun _ _ _ => le_rfl) (fun i hi hi' _ => ?_)
  · obtain ⟨-, T_d', hd', hlen'⟩ := hγT hne
    obtain rfl := hd.unique hd'
    exact ⟨hlen', hnd⟩
  · have hiZ : i < Zs.length := by omega
    rw [hget i hi hiZ hi']
    exact Multiset.le_add_right _ _
  · have hiZ : i < Zs.length := by omega
    have hiτ : i < (vs.map Value.toBC).length := by simpa using hi
    rw [hget i hi hiZ hi']
    have hci := hcomp i hiτ hiZ
    rw [List.getElem_map] at hci
    have hZi : Zs[i] ≤ Z := le_trans (lftBudgetSum_ge hiZ) hsumZ'
    have hr : Read (.adt T n true αs? τs vs ηs) [.field i] vs[i] :=
      .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
    have hHi : ∀ E' : Finset Lifetime, (∀ x ∈ (Value.adt T n true αs? τs vs ηs).hiddenOf,
        x ∈ E') → ∀ x ∈ vs[i].hiddenOf, x ∈ E' := fun E' hE' =>
      Value.hiddenOf_child_sub (u := .adt T n true αs? τs vs ηs) (e := .field i)
        (List.getElem?_eq_getElem hi) hE'
    have hiE : ∀ x ∈ vs[i].hiddenOf, x ∈ E :=
      hHi E (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hx)))
    have hZiE : ∀ x ∈ Zs[i], x ∈ E := fun x hx =>
      Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_le hZi hx)))
    have hwi := Values.WellFormed.get hwvs i hi
    have hcp : chainForget D Δ (.ext (Γp : BC.LftCtx)) μ Α Zs[i] inside vs[i].toBC := by
      rw [hΓp]
      exact chainForgetExt.lift hD hRp hZiE
        (hwτ _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)) hci
    have hf := ih i hi Γp μ Α Αw S vs[i].hiddenOf Zs[i] inside allowDead
      (Value.WellFormed.to_binders hD hleP hconeP hHp hLp hFp hiE hwi) (hret.ctxLe hleP)
      (fun a ha => by
        rcases Multiset.mem_add.mp ha with ha | ha
        case inl => exact hHi S hH a ha
        case inr => exact hS a (Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_le hZi ha))))
      (hHi S hH) (fun a ha => by
        rw [hHp]
        exact hHH a (by
          have := hHi ((Value.adt T n true αs? τs vs ηs).hiddenOf.toFinset)
            (fun x hx => Multiset.mem_toFinset.mpr hx) a ha
          exact Multiset.mem_toFinset.mp this))
      ((hb.mono hZi).of_cone hHp (fun x hx => hconeP x (hZiE x (Multiset.mem_toFinset.mp hx))))
      ((hBv.mono fun _ hx => hHi _ (fun x hx => Multiset.mem_toFinset.mpr hx) _
          (Multiset.mem_toFinset.mp hx)).of_cone
        (fun x hx => hconeP x (hiE x (Multiset.mem_toFinset.mp hx))))
      ((hside.read hr).of_hidden_eq hHp)
      (Multiset.sub_le_self _ _) (hdist.read hr) hcp
    rw [hΓp] at hf
    have hf' := Forgettable.mono_cone hD hf hRt (LLBCA.LftSet.Retarget.refl' _)
      (fun a ha => by
        rcases Multiset.mem_add.mp ha with ha | ha
        case inl => exact hiE a ha
        case inr => exact hZiE a ha) hiE ⟨_, _, _, hwi⟩
    have heq : (((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
        (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs)).withConsumed
        (if true = true then ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
          (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs)).consumed
          else ∅)) =
        .ext ((Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ (ηs ++ γs))) := by
      rw [BC.ExtLftCtx.extendC_leEach_union]
      simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withConsumed,
        BC.ExtLftCtx.ext]
    rw [heq]
    exact hf'

/-- The conclusion of `HasTypeY.forgetA`. Proof-only. -/
abbrev ForgetAConcl (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Γe : BC.ExtLftCtx)
    (Αt : BC.LftSet) (Y U : Multiset Lifetime) (v : Value) (τ : BC.Value) : Prop :=
  Γe.ctx = (Γ : BC.LftCtx) → Γe.exists = ∅ →
    (∀ (Γ' : LftCtx) (w : Value), sizeOf w ≤ sizeOf v → ChainTransportW D Δ Γ' w) →
    ∀ (μ : Option Lifetime) (Α Αw : BC.LftSet) (S : Finset Lifetime) (Z : Multiset Lifetime)
      (inside allowDead : Bool),
      v.WellFormed D Δ Γ Αw allowDead → AlphaRetargetHidden Γ S Αw Α →
      AlphaRetargetHidden Γ S Αt Α → (∀ a ∈ Y + Z, a ∈ S) → (∀ a ∈ v.hiddenOf, a ∈ S) →
      HiddenBudgetB Γ μ Α Z → BelowNone Γ Α S → (∀ γ ∈ Y, γ ∈ Γ.hidden) → TransportSide Γ v →
      v.HiddenDistinct → U ≤ Y → (∀ a ∈ S, a ∈ Γ.hidden) →
      chainForget D Δ (.ext Γ) μ Α Z inside τ → v.hiddenOf ≤ Y + Z →
      Forgettable D Δ (.ext Γ) μ Α (Y + Z) inside v

/-- The content of a cyclic mutable borrow forgotten from a typing `v_c ≤ τ` at `∅` funded by
    its own hidden lifetimes (its stored typing, or the content premise of
    HasType-CyclicMutableBorrow) and a `chain_forget` of `τ` at the borrow's dead lifetime `β` in
    the index `Α_c` of the cyclic pair (`HasTypeY.forgetA` at `Z`). Proof-only. -/
private theorem forgetA_cmbContent {Γ : LftCtx} {v_c : Value} {τ : BC.Value}
    {β : Option Lifetime} {Α_c : BC.LftSet} {Z : Multiset Lifetime}
    (hfa : ForgetAConcl D Δ Γ (.ext Γ) ∅ v_c.hiddenOf v_c.hiddenOf v_c τ)
    (hA : ∀ (Γ' : LftCtx) (w : Value), sizeOf w ≤ sizeOf v_c → ChainTransportW D Δ Γ' w)
    (hwf : v_c.WellFormed D Δ Γ Α_c true) (hβH : ∀ a, β = some a → a ∉ Γ.hidden)
    (hHH : ∀ a ∈ v_c.hiddenOf, a ∈ Γ.hidden) (hZH : ∀ a ∈ Z, a ∈ Γ.hidden)
    (hside : TransportSide Γ v_c) (hdist : v_c.HiddenDistinct)
    (hc : chainForget D Δ (.ext Γ) β Α_c Z true τ) :
    Forgettable D Δ (.ext Γ) β Α_c (v_c.hiddenOf + Z) true v_c := by
  let S' : Finset Lifetime := (v_c.hiddenOf + Z).toFinset
  have hSH : ∀ a ∈ S', a ∈ Γ.hidden := fun a ha => by
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
    case inl => exact hHH a ha
    case inr => exact hZH a ha
  -- the binder-form index condition of the content, split into its state part (the hidden
  -- lifetimes of the content) and its chain part (the budget `Z` of the `chain_forget`)
  by_cases hΑcS : BelowNone Γ Α_c v_c.hiddenOf.toFinset
  case neg =>
    -- TODO(exadt-w4): Q5 residual, state part. `HasTypeY.forgetA` at the content in the
    -- index `Α_c` of the cyclic pair needs no hidden lifetime of the content below a
    -- lifetime of `Α_c` (`BelowNone Γ Α_c hidden(v_c)`). It holds when `Α_c` is free of
    -- hidden lifetimes (`BelowNone.of_not_hidden`); `Α_c` may hold the hidden lifetime `e`
    -- of an enclosing shared loan of a folded value (session 31 Q2), and nothing keeps the
    -- retained lists, cyclic-borrow budgets and hidden lists of the content from being
    -- below `e` (candidate invariant I5, `exadt-budget-questions.md`; its shape (B), the
    -- folded value inside `v_c`, is open: documented gap, owner decision).
    sorry
  by_cases hΑcZ : BelowNone Γ Α_c Z.toFinset
  case neg =>
    -- TODO(exadt-w4): Q5, chain part. The budget `Z` of the `chain_forget` must also be below
    -- no lifetime of `Α_c`. Trivial for a binding-free chain (`Z = 0`, D-PROV P1); since
    -- D-PROV P2(a) the typing chain of HasType-CyclicMutableBorrow is not part of `Z`, and a
    -- binding `Z` comes only from P3 (`Forgettable.mutBorrow_of_resBorrow`) or from the
    -- binding ARL Tail residual of D-PROV P2, both open.
    sorry
  have hΑc : BelowNone Γ Α_c S' := fun x hx => by
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hx) with hx | hx
    case inl => exact hΑcS x (Multiset.mem_toFinset.mpr hx)
    case inr => exact hΑcZ x (Multiset.mem_toFinset.mpr hx)
  exact hfa rfl rfl hA β Α_c Α_c S' Z true true hwf
    (.of_kept fun _ hγ => Or.inr hγ) (.of_kept fun _ hγ => absurd hγ (Finset.notMem_empty _))
    (fun a ha => Multiset.mem_toFinset.mpr ha)
    (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha)))
    ⟨hZH, hΑcZ, hβH⟩ hΑc hHH hside hdist le_rfl hSH hc (Multiset.le_add_right _ _)

/-- `HasTypeY.forgetA` for a value of size at most `n`, given it for the smaller values in every
    lifetime context (the fields of a constructor application binding its existential
    lifetimes are transported in `Γ ∪ {μ^? ≤ γ⃗}`). -/
private theorem HasTypeY.forgetA_step (hD : D.WellFormed) (n : Nat)
    (ihn : ∀ (Γ' : LftCtx) {Γe' : BC.ExtLftCtx} {Αt' : BC.LftSet} {Y' U' : Multiset Lifetime}
      {w : Value} {τ' : BC.Value}, sizeOf w < n → HasTypeY D Δ Γe' Αt' Y' U' w τ' →
      ForgetAConcl D Δ Γ' Γe' Αt' Y' U' w τ')
    {Γ : LftCtx} {Γe : BC.ExtLftCtx} {Αt : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value} (h : HasTypeY D Δ Γe Αt Y U v τ) :
    sizeOf v < n + 1 → ForgetAConcl D Δ Γ Γe Αt Y U v τ := by
  induction h with
  | exact htgt hfund _ =>
    intro _ _ _ hA μ Α Αw S Z inside allowDead hwf hret _ hS hH hb hBS _ hside hdist hUY hSH hc _
    subst htgt
    exact hA Γ _ le_rfl μ Α Αw S _ Z inside allowDead hwf hret hS hH
      (fun a ha => hSH a (hH a ha)) hb (hBS.of_cover hH) hside hfund hdist hc
  | @tail Γe Αt Y U Y₁ U₁ Y₂ v τ τ' hty hch hY _ hU₁ _ _ _ ih =>
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc hvYZ
    have hY₂le : Y₂ ≤ Y := le_trans (Multiset.le_add_left _ _) hY
    have hY₂ : ∀ γ ∈ Y₂, γ ∈ Γ.hidden := fun γ hγ => hYH γ (Multiset.mem_of_le hY₂le hγ)
    have hY₁ : ∀ γ ∈ Y₁, γ ∈ Γ.hidden := fun γ hγ =>
      hYH γ (Multiset.mem_of_le (le_trans (Multiset.le_add_right _ _) hY) hγ)
    have hY₁le : Y₁ ≤ Y := le_trans (Multiset.le_add_right _ _) hY
    have hY₂' : Y₂ ≤ Y - Y₁ := le_tsub_of_add_le_left hY
    have hrest : ∀ γ ∈ Y - Y₁, γ ∈ Γ.hidden := fun γ hγ =>
      hYH γ (Multiset.mem_of_le (Multiset.sub_le_self _ _) hγ)
    have heq : Y₁ + (Y - Y₁ + Z) = Y + Z := by
      rw [← add_assoc, add_tsub_cancel_of_le hY₁le]
    have hc' := (chainForget.prepend ((hch.toExt hctx hx).change_alpha_core hrett
      (fun a ha => hS a (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hY₂le ha))))) hc).mono_budget
      (add_le_add hY₂' le_rfl)
    have hf := ih hsz hctx hx hA μ Α Αw S (Y - Y₁ + Z) inside allowDead hwf hret hrett
      (fun a ha => hS a (by rw [← heq]; exact ha)) hH
      (hb.add hrest (hBS.of_cover fun a ha => hS a (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha))))) hBS hY₁
      hside hdist hU₁ hSH hc' (by rw [heq]; exact hvYZ)
    rw [heq] at hf
    exact hf
  | @tuple Γe Αt Y U source target vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs
      hall ih =>
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc hvYZ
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
      exact ih i hi hiτ hiY hiU (lt_of_le_of_lt (le_of_lt (by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.tuple.sizeOf_spec]
          omega)) hsz) (by simpa [BC.ExtLftCtx.withConsumed] using hctx)
        (by simpa [BC.ExtLftCtx.withConsumed] using hx)
        (fun Γ' w hw' => hA Γ' w (le_trans hw' (le_of_lt (by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.tuple.sizeOf_spec]
          omega))))
        μ Α Αw S Zs[i] inside allowDead (Values.WellFormed.get hwf i hi) hret hrett
        (fun a ha => hS a (Multiset.mem_of_le hYZi ha))
        (fun a ha => hH a (Multiset.mem_of_le hHi ha)) (hb.mono hZi) hBS
        (fun γ hγ => hYH γ (Multiset.mem_of_le hYi hγ)) (hside.read hr)
        (hdist.read hr) (hUs i hiU hiY) hSH (hcomp i hiτ hiZ)
        ((hfund i hi hiY).trans (Multiset.le_add_right _ _))
  | @cons Γe Αt Y U source target T c αs? τs υs ηs τs' Ys Us hsrc htgt hlenτ' hlenY hsum hfund
      hlenU hsumU hUs hall _ =>
    -- the fields, with the existential lifetimes `γ⃗` the forgettability of the constructor
    -- application binds, are transported in `Γ ∪ {μ^? ≤ γ⃗}` (smaller values: `ihn`)
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hcf _
    subst hsrc htgt
    have hty : HasTypeY D Δ Γe Αt Y U (.adt T c true αs? τs υs ηs) (.cons T c τs τs') :=
      .cons rfl rfl hlenτ' hlenY hsum hfund hlenU hsumU hUs hall
    have hwc : (BC.Value.cons T c τs τs').WellFormed D Δ.toBC :=
      (hty.toChain hx).wf_fwd hD (Value.WellFormed.toBC_wf hD hwf)
    have hwτ : ∀ τ ∈ τs', τ.WellFormed D Δ.toBC := (BC.Value.WellFormed.cons_iff.mp hwc).2.2
    obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
    obtain ⟨γs, Zs, hlenZ, hsumZ, hnd, hγT, hcomp⟩ := hcf.cons_inv_mu hD hwc hlive hΑZ hwτ hnb
    have hsumZ' : lftBudgetSum Zs ≤ Z := le_trans (Multiset.le_add_left _ _) hsumZ
    have hγZ : ∀ γ ∈ γs, γ ∈ Z := fun γ hγ =>
      Multiset.mem_of_le hsumZ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hγ)))
    obtain ⟨⟨T_d, hd, hshape, _, hlenτ, hn, _, hfl⟩, hwvs, _⟩ := hwf
    have hlenvs : υs.length = (T_d.ctor c).fields.length := by
      have := (hfl _ rfl).1
      simpa only [BC.TypeDecl.fieldTypes, List.length_map] using this
    have hlenYZ : (List.zipWith (· + ·) Ys Zs).length = υs.length := by
      simp [hlenY, hlenZ, hlenτ']
    have hget : ∀ i (hiY : i < Ys.length) (hiZ : i < Zs.length)
        (hi : i < (List.zipWith (· + ·) Ys Zs).length),
        (List.zipWith (· + ·) Ys Zs)[i] = Ys[i] + Zs[i] :=
      fun i _ _ _ => List.getElem_zipWith ..
    have hsum' : lftBudgetSum (List.zipWith (· + ·) Ys Zs) ≤ Y + Z := by
      unfold lftBudgetSum at hsum hsumZ' ⊢
      rw [sum_zipWith_add Ys Zs (by omega)]
      exact add_le_add hsum hsumZ'
    have hγsum : (γs : Multiset Lifetime) + lftBudgetSum (List.zipWith (· + ·) Ys Zs) ≤ Y + Z := by
      unfold lftBudgetSum at hsum hsumZ ⊢
      rw [sum_zipWith_add Ys Zs (by omega), add_left_comm]
      exact add_le_add hsum hsumZ
    have hμS : ∀ x ∈ S, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ :=
      fun x hx => LftCtx.not_le_of_hidden (hSH x hx) hb.2.2
    have hηS : ∀ η ∈ ηs, η ∈ S := fun η hη => hH η (by
      simp only [Value.hiddenOf, Value.hiddenAdt, Multiset.mem_add, Finset.mem_val,
        Finset.mem_union, List.mem_toFinset]
      exact Or.inl (Or.inr hη))
    have hγS : ∀ γ ∈ γs, γ ∈ S := fun γ hγ =>
      hS γ (Multiset.mem_add.mpr (Or.inr (hγZ γ hγ)))
    have hγL : ∀ γ ∈ γs, γ ∈ (Γ : BC.LftCtx).live := fun γ hγ => by
      by_contra hn'
      exact hlive γ (hγZ γ hγ) (.mem hn')
    obtain ⟨Γp, hΓp, hHp, hLp⟩ := LftCtx.exists_extend_leEach Γ hb.2.2 hγL
    obtain ⟨hRp, hRt⟩ := ExtConeLe.binders (Γ₀ := (Γ : BC.LftCtx)) hμS hηS hγS
    have hFp : (Γp : BC.LftCtx).frozen = (Γ : BC.LftCtx).frozen := by
      rw [hΓp]
      exact BC.LftCtx.extend_leEach_frozen hγL
    have hleP : BC.Ctx.Le (Γ : BC.LftCtx) (Γp : BC.LftCtx) := by
      rw [hΓp]
      exact BC.Ctx.Le.self_extend_nil _ _
    have hconeP : ConeOn S (Γ : BC.LftCtx) (Γp : BC.LftCtx) := by
      rw [hΓp]
      exact hRp.2.2.2.2
    refine .adt (γs := γs) rfl hd hshape hlenτ.symm hn hlenvs (fun h => absurd h (by simp))
      (fun h => absurd h (by simp)) (fun hne => ?_) (by simp [BC.ExtLftCtx.ext]) rfl hlenYZ
      hlenYZ (fun _ => ⟨hsum', hγsum, fun i hi hi' => ?_⟩) (fun h => absurd h (by simp))
      (fun _ _ _ => le_rfl) (fun i hi hi' _ => ?_)
    · obtain ⟨-, T_d', hd', hlen'⟩ := hγT hne
      obtain rfl := hd.unique hd'
      exact ⟨hlen', hnd⟩
    · have hiY : i < Ys.length := by omega
      have hiZ : i < Zs.length := by omega
      rw [hget i hiY hiZ hi']
      exact le_trans (hfund i hi hiY) (Multiset.le_add_right _ _)
    · have hiY : i < Ys.length := by omega
      have hiZ : i < Zs.length := by omega
      have hiU : i < Us.length := by omega
      have hiτ : i < τs'.length := by omega
      rw [hget i hiY hiZ hi']
      have hZi : Zs[i] ≤ Z := le_trans (lftBudgetSum_ge hiZ) hsumZ'
      have hYi : Ys[i] ≤ Y := le_trans (lftBudgetSum_ge hiY) hsum
      have hYZi : Ys[i] + Zs[i] ≤ Y + Z := add_le_add hYi hZi
      have hr : Read (.adt T c true αs? τs υs ηs) [.field i] υs[i] :=
        .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
      have hHi : ∀ x ∈ υs[i].hiddenOf, x ∈ S :=
        Value.hiddenOf_child_sub (u := .adt T c true αs? τs υs ηs) (e := .field i)
          (List.getElem?_eq_getElem hi) hH
      have hlt : sizeOf υs[i] < sizeOf (Value.adt T c true αs? τs υs ηs) := by
        have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.adt.sizeOf_spec]
        omega
      have hwi := Values.WellFormed.get hwvs i hi
      -- the field's typing, moved into `Γ ∪ {μ^? ≤ γ⃗}`
      have htyi := hall i hi hiτ hiY hiU
      have hRi : ExtConeLe S
          (Γe.withConsumed (Γe.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Us i).toFinset))
          ⟨(Γp : BC.LftCtx), ∅, (Γe.withConsumed
            (Γe.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Us i).toFinset)).consumed⟩ :=
        ⟨by simpa [BC.ExtLftCtx.withConsumed] using hx, rfl, rfl,
          by simpa [BC.ExtLftCtx.withConsumed, hctx] using hleP,
          by simpa [BC.ExtLftCtx.withConsumed, hctx] using hconeP⟩
      have htyp := HasTypeY.mono_cone hD htyi hRi (LLBCA.LftSet.Retarget.refl' _) (hUs i hiU hiY)
        (fun x hx => hS x (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hYi hx))))
        hHi ⟨_, _, _, hwi⟩
      have hcp : chainForget D Δ (.ext (Γp : BC.LftCtx)) μ Α Zs[i] inside τs'[i] := by
        rw [hΓp]
        exact chainForgetExt.lift hD hRp (fun x hx => hS x (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_of_le hZi hx)))) (hwτ _ (List.getElem_mem hiτ))
          (hcomp i hiτ hiZ)
      have hf := ihn Γp (by omega) htyp rfl rfl
        (fun Γ' w hw' => hA Γ' w (le_trans hw' (le_of_lt hlt)))
        μ Α Αw S Zs[i] inside allowDead
        (Value.WellFormed.to_binders hD hleP hconeP hHp hLp hFp hHi hwi) (hret.ctxLe hleP)
        (hrett.ctxLe hleP) (fun a ha => hS a (Multiset.mem_of_le hYZi ha)) hHi
        ((hb.mono hZi).of_cone hHp (fun x hx => hconeP x (hS x (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_of_le hZi (Multiset.mem_toFinset.mp hx)))))))
        (hBS.of_cone hconeP) (fun γ hγ => by
          rw [hHp]
          exact hYH γ (Multiset.mem_of_le hYi hγ)) ((hside.read hr).of_hidden_eq hHp)
        (hdist.read hr) (hUs i hiU hiY) (fun a ha => by
          rw [hHp]
          exact hSH a ha) hcp ((hfund i hi hiY).trans (Multiset.le_add_right _ _))
      rw [hΓp] at hf
      have hf' := Forgettable.mono_cone hD hf hRt (LLBCA.LftSet.Retarget.refl' _)
        (fun a ha => hS a (Multiset.mem_of_le hYZi ha)) hHi ⟨_, _, _, hwi⟩
      have heq : (((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
          (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs)).withConsumed
          (if true = true then ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
            (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs)).consumed
            else ∅)) =
          .ext ((Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ (ηs ++ γs))) := by
        rw [BC.ExtLftCtx.extendC_leEach_union]
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withConsumed,
          BC.ExtLftCtx.ext]
      rw [heq]
      exact hf'
  | @fold Γe Αt Y U source target T T_d c αs? αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα
      hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY hsum hfund hlenU hsumU hUs
      hdisjU hall _ =>
    -- as HasType-Cons, the fields following the instantiated field types `σ(field_k)` of the
    -- folded type (`chainForget.spine_inv_mu` from the folded `T⟨α⃗'⟩⟨τ⃗'⟩` at `η⃗`)
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hcf _
    subst hsrc htgt
    have hty : HasTypeY D Δ Γe Αt Y U (.adt T c true αs? τs υs ηs)
        (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
      .fold rfl rfl hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY hsum
        hfund hlenU hsumU hUs hdisjU hall
    have hwa : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) τs').WellFormed D Δ.toBC :=
      (hty.toChain hx).wf_fwd hD (Value.WellFormed.toBC_wf hD hwf)
    obtain ⟨⟨T_d', hd', hshape, _, hlenτs, _, _, _⟩, hwvs, _⟩ := hwf
    obtain rfl := hd.unique hd'
    have hlenτf : τf.length = υs.length := by
      rw [← hσ]
      simp only [BC.TypeDecl.fieldTypes, List.length_map]
      exact hlenυ.symm
    have hwτf : ∀ τ ∈ τf, τ.WellFormed D Δ.toBC := by
      intro τ hτ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
      have hkυ : k < υs.length := by omega
      exact ((hall k hkυ hk (by omega) (by omega)).toChain
        (by simpa [BC.ExtLftCtx.withConsumed] using hx)).wf_fwd hD
        (Value.WellFormed.toBC_wf hD (Values.WellFormed.get hwvs k hkυ))
    have hspine : ConsSpine D T c (.adt T (αs'.map BC.LftVar.ofOpt) τs') τf :=
      .adt rfl hd hn (by simpa using hlenη) hσ.symm
    obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
    obtain ⟨γs, Zs, hlenZ, hsumZ, hnd, hγT, hcomp⟩ :=
      hcf.spine_inv_mu hD hspine hwa hlive hΑZ hwτf hnb
    have hsumZ' : lftBudgetSum Zs ≤ Z := le_trans (Multiset.le_add_left _ _) hsumZ
    have hsumY : lftBudgetSum Ys ≤ Y := le_trans (Multiset.le_add_left _ _) hsum
    have hγZ : ∀ γ ∈ γs, γ ∈ Z := fun γ hγ =>
      Multiset.mem_of_le hsumZ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hγ)))
    have hlenYZ : (List.zipWith (· + ·) Ys Zs).length = υs.length := by
      simp [hlenY, hlenZ, hlenτf]
    have hget : ∀ i (hiY : i < Ys.length) (hiZ : i < Zs.length)
        (hi : i < (List.zipWith (· + ·) Ys Zs).length),
        (List.zipWith (· + ·) Ys Zs)[i] = Ys[i] + Zs[i] :=
      fun i _ _ _ => List.getElem_zipWith ..
    have hsum' : lftBudgetSum (List.zipWith (· + ·) Ys Zs) ≤ Y + Z := by
      unfold lftBudgetSum at hsumY hsumZ' ⊢
      rw [sum_zipWith_add Ys Zs (by omega)]
      exact add_le_add hsumY hsumZ'
    have hγsum : (γs : Multiset Lifetime) + lftBudgetSum (List.zipWith (· + ·) Ys Zs) ≤ Y + Z := by
      unfold lftBudgetSum at hsumY hsumZ ⊢
      rw [sum_zipWith_add Ys Zs (by omega), add_left_comm]
      exact add_le_add hsumY hsumZ
    have hμS : ∀ x ∈ S, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ :=
      fun x hx => LftCtx.not_le_of_hidden (hSH x hx) hb.2.2
    have hηS : ∀ η ∈ ηs, η ∈ S := fun η hη => hH η (by
      simp only [Value.hiddenOf, Value.hiddenAdt, Multiset.mem_add, Finset.mem_val,
        Finset.mem_union, List.mem_toFinset]
      exact Or.inl (Or.inr hη))
    have hγS : ∀ γ ∈ γs, γ ∈ S := fun γ hγ =>
      hS γ (Multiset.mem_add.mpr (Or.inr (hγZ γ hγ)))
    have hγL : ∀ γ ∈ γs, γ ∈ (Γ : BC.LftCtx).live := fun γ hγ => by
      by_contra hn'
      exact hlive γ (hγZ γ hγ) (.mem hn')
    obtain ⟨Γp, hΓp, hHp, hLp⟩ := LftCtx.exists_extend_leEach Γ hb.2.2 hγL
    obtain ⟨hRp, hRt⟩ := ExtConeLe.binders (Γ₀ := (Γ : BC.LftCtx)) hμS hηS hγS
    have hFp : (Γp : BC.LftCtx).frozen = (Γ : BC.LftCtx).frozen := by
      rw [hΓp]
      exact BC.LftCtx.extend_leEach_frozen hγL
    have hleP : BC.Ctx.Le (Γ : BC.LftCtx) (Γp : BC.LftCtx) := by
      rw [hΓp]
      exact BC.Ctx.Le.self_extend_nil _ _
    have hconeP : ConeOn S (Γ : BC.LftCtx) (Γp : BC.LftCtx) := by
      rw [hΓp]
      exact hRp.2.2.2.2
    refine .adt (γs := γs) rfl hd hshape hlenτs.symm hn hlenυ (fun h => absurd h (by simp))
      (fun h => absurd h (by simp)) (fun hne => ?_) (by simp [BC.ExtLftCtx.ext]) rfl hlenYZ
      hlenYZ (fun _ => ⟨hsum', hγsum, fun i hi hi' => ?_⟩) (fun h => absurd h (by simp))
      (fun _ _ _ => le_rfl) (fun i hi hi' _ => ?_)
    · obtain ⟨-, T_d', hd', hlen'⟩ := hγT hne
      obtain rfl := hd.unique hd'
      exact ⟨hlen', hnd⟩
    · have hiY : i < Ys.length := by omega
      have hiZ : i < Zs.length := by omega
      rw [hget i hiY hiZ hi']
      exact le_trans (hfund i hi hiY) (Multiset.le_add_right _ _)
    · have hiY : i < Ys.length := by omega
      have hiZ : i < Zs.length := by omega
      have hiU : i < Us.length := by omega
      have hiτ : i < τf.length := by omega
      rw [hget i hiY hiZ hi']
      have hZi : Zs[i] ≤ Z := le_trans (lftBudgetSum_ge hiZ) hsumZ'
      have hYi : Ys[i] ≤ Y := le_trans (lftBudgetSum_ge hiY) hsumY
      have hYZi : Ys[i] + Zs[i] ≤ Y + Z := add_le_add hYi hZi
      have hr : Read (.adt T c true αs? τs υs ηs) [.field i] υs[i] :=
        .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)
      have hHi : ∀ x ∈ υs[i].hiddenOf, x ∈ S :=
        Value.hiddenOf_child_sub (u := .adt T c true αs? τs υs ηs) (e := .field i)
          (List.getElem?_eq_getElem hi) hH
      have hlt : sizeOf υs[i] < sizeOf (Value.adt T c true αs? τs υs ηs) := by
        have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.adt.sizeOf_spec]
        omega
      have hwi := Values.WellFormed.get hwvs i hi
      -- the field's typing, moved into `Γ ∪ {μ^? ≤ γ⃗}`
      have htyi := hall i hi hiτ hiY hiU
      have hRi : ExtConeLe S
          (Γe.withConsumed (Γe.consumed ∪ (lftBudgetSumExcept Us i).toFinset))
          ⟨(Γp : BC.LftCtx), ∅, (Γe.withConsumed
            (Γe.consumed ∪ (lftBudgetSumExcept Us i).toFinset)).consumed⟩ :=
        ⟨by simpa [BC.ExtLftCtx.withConsumed] using hx, rfl, rfl,
          by simpa [BC.ExtLftCtx.withConsumed, hctx] using hleP,
          by simpa [BC.ExtLftCtx.withConsumed, hctx] using hconeP⟩
      have htyp := HasTypeY.mono_cone hD htyi hRi (LLBCA.LftSet.Retarget.refl' _) (hUs i hiU hiY)
        (fun x hx => hS x (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le hYi hx))))
        hHi ⟨_, _, _, hwi⟩
      have hcp : chainForget D Δ (.ext (Γp : BC.LftCtx)) μ Α Zs[i] inside τf[i] := by
        rw [hΓp]
        exact chainForgetExt.lift hD hRp (fun x hx => hS x (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_of_le hZi hx)))) (hwτf _ (List.getElem_mem hiτ))
          (hcomp i hiτ hiZ)
      have hf := ihn Γp (by omega) htyp rfl rfl
        (fun Γ' w hw' => hA Γ' w (le_trans hw' (le_of_lt hlt)))
        μ Α Αw S Zs[i] inside allowDead
        (Value.WellFormed.to_binders hD hleP hconeP hHp hLp hFp hHi hwi) (hret.ctxLe hleP)
        (hrett.ctxLe hleP) (fun a ha => hS a (Multiset.mem_of_le hYZi ha)) hHi
        ((hb.mono hZi).of_cone hHp (fun x hx => hconeP x (hS x (Multiset.mem_add.mpr
          (Or.inr (Multiset.mem_of_le hZi (Multiset.mem_toFinset.mp hx)))))))
        (hBS.of_cone hconeP) (fun γ hγ => by
          rw [hHp]
          exact hYH γ (Multiset.mem_of_le hYi hγ)) ((hside.read hr).of_hidden_eq hHp)
        (hdist.read hr) (hUs i hiU hiY) (fun a ha => by
          rw [hHp]
          exact hSH a ha) hcp ((hfund i hi hiY).trans (Multiset.le_add_right _ _))
      rw [hΓp] at hf
      have hf' := Forgettable.mono_cone hD hf hRt (LLBCA.LftSet.Retarget.refl' _)
        (fun a ha => hS a (Multiset.mem_of_le hYZi ha)) hHi ⟨_, _, _, hwi⟩
      have heq : (((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
          (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs)).withConsumed
          (if true = true then ((BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
            (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs)).consumed
            else ∅)) =
          .ext ((Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ (ηs ++ γs))) := by
        rw [BC.ExtLftCtx.extendC_leEach_union]
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withConsumed,
          BC.ExtLftCtx.ext]
      rw [heq]
      exact hf'
  | @cyclicMutBorrow Γe Αt Y U Y₂ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hsrc
      htgt hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc hty ih =>
    -- D-PROV P2(a): Forgettable-CyclicMutableBorrow directly, the content forgotten from the
    -- rule's own content premise `has_type(v_c, τ'_c)` with the content part of the target's
    -- `chain_forget` (so the typing chain `τ_c ≤* τ'_c`, which binds `Y₂`, is not prepended to
    -- the content's chain), and that chain used only in the kill chain
    -- `τ_c ≤* τ'_c ≤* τ'_p ≤ τ_p` (budget `Y₂ ⊎ Z`)
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc _
    subst hsrc htgt
    obtain ⟨Γc, Xc, Cc⟩ := Γe
    simp only at hctx hx
    subst hctx hx
    have hαd : BC.LftDead (Γ : BC.LftCtx) α := hwf.2.1
    have hβd : BC.LftDead (Γ : BC.LftCtx) β := hαd.leDead hge
    have hαH : ∀ a, α = some a → a ∉ Γ.hidden := fun a ha hah =>
      LftCtx.not_dead_of_hidden hah (ha ▸ hαd)
    have hβH : ∀ a, β = some a → a ∉ Γ.hidden := fun a ha hah =>
      LftCtx.not_dead_of_hidden hah (ha ▸ hβd)
    have hfull : Chain D Δ ⟨Γ, ∅, Cc⟩ U Αt .regular
        (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).toBC (.mutBorrow β τ'_p τ'_c) :=
      (HasTypeY.cyclicMutBorrow (Y := Y) rfl rfl hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch
        hnfc_c hnfc hty).toChain rfl
    have hwimg : (BC.Value.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC := by
      simpa only [Value.toBC] using Value.WellFormed.toBC_wf hD hwf
    have hw : (BC.Value.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC :=
      (hfull.toExt rfl rfl).wf_fwd hD (by simpa only [Value.toBC] using hwimg)
    -- the kill chain
    have hkill := chainForget.mutBorrow_kill hD hc hw (budget_hidden_kill hb.1 hβH)
    rw [BC.ExtLftCtx.kill_ext, BC.LftCtx.kill_eq_of_dead hβd] at hkill
    have hchE : Chain D Δ (.ext Γ) Y₂ ∅ .regular τ_c τ'_c := hch.toExt rfl rfl
    have hpE : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_p τ_p := hp.unseal
    have hkillAll : Chain D Δ (.ext Γ) (Y₂ + Z) ∅ .regular τ_c τ_p :=
      Chain.append hchE (hkill.snoc hpE) (fun γ => by simp [Multiset.count_add])
    -- the content
    have hlt : sizeOf v_c <
        sizeOf (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) := by
      simp only [Value.cyclicMutBorrow.sizeOf_spec]
      omega
    have hle : v_c.hiddenOf ≤
        (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).hiddenOf := by
      simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
    have hr : Read (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) [.cycle] v_c :=
      .cyclicMutBorrow rfl rfl (.base rfl rfl)
    have hnbα : ∀ x ∈ Z, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) α :=
      fun x hx => LftCtx.not_le_of_hidden (hb.1 x hx) hαH
    have hc₀ : chainForget D Δ (.ext Γ) β (BC.LftSet.filterLe (Γ : BC.LftCtx) β Α) Z true
        τ'_c :=
      chainForget.mutBorrow_content hD _ (fun _ hy => hy) hc hw
        (fun x hx => LftCtx.not_le_of_hidden (hb.1 x hx) hβH)
    have hwc : τ'_c.WellFormed D Δ.toBC := (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2.1
    have hc₁ := chainForget.le_mu hD hwc hge hnbα hc₀
    have hcc : chainForget D Δ (.ext Γ) α Α_c Z true τ'_c :=
      hc₁.change_alpha_core (S := Z.toFinset)
        (.of_kept fun _ hy => Or.inl (BC.LftSet.dead_of_mem_filterLe hβd hy))
        (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
        (fun a ha => Multiset.mem_toFinset.mpr ha)
    have hfb := forgetA_cmbContent (ih (by omega))
      (fun Γ' w hw' => hA Γ' w (le_trans hw' hlt.le)) hwf.2.2.2.1 hαH
      (fun γ hγ => hH γ (Multiset.mem_of_le hle hγ) |> hSH γ) hb.1 (hside.read hr)
      (hdist.read hr) hcc
    have hY₂Y : Y₂ ≤ Y := le_trans hY₂U hUY
    exact .cyclicMutBorrow rfl (add_le_add hY₂Y le_rfl) (by simp [BC.ExtLftCtx.ext]) hkillAll
      (hfb.mono_budget (add_le_add le_rfl (Multiset.le_add_left Z Y)))
  | @mutBorrow Γe Αt Y U Y_c U_c source target ℓ α₀ α β τ_p_0 τ_p τ'_p τ'_c v_c hsrc htgt hαβ
      _ hsub _ _ hYc _ hUcY _ hty ih =>
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc hvYZ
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
    have heq : Y_c + (Y - Y_c + Z) = Y + Z := by
      rw [← add_assoc, add_tsub_cancel_of_le hYc]
    have hrest : ∀ γ ∈ Y - Y_c, γ ∈ Γ.hidden := fun γ hγ =>
      hYH γ (Multiset.mem_of_le (Multiset.sub_le_self _ _) hγ)
    have hfc := ih (lt_of_le_of_lt (by
        simp only [Value.mutBorrow.sizeOf_spec]; omega) hsz) rfl rfl (fun Γ' w hw' => hA Γ' w (le_trans hw' (by
        simp only [Value.mutBorrow.sizeOf_spec]; omega)))
      α _ _ S (Y - Y_c + Z) true allowDead hwf.2.2.2.1 (hret.filterLe (some α₀))
      (fun γ hγ => hrett.filterLe (some α₀) γ (BC.LftSet.filterLe_le Αt hle hγ))
      (fun a ha => hS a (by rw [← heq]; exact ha)) (fun a ha => hH a (Multiset.mem_of_le hlec ha))
      ((hb.filterLe hα (some α₀)).add hrest ((hBS.filterLe (some α₀)).of_cover fun a ha =>
        hS a (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)))))
      (hBS.filterLe (some α₀))
      (fun γ hγ => hYH γ (Multiset.mem_of_le hYc hγ))
      (hside.read hr) (hdist.read hr) hUcY hSH (hcα.mono_budget (Multiset.le_add_left _ _))
      (by rw [heq]; exact hlec.trans hvYZ)
    rw [heq] at hfc
    exact .mutBorrow rfl (add_le_add (le_trans hUcY hYc) le_rfl) (by simp [BC.ExtLftCtx.ext])
      hchain (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _) hfc
  | @resLoan Γe Αt Y U Y_c U_c source target ℓ α₀ β₀ α α' β β' vis τ_p τ'_p τ'_c τ_f τ'_f τ_s
      v_c hsrc htgt hαα' hββ' _ hsubp hsubf _ _ _ _ hYc _ hUcY _ hty ih =>
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc hvYZ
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
    have heq : Y_c + (Y - Y_c + Z) = Y + Z := by
      rw [← add_assoc, add_tsub_cancel_of_le hYc]
    have hrest : ∀ γ ∈ Y - Y_c, γ ∈ Γ.hidden := fun γ hγ =>
      hYH γ (Multiset.mem_of_le (Multiset.sub_le_self _ _) hγ)
    have hfc := ih (lt_of_le_of_lt (by
        simp only [Value.resLoan.sizeOf_spec]; omega) hsz) rfl rfl (fun Γ' w hw' => hA Γ' w (le_trans hw' (by
        simp only [Value.resLoan.sizeOf_spec]; omega)))
      α _ _ S (Y - Y_c + Z) true allowDead hwf.2.2.2.1 (hret.filterLe (some α₀))
      (fun γ hγ => hrett.filterLe (some α₀) γ (BC.LftSet.filterLe_le Αt hle hγ))
      (fun a ha => hS a (by rw [← heq]; exact ha)) (fun a ha => hH a (Multiset.mem_of_le hlec ha))
      ((hb.filterLe hα (some α₀)).add hrest ((hBS.filterLe (some α₀)).of_cover fun a ha =>
        hS a (Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)))))
      (hBS.filterLe (some α₀))
      (fun γ hγ => hYH γ (Multiset.mem_of_le hYc hγ))
      (hside.read hr) (hdist.read hr) hUcY hSH (hcα.mono_budget (Multiset.le_add_left _ _))
      (by rw [heq]; exact hlec.trans hvYZ)
    rw [heq] at hfc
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
      hfc (hfut'.mono_budget (Multiset.le_add_left Z Y))
  | @shrLoanHidden Γe Αt Y U source v τ ℓ α hsrc _ ih =>
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc hvYZ
    subst hsrc
    have hr : Read (.shrLoan false ℓ α v) [.loan] v := .shrLoan rfl rfl (.base rfl rfl)
    refine .shrLoan rfl (fun h => absurd h Bool.false_ne_true) ?_
    rw [if_neg Bool.false_ne_true]
    exact ih (lt_of_le_of_lt (by
        simp only [Value.shrLoan.sizeOf_spec]; omega) hsz) hctx hx (fun Γ' w hw' => hA Γ' w (le_trans hw' (by
        simp only [Value.shrLoan.sizeOf_spec]; omega)))
      μ Α Αw S Z inside allowDead hwf.2 hret hrett hS
      (fun a ha => hH a (by simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using ha))
      hb hBS hYH (hside.read hr) (hdist.read hr) hUY hSH hc
      (le_trans (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hvYZ)
  | @ghost Γe Αt Y U source v τ ηs hsrc _ ih =>
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc hvYZ
    subst hsrc
    have hr : Read (.ghost v ηs) [.loan] v := .ghost rfl rfl (.base rfl rfl)
    exact .ghost rfl (ih (lt_of_le_of_lt (by
        simp only [Value.ghost.sizeOf_spec]; omega) hsz) hctx hx (fun Γ' w hw' => hA Γ' w (le_trans hw' (by
        simp only [Value.ghost.sizeOf_spec]; omega)))
      μ Α Αw S Z inside allowDead hwf hret hrett hS
      (fun a ha => hH a (by
        simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Multiset.mem_add] at ha ⊢
        rcases ha with ha | ha
        case inl => exact Or.inl ha
        case inr => exact Or.inr (Or.inl ha)))
      hb hBS hYH (hside.read hr) (hdist.read hr) hUY hSH hc
      (le_trans (by
        simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
        exact Multiset.le_add_right _ _) hvYZ))
  | @box Γe Αt Y U source v target τ hsrc htgt hty ih =>
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc hvYZ
    subst hsrc htgt
    have hw := Value.WellFormed.toBC_wf (v := v) hD hwf
    obtain ⟨hlive, _, hnb⟩ := hb.side
    have hwτ := (hty.toChain hx).wf_fwd hD hw
    have hr : Read (.box v) [.deref] v := .derefBox rfl rfl (.base rfl rfl)
    exact .box rfl (ih (lt_of_le_of_lt (by
        simp only [Value.box.sizeOf_spec]; omega) hsz) hctx hx (fun Γ' w hw' => hA Γ' w (le_trans hw' (by
        simp only [Value.box.sizeOf_spec]; omega)))
      μ Α Αw S Z true allowDead hwf hret hrett hS
      (fun a ha => hH a (by simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using ha))
      hb hBS hYH (hside.read hr) (hdist.read hr) hUY hSH (hc.box_inv_mu hD hlive hwτ hnb)
      (le_trans (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hvYZ))
  | @bot Γe Αt Y U Y₁ v target τ_b τ' X htgt _ _ _ _ _ _ hfv _ _ =>
    -- the stored forgettability (at `μ^? = ∅`, outside a borrow, in the typing's context) in
    -- `ext(Γ)` (consumed lifetimes dropped), at the index `Α`, at `μ^?` (the folded fields move
    -- to `Γ ∪ {μ^? ≤ η⃗}`, `ForgettableU.mono_cone_mu`: hidden lifetimes are below no lifetime
    -- that is not hidden) and at `inside`
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc hvYZ
    subst htgt
    obtain ⟨Γc, Xc, Cc⟩ := Γe
    simp only at hctx hx
    subst hctx hx
    have h₁ : ForgettableU D Δ (.ext Γ) none Αt v.hiddenOf v.hiddenOf false v := hfv
    have h₂ := h₁.change_alpha_core hrett (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
      hH hH hH
    have hE : ∀ x ∈ v.hiddenOf.toFinset, x ∈ Γ.hidden := fun x hx =>
      hSH x (hH x (Multiset.mem_toFinset.mp hx))
    have h₃ : ForgettableU D Δ (.ext Γ) μ Α v.hiddenOf v.hiddenOf false v :=
      h₂.mono_cone_mu hD (E := v.hiddenOf.toFinset)
        ⟨rfl, rfl, rfl, BC.Ctx.Le.refl _, fun _ _ _ h => h⟩
        (Or.inr ⟨.deadLe .empty, fun x hx => LftCtx.not_le_of_hidden (hE x hx) hb.2.2⟩)
        (LftSet.Retarget.refl' _) le_rfl
        (fun x hx => Multiset.mem_toFinset.mpr hx)
        (fun x hx => Multiset.mem_toFinset.mpr hx) ⟨_, _, _, hwf⟩
    cases inside with
    | false => exact h₃.mono_budget hvYZ hvYZ
    | true => exact h₃.inside_true.mono_budget hvYZ hvYZ
  | @ifThenElseTrue Γe Αt Y U Y_v U_v source v target τ_i_0 τ τ' s hsrc htgt hYv _ hUv _ _ hty ih =>
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc hvYZ
    subst hsrc htgt
    have hw := hwf.2.1
    have hwv := Value.WellFormed.toBC_wf hD hwf.1
    obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
    have hwτ' := (hty.toChain hx).wf_fwd hD hwv
    have heq : Y_v + (Y - Y_v + Z) = Y + Z := by
      rw [← add_assoc, add_tsub_cancel_of_le hYv]
    have hrest : ∀ γ ∈ Y - Y_v, γ ∈ Γ.hidden := fun γ hγ =>
      hYH γ (Multiset.mem_of_le (Multiset.sub_le_self _ _) hγ)
    have hr : Read (.ifThenElse s true v τ_i_0 τ) [.ifThenElse] v :=
      .ifThenElse rfl rfl (.base rfl rfl)
    have hf := ih (lt_of_le_of_lt (by
        simp only [Value.ifThenElse.sizeOf_spec]; omega) hsz) hctx hx (fun Γ' w hw' => hA Γ' w (le_trans hw' (by
        simp only [Value.ifThenElse.sizeOf_spec]; omega))) μ Α Αw S (Y - Y_v + Z) inside allowDead
      hwf.1 hret hrett (fun a ha => hS a (by rw [← heq]; exact ha))
      (fun a ha => hH a (by simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using ha))
      (hb.add hrest (hBS.of_cover fun a ha => hS a (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha))))) hBS
      (fun γ hγ => hYH γ (Multiset.mem_of_le hYv hγ)) (hside.read hr) (hdist.read hr) hUv hSH
      ((hc.ite_inv_mu hD false hlive hΑZ hwτ' hnb).mono_budget (Multiset.le_add_left _ _))
      (by rw [heq]; exact le_trans (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hvYZ)
    rw [heq] at hf
    exact .ifThenElse rfl hf
      ((hc.ite_inv_mu hD true hlive hΑZ hw hnb).mono_budget (Multiset.le_add_left _ _))
  | @ifThenElseFalse Γe Αt Y U Y_v U_v source v target τ_i_0 τ τ' s hsrc htgt hYv _ hUv _ _ hty
      ih =>
    intro hsz hctx hx hA μ Α Αw S Z inside allowDead hwf hret hrett hS hH hb hBS hYH hside hdist hUY
      hSH hc hvYZ
    subst hsrc htgt
    have hw := hwf.2.1
    have hwv := Value.WellFormed.toBC_wf hD hwf.1
    obtain ⟨hlive, hΑZ, hnb⟩ := hb.side
    have hwτ' := (hty.toChain hx).wf_fwd hD hwv
    have heq : Y_v + (Y - Y_v + Z) = Y + Z := by
      rw [← add_assoc, add_tsub_cancel_of_le hYv]
    have hrest : ∀ γ ∈ Y - Y_v, γ ∈ Γ.hidden := fun γ hγ =>
      hYH γ (Multiset.mem_of_le (Multiset.sub_le_self _ _) hγ)
    have hr : Read (.ifThenElse s false v τ_i_0 τ) [.ifThenElse] v :=
      .ifThenElse rfl rfl (.base rfl rfl)
    have hf := ih (lt_of_le_of_lt (by
        simp only [Value.ifThenElse.sizeOf_spec]; omega) hsz) hctx hx (fun Γ' w hw' => hA Γ' w (le_trans hw' (by
        simp only [Value.ifThenElse.sizeOf_spec]; omega))) μ Α Αw S (Y - Y_v + Z) inside allowDead
      hwf.1 hret hrett (fun a ha => hS a (by rw [← heq]; exact ha))
      (fun a ha => hH a (by simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using ha))
      (hb.add hrest (hBS.of_cover fun a ha => hS a (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha))))) hBS
      (fun γ hγ => hYH γ (Multiset.mem_of_le hYv hγ)) (hside.read hr) (hdist.read hr) hUv hSH
      ((hc.ite_inv_mu hD true hlive hΑZ hwτ' hnb).mono_budget (Multiset.le_add_left _ _))
      (by rw [heq]; exact le_trans (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hvYZ)
    rw [heq] at hf
    exact .ifThenElse rfl hf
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


/-- **N3 under a positional typing**, indexed by well-formedness (`ChainTransportW` at the
    leaves): a value typed at `τ` (index `Αt`) with budget `Y` and a `chain_forget` of `τ`
    binding lifetimes of `Z` give the forgettability of the value at `Y ⊎ Z`
    (`ForgetAConcl`). The typing is in a context binding nothing over the lifetime context `Γ`
    (its consumed lifetimes only restrict its chains); its index and the well-formedness index
    of the value are retargeted into the forgettability index `Α` (witnesses outside `S`,
    which covers the budgets and the hidden lifetimes of the value and is made of hidden
    lifetimes); the binding budget of the typing is within its funding (`U ≤ Y`, as every
    premise typing of HasType is). -/
theorem HasTypeY.forgetA (hD : D.WellFormed) {Γ : LftCtx} {Γe : BC.ExtLftCtx} {Αt : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value} (h : HasTypeY D Δ Γe Αt Y U v τ) :
    ForgetAConcl D Δ Γ Γe Αt Y U v τ := by
  have key : ∀ n (Γ' : LftCtx) {Γe' : BC.ExtLftCtx} {Αt' : BC.LftSet}
      {Y' U' : Multiset Lifetime} {w : Value} {τ' : BC.Value}, sizeOf w < n →
      HasTypeY D Δ Γe' Αt' Y' U' w τ' → ForgetAConcl D Δ Γ' Γe' Αt' Y' U' w τ' := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ _ _ _ _ hs
      omega
    | succ n ihn =>
      intro Γ' Γe' Αt' Y' U' w τ' hs hty
      exact HasTypeY.forgetA_step hD n (fun Γ'' _ _ _ _ _ _ hs' hty' => ihn Γ'' hs' hty') hty hs
  exact key _ Γ (Nat.lt_succ_self _) h

/-- **N3, the global transport** (`ChainTransportW` for every value), by strong induction on the
    size of the value, mutual with `HasTypeY.forgetA` (the payloads stored with a typing). -/
theorem chainTransportW (hD : D.WellFormed) :
    ∀ n {Γ : LftCtx} (v : Value), sizeOf v < n → ChainTransportW D Δ Γ v := by
  intro n
  induction n with
  | zero =>
    intro Γ v hs
    omega
  | succ n ih =>
    intro Γ v hs
    have ihs : ∀ (Γ' : LftCtx) (w : Value), sizeOf w < sizeOf v → ChainTransportW D Δ Γ' w :=
      fun Γ' w hw => ih (Γ := Γ') w (by omega)
    cases v with
    | lit q lv => exact .of_chainTransport (.lit q lv)
    | var name inner => exact .of_chainTransport (.var name inner)
    | tuple vs =>
      exact .tuple hD fun i hi => ihs Γ _ (by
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
      exact .mutBorrow hD (ihs Γ _ (by simp only [Value.mutBorrow.sizeOf_spec]; omega))
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs =>
      intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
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
      intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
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
      have hfb := forgetA_cmbContent (HasTypeY.forgetA hD hwf.2.2.1)
        (fun Γ' w hw' => ihs Γ' w (lt_of_le_of_lt hw' hlt)) hwf.2.2.2.1 hβH
        (fun γ hγ => hHH γ (Multiset.mem_of_le hle hγ)) hb.1 (hside.read hr) (hdist.read hr) hc
      exact .cyclicMutBorrow rfl (Multiset.le_add_left Z F) (by simp [BC.ExtLftCtx.ext])
        hkill (hfb.mono_budget (add_le_add le_rfl (Multiset.le_add_left Z F)))
    | virtualMutLoan α₀ α inner τ_f τs =>
      intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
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
          (fun Γ' w hw' => ihs Γ' w (lt_of_le_of_lt hw' hlt)) μ Α Αw S' Z false allowDead hwf.1
          hret' hret' (fun a ha => Multiset.mem_toFinset.mpr ha)
          (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha))) hb
          (BelowNone.add (hBv.mono fun _ hx => Multiset.mem_toFinset.mpr
            (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx))) hb.2.1)
          (fun γ hγ => hHH γ (Multiset.mem_of_le hle hγ)) (hside.read hr) (hdist.read hr) le_rfl
          (fun a ha => by
            rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
            case inl => exact hHH a (Multiset.mem_of_le hle ha)
            case inr => exact hb.1 a ha) hc
        have hbF : inner.hiddenOf ≤ F := by
          have hF' := hF
          simp only [Value.own, Multiset.coe_nil, tsub_zero] at hF'
          exact le_trans hle hF'
        exact (hfb (Multiset.le_add_right _ _)).mono_budget (add_le_add hbF le_rfl)
    | fakeMutLoan α inner =>
      exact .fakeMutLoan α (ihs Γ _ (by simp only [Value.fakeMutLoan.sizeOf_spec]; omega))
    | shrLoan vis ℓ α inner =>
      have hlt : sizeOf inner < sizeOf (Value.shrLoan vis ℓ α inner) := by
        simp only [Value.shrLoan.sizeOf_spec]
        omega
      cases vis with
      | true => exact .shrLoan_vis ℓ (ihs Γ _ hlt)
      | false => exact .shrLoan_hidden ℓ α (ihs Γ _ hlt)
    | shrBorrow ℓ α₀ τ₀ α τ => exact .of_chainTransport (.shrBorrow ℓ α₀ τ₀ α τ)
    | deadShrBorrow α τ₀ τ => exact .of_chainTransport (.deadShrBorrow α τ₀ τ)
    | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      exact .of_chainTransport (.resBorrow res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs)
    | activatedResBorrow α τ_p β τ_f v_b =>
      -- the payload from its stored typing `has_type(v_b, &β mut τ_f τ_p)` at `Αw`
      -- (`HasTypeY.forgetA`, with the hidden lifetimes of the payload as the cover) and the
      -- `chain_forget` of `&β mut τ_f τ_p`: the image's, prefixed by
      -- ExtSubtype-ReservedBorrow-Right
      intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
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
        (fun Γ' w hw' => ihs Γ' w (lt_of_le_of_lt hw' hlt)) μ Α Αw S' Z inside allowDead hwf.2.1
        hret' hret' (fun a ha => Multiset.mem_toFinset.mpr ha)
        (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha))) hb
        (BelowNone.add (hBv.mono fun _ hx => Multiset.mem_toFinset.mpr
          (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx))) hb.2.1)
        (fun γ hγ => hHH γ (Multiset.mem_of_le hle hγ)) (hside.read hr) (hdist.read hr) le_rfl
        (fun a ha => by
          rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
          case inl => exact hHH a (Multiset.mem_of_le hle ha)
          case inr => exact hb.1 a ha) hc
      exact .activatedResBorrow rfl (h.mono_budget (Multiset.le_add_left Z F))
        ((hfb (Multiset.le_add_right _ _)).mono_budget (add_le_add hbF le_rfl))
    | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      exact .of_chainTransport (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
    | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases res with
      | true =>
        exact .resLoan hD (ihs Γ _ (by simp only [Value.resLoan.sizeOf_spec]; omega))
      | false =>
        -- the content from its stored forgettability at the dead `μ^? = α`, the kill chain from
        -- its stored typing (`kill(Γ, α) = Γ`), the future part from the image's
        -- `chain_forget`; the content is funded by `F`
        intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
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
      intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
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
        (fun Γ' w hw' => ihs Γ' w (lt_of_le_of_lt hw' hlt)) μ Α Αw S' Z inside allowDead hwf.2.2.1
        hret' hret' (fun a ha => Multiset.mem_toFinset.mpr ha)
        (fun a ha => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl ha))) hb
        (BelowNone.add (hBv.mono fun _ hx => Multiset.mem_toFinset.mpr
          (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hx))) hb.2.1)
        (fun γ hγ => hHH γ (Multiset.mem_of_le hle hγ)) (hside.read hr) (hdist.read hr) le_rfl
        (fun a ha => by
          rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with ha | ha
          case inl => exact hHH a (Multiset.mem_of_le hle ha)
          case inr => exact hb.1 a ha) hc
      exact .activatedResLoan rfl (nf _) (hc.mono_budget (Multiset.le_add_left Z F))
        ((hfl (Multiset.le_add_right _ _)).mono_budget (add_le_add hlF le_rfl))
    | ghost v₀ ηs =>
      exact .ghost ηs (ihs Γ _ (by simp only [Value.ghost.sizeOf_spec]; omega))
    | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      cases vis with
      | true => exact .of_chainTransport (.cyclicResLoan_vis ℓ Α_c β₀ β τ_f τs v_c)
      | false =>
        intro μ Α Αw S F Z inside allowDead hwf
        exact ChainTransportW.of_chainTransport
          (.cyclicResLoan_hidden ℓ Α_c β₀ β τ_f τs v_c (hwf.2.1 rfl))
          μ Α Αw S F Z inside allowDead hwf
    | box inner =>
      exact .box hD (ihs Γ _ (by simp only [Value.box.sizeOf_spec]; omega))
    | adt T m cons αs τs vs ηs =>
      cases cons with
      | true =>
        exact .consAdt hD (fun i hi Γ' => ihs Γ' _ (by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.adt.sizeOf_spec]
          omega))
      | false =>
        -- N3 at a folded ADT whose image's `chain_forget` binds nothing (D-PROV P1): the
        -- decomposition at the folded `T<α⃗, τ⃗>` instantiated at its hidden list `η⃗`
        -- (`chainForget.spine_inv_mu` at budget `0`, Lemma L-FA) gives each declared field type
        -- `T_d.fieldTypes m α⃗ τ⃗ η⃗` a `chain_forget` binding nothing in `ext(Γ)`; the fields
        -- come from their stored typings (`HasTypeY.forgetA` at `Z = 0`, funded by their own
        -- hidden lifetimes, as Forgettable-Adt funds the fields of a folded ADT), moved into the
        -- field context `Γ ∪ {μ^? ≤ η⃗}` (`μ^?` is not hidden, `ExtConeLe.ext_extend_leEach`)
        intro μ Α Αw S F Z inside allowDead hwf hret hS hH hHH hb hBv hside hF hdist h
        obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hm, _, hfl⟩ := hwf.1
        obtain ⟨lfts, rfl⟩ : ∃ lfts, αs = some lfts := by
          cases αs with
          | none => simp at hshape
          | some lfts => exact ⟨lfts, rfl⟩
        obtain ⟨hlenf, _, hfold⟩ := hfl (T_d.fieldTypes m lfts τs (ηs.map some)) rfl
        obtain ⟨_, hηlen, hty⟩ := hfold rfl
        have hlenvs : vs.length = (T_d.ctor m).fields.length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hlenf
        have hwa : (BC.Value.adt T (lfts.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC := by
          have hw := Value.WellFormed.toBC_wf hD hwf
          simp only [Value.toBC] at hw
          rwa [coeLft_eq_map] at hw
        simp only [Value.toBC] at h
        rw [coeLft_eq_map] at h
        have hwk : ∀ k (hk : k < vs.length), vs[k].WellFormed D Δ Γ Αw allowDead :=
          fun k hk => Values.WellFormed.get hwf.2.1 k hk
        have hwτf : ∀ τ ∈ T_d.fieldTypes m lfts τs (ηs.map some), τ.WellFormed D Δ.toBC := by
          intro τ hτ
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
          have hkv : k < vs.length := by omega
          exact (hty k hkv hk).wf_fwd hD (Value.WellFormed.toBC_wf hD (hwk k hkv))
        have hext : (BC.ExtLftCtx.ext (Γ : BC.LftCtx)).extendC
            (BC.LftOptConstraint.leEach μ ηs) =
            .ext ((Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ ηs)) := by
          rw [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend_ext]
        by_cases h0 : chainForget D Δ (.ext Γ) μ Α 0 inside
            (.adt T (lfts.map BC.LftVar.ofOpt) τs)
        · case pos =>
          obtain ⟨γs, Ys, hlenY, hsum, -, -, hcomp⟩ := h0.spine_inv_mu hD
            (.adt (γs := ηs.map some) rfl hd hm (by simpa using hηlen) rfl) hwa (by simp)
            (by simp) hwτf (by simp)
          have hγ0 : γs = [] := by
            have h' : (γs : Multiset Lifetime) ≤ 0 := le_trans (Multiset.le_add_right _ _) hsum
            rw [Multiset.le_zero, Multiset.coe_eq_zero] at h'
            exact h'
          subst hγ0
          have hY0 : ∀ k (hk : k < Ys.length), Ys[k] = 0 := fun k hk => by
            have h' := le_trans (lftBudgetSum_ge hk) (le_trans (Multiset.le_add_left _ _) hsum)
            exact Multiset.le_zero.mp h'
          have hηV : ∀ η ∈ ηs, η ∈ (Value.adt T m false (some lfts) τs vs ηs).hiddenOf :=
            fun η hη => by
              rw [hdist.hiddenOf_adt]
              exact Multiset.mem_add.mpr (Or.inl (by simpa using hη))
          have hkV : ∀ k (hk : k < vs.length),
              vs[k].hiddenOf ≤ (Value.adt T m false (some lfts) τs vs ηs).hiddenOf := by
            intro k hk
            have hsum' : (vs.map Value.hiddenOf).sum ≤
                (Value.adt T m false (some lfts) τs vs ηs).hiddenOf := by
              rw [hdist.hiddenOf_adt]
              exact Multiset.le_add_left _ _
            have hle := lftBudgetSum_ge (Ys := vs.map Value.hiddenOf) (i := k) (by simpa using hk)
            unfold lftBudgetSum at hle
            simp only [List.getElem_map] at hle
            exact le_trans hle hsum'
          have hfield : ∀ k (hk : k < vs.length),
              Forgettable D Δ (.ext ((Γ : BC.LftCtx).extend [] (BC.LftOptConstraint.leEach μ ηs)))
                μ Α vs[k].hiddenOf inside vs[k] := by
            intro k hk
            have hkf : k < (T_d.fieldTypes m lfts τs (ηs.map some)).length := by omega
            have hkY : k < Ys.length := by omega
            have hc : chainForget D Δ (.ext Γ) μ Α 0 inside
                (T_d.fieldTypes m lfts τs (ηs.map some))[k] := by
              obtain ⟨Y₁, X, τ', hle, hch, hxf⟩ := hcomp k hkf hkY
              rw [hY0 k hkY] at hle
              rw [BC.LftCtx.extend_leEach_nil] at hxf
              refine ⟨Y₁, X, τ', hle, by simp [BC.ExtLftCtx.ext], hch, ?_⟩
              rw [extCtx_withExists]
              exact hxf
            have hkH : ∀ a ∈ vs[k].hiddenOf, a ∈ Γ.hidden := fun a ha =>
              hHH a (Multiset.mem_of_le (hkV k hk) ha)
            have hkS : vs[k].hiddenOf.toFinset ⊆ S := by
              intro a ha
              exact hH a (Multiset.mem_of_le (hkV k hk) (Multiset.mem_toFinset.mp ha))
            have hret' := hret.shrink hkS
            have hr : Read (.adt T m false (some lfts) τs vs ηs) [.field k] vs[k] :=
              .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)
            have hlt : sizeOf vs[k] < sizeOf (Value.adt T m false (some lfts) τs vs ηs) := by
              have := List.sizeOf_lt_of_mem (List.getElem_mem hk)
              simp only [Value.adt.sizeOf_spec]
              omega
            have hfb := HasTypeY.forgetA hD (hty k hk hkf) rfl rfl
              (fun Γ' w hw' => ihs Γ' w (lt_of_le_of_lt hw' hlt)) μ Α Αw
              vs[k].hiddenOf.toFinset 0 inside allowDead (hwk k hk) hret' hret'
              (fun a ha => Multiset.mem_toFinset.mpr (by simpa using ha))
              (fun a ha => Multiset.mem_toFinset.mpr ha) (hb.mono (Multiset.zero_le _))
              (hBv.mono fun _ hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hkV k hk)
                (Multiset.mem_toFinset.mp hx))) hkH
              (hside.read hr) (hdist.read hr) le_rfl
              (fun a ha => hkH a (Multiset.mem_toFinset.mp ha)) hc (Multiset.le_add_right _ _)
            rw [add_zero] at hfb
            have hR := ExtConeLe.ext_extend_leEach
              (E := (Value.adt T m false (some lfts) τs vs ηs).hiddenOf.toFinset)
              (Γ₀ := (Γ : BC.LftCtx)) (μ := μ) (ηs := ηs)
              (fun x hx => LftCtx.not_le_of_hidden (hHH x (Multiset.mem_toFinset.mp hx)) hb.2.2)
              (fun η hη => Multiset.mem_toFinset.mpr (hηV η hη))
            exact Forgettable.mono_cone hD hfb hR (LLBCA.LftSet.Retarget.refl' _)
              (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hkV k hk) hx))
              (fun x hx => Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hkV k hk) hx))
              ⟨_, _, _, hwk k hk⟩
          refine Forgettable.adtY rfl hd hshape hlenτ.symm hm hlenvs
            (fun _ => ⟨lfts, rfl, (hlenα lfts rfl).symm,
              h.mono_budget (Multiset.le_add_left Z F)⟩) rfl
            (Ys := vs.map Value.hiddenOf) (by simp) (fun h => by cases h)
            (fun _ k hk hk' => by simp) (fun k hk _ => ?_)
          simp only [List.getElem_map]
          rw [hext]
          exact hfield k hk
        · case neg =>
          -- TODO(exadt-w4): N3 at a folded ADT whose image's `chain_forget` binds (the
          -- binding-free case is closed above). Its binders come only from an enclosing
          -- activated-reserved-loan Tail (D-PROV P2 residual; the cyclic-mutable-borrow chain
          -- is not prepended since P2(a)) or a reserved-borrow chain (P3): Forgettable-Adt
          -- funds the fields of a folded ADT as
          -- roots (`Y_k = hidden(v_k)`), while the `ConsSpine` decomposition gives the fields
          -- `chain_forget`s binding parts of `Z` (Q6(b), `exadt-budget-questions.md`).
          sorry
    | bot inner τ => exact .of_chainTransport (.bot inner τ)
    | fnPtr f τs τ_fn τ_fn_0 => exact .of_chainTransport (.fnPtr f τs τ_fn τ_fn_0)
    | ifThenElse s b inner τ_i_0 τ =>
      exact .ifThenElse hD s b τ_i_0 τ (ihs Γ _ (by simp only [Value.ifThenElse.sizeOf_spec]; omega))

end BorrowCheck.LLBCA

end
