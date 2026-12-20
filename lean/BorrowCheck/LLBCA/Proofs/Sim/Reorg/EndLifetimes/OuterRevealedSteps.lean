module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteSame
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

/-!
# `outer_revealed_covered` along the runtime steps of `Reorg-EndLifetimes`

Proof-only. Each `DirectReorgEnd` rule writes one or two nodes. A write in the current frame, or
in an anonymous binding, leaves the named outer bindings alone. A write at a visible outer path
is refuted by `outer_frozen` (a dying lifetime is not frozen), or keeps the BC view
(`Env.OuterRevealedCovered.swap_same`), or writes a leaf (`write_visibleLeaf`). A write at an
invisible outer path writes a node whose BC view is below the old one: a swap keeping the
children (`swap_hard`), or a give-back below the cover of a hard node whose initial lifetime is
dying (`write_cover`). The exemption set is the hidden list of the phase entry
(`Env.OuterRevealedCoveredAt`), since a step made of two writes changes the hidden lifetimes of
its intermediate state.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `outer_revealed_covered` (fixed exemption set) only reads the named outer bindings. -/
theorem Env.OuterRevealedCoveredAt.of_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {X : List Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω)
    (hout : ∀ x r, (BC.Binder.named x, r) ∈ Ω'.outFrames.bindings →
      (BC.Binder.named x, r) ∈ Ω.outFrames.bindings) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω' :=
  fun x root Q₀ e R y c u hmem => h x root Q₀ e R y c u (hout x root hmem)

/-- A write into an anonymous outer binding keeps the named outer bindings. -/
theorem Env.mem_outFrames_update_anon {Ω : Env} {i : Nat} {root root' : Value}
    (hg : Ω.bindings[i]? = some (BC.Binder.anon, root)) {x : String} {r : Value}
    (hmem : (BC.Binder.named x, r) ∈ (Ω.update i root').outFrames.bindings) :
    (BC.Binder.named x, r) ∈ Ω.outFrames.bindings := by
  obtain ⟨j, hj, hgj⟩ := Env.mem_outFrames_bindings_iff.mp hmem
  rw [Env.curFrame_bindings_length_update] at hj
  rw [Env.bindings_update Ω i root' hg] at hgj
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hg).1] at hgj
    cases hgj
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hgj
    exact Env.mem_outFrames_bindings_iff.mpr ⟨j, hj, hgj⟩

/-- **One write, reduced to its named outer binding.** A write in the current frame or in an
    anonymous binding keeps `outer_revealed_covered`; at a named outer binding, the step lemma
    gets, at a visible path, the frozen lifetimes and the absence of cycle entries of the
    overwritten node (`outer_frozen`, `Env.OuterCycleFree`). -/
theorem Env.OuterRevealedCoveredAt.envWrite {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γk Γ : BC.LftCtx} {X : List Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (h : Env.OuterRevealedCoveredAt D Δ Γk X Θ Ω) (hF : Env.OuterFramesFrozen Γ Ω)
    (hC : Ω.OuterCycleFree) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hstep : ∀ root root', Ω.lookup π.pos = some root → Read root π.projs n →
      Write root π.projs nv root' → Ω' = Ω.update π.pos root' →
      (root.VisibleAlong π.projs → n.toBC.lifetimes ∪ n.initLfts ⊆ Γ.frozen ∧ n.VisCycleFree) →
      Env.OuterRevealedCoveredAt D Δ Γk X Θ (Ω.update π.pos root')) :
    Env.OuterRevealedCoveredAt D Δ Γk X Θ Ω' := by
  obtain ⟨hl, hwr, hΩ⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  rename_i root root' root₀
  obtain rfl : root₀ = root := Option.some.inj (hl'.symm.trans hl)
  by_cases hlt : π.pos < Ω.curFrame.bindings.length
  · subst hΩ
    exact h.of_outFrames fun x r hmem => by
      rwa [Env.outFrames_bindings_update_of_lt _ _ _ hlt] at hmem
  obtain ⟨⟨b, w⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
  change w = root₀ at heq
  subst heq
  cases b with
  | anon =>
      subst hΩ
      exact h.of_outFrames fun x r hmem => Env.mem_outFrames_update_anon hg hmem
  | named x =>
      rw [hΩ]
      refine hstep w root' hl hrd hwr hΩ fun hvis => ?_
      have hmem : (BC.Binder.named x, w) ∈ Ω.outFrames.bindings :=
        Env.mem_outFrames_bindings_iff.mpr ⟨π.pos, by omega, hg⟩
      exact ⟨(Finset.union_subset_union (hrd.toBC_lifetimes_subset hvis)
          (hrd.initLfts_subset hvis)).trans (hF x w hmem),
        hC.read (.base hl hrd) ⟨x, w, hg, hvis⟩ (by unfold Env.OutsideCurFrame; omega)⟩

/-- A lifetime dead in a step context whose live set is `K ∪ X` is dead in `K ∪ {X, ∅}`. -/
theorem BC.LftDead.of_live_iff {Ξ K : BC.LftCtx} {X : List Lifetime}
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ K.live ∨ a ∈ X) {α : Option Lifetime} (hd : BC.LftDead Ξ α) :
    BC.LftDead (K.extend X []) α := by
  cases hd with
  | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn ((hΞ _).2 ((BC.LftCtx.extend_nil_live _ _ _).1 hl))

/-- A lifetime dead in a step context in which the hidden lifetimes are live is dead in
    `Env.hctx Ξ Ω`. -/
theorem BC.LftDead.hctx_of_hidden_live {Ξ K : BC.LftCtx} {X : List Lifetime} {Ω : Env}
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ K.live ∨ a ∈ X) (hX : ∀ a, a ∈ Ω.hidden ↔ a ∈ X)
    {α : Option Lifetime} (hd : BC.LftDead Ξ α) : BC.LftDead (Env.hctx Ξ Ω) α := by
  cases hd with
  | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  | dead hdeq hn =>
      cases hdeq
      refine .dead rfl fun hl => hn ?_
      rcases (Env.hctx_live_mem_iff _ _ _).1 hl with h | h
      · exact h
      · exact (hΞ _).2 (.inr ((hX _).1 h))

/-- A dying lifetime of the phase is neither frozen nor exempt. -/
theorem dying_not_frozen_hidden {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime}
    {Ξ : BC.LftCtx} (hgroup : BC.NoOutliveFrozen Γ Alpha) {a : Lifetime}
    (hd : BC.LftDead Ξ (some a))
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ (Γ.kill Alpha).live ∨ a ∈ X := by
      first
        | exact fun a => BC.LftCtx.extend_nil_live _ _ a
        | exact fun a => Env.hctx_live_mem_iff _ _ a) :
    a ∉ (Γ.kill Alpha).frozen ∧ a ∉ X := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · rw [hgroup.killSet_frozen] at ha
    exact hd.not_live ((hΞ a).2 (.inl (hgroup.frozen_live ha)))
  · exact hd.not_live ((hΞ a).2 (.inr ha))

theorem BC.LftLe.empty_left {Γ : BC.LftCtx} (α : Option Lifetime) : BC.LftLe Γ none α :=
  .deadLe (.emptyDead rfl)

theorem BC.LftLe.endLft_left {Γ Γ' : BC.LftCtx} (α : Option Lifetime) :
    BC.LftLe Γ' (Γ.endLft α) α := by
  unfold BC.LftCtx.endLft
  split
  · exact .deadLe (.emptyDead rfl)
  · exact .reflOld rfl

theorem BC.LftLe.endLft_right {Γ Γ' : BC.LftCtx}
    (hd : ∀ {α}, BC.LftDead Γ α → BC.LftDead Γ' α) (α : Option Lifetime) :
    BC.LftLe Γ' α (Γ.endLft α) := by
  unfold BC.LftCtx.endLft
  split
  · exact .deadLe (hd ‹_›)
  · exact .reflOld rfl

theorem frozen_not_dying {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime}
    {Ξ : BC.LftCtx} (hgroup : BC.NoOutliveFrozen Γ Alpha) {a : Lifetime} (ha : a ∈ Γ.frozen)
    (hd : BC.LftDead Ξ (some a))
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ (Γ.kill Alpha).live ∨ a ∈ X := by
      first
        | exact fun a => BC.LftCtx.extend_nil_live _ _ a
        | exact fun a => Env.hctx_live_mem_iff _ _ a) : False :=
  hd.not_live ((hΞ a).2 (.inl (hgroup.frozen_live ha)))

/-- At a visible outer path, a lifetime dead in the phase context is `∅`. -/
theorem none_of_dying {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime}
    {Ξ : BC.LftCtx} (hgroup : BC.NoOutliveFrozen Γ Alpha) {α : Option Lifetime}
    (hd : BC.LftDead Ξ α)
    (hfr : ∀ a, α = some a → a ∈ Γ.frozen)
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ (Γ.kill Alpha).live ∨ a ∈ X := by
      first
        | exact fun a => BC.LftCtx.extend_nil_live _ _ a
        | exact fun a => Env.hctx_live_mem_iff _ _ a) : α = none := by
  cases α with
  | none => rfl
  | some a => exact (frozen_not_dying (X := X) hgroup (hfr a rfl) hd hΞ).elim

/-- At a visible outer path, `end` fixes a frozen lifetime. -/
theorem endLft_of_frozen {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime}
    {Ξ : BC.LftCtx} (hgroup : BC.NoOutliveFrozen Γ Alpha) {α : Option Lifetime}
    (hfr : ∀ a, α = some a → a ∈ Γ.frozen)
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ (Γ.kill Alpha).live ∨ a ∈ X := by
      first
        | exact fun a => BC.LftCtx.extend_nil_live _ _ a
        | exact fun a => Env.hctx_live_mem_iff _ _ a) :
    Ξ.endLft α = α := by
  apply BC.LftCtx.endLft_eq_self
  cases α with
  | none => exact Or.inl rfl
  | some a => exact BC.LftValid_some.mpr ((hΞ a).2 (.inl (hgroup.frozen_live (hfr a rfl))))

/-- `frozen_not_dying` against a frozen set `Γf` whose lifetimes are frozen in `Γ` or exempt
    (the frozen lifetimes of `Γ^Ω`: those of `Γ` and `frz(Γ, Ω) ⊆ hidden(Ω)`). -/
theorem frozen_not_dying' {Γ Γf : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime}
    {Ξ : BC.LftCtx} (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γ.frozen ∨ a ∈ X) {a : Lifetime} (ha : a ∈ Γf.frozen)
    (hd : BC.LftDead Ξ (some a))
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ (Γ.kill Alpha).live ∨ a ∈ X := by
      first
        | exact fun a => BC.LftCtx.extend_nil_live _ _ a
        | exact fun a => Env.hctx_live_mem_iff _ _ a) : False := by
  rcases hfl a ha with h | h
  · exact hd.not_live ((hΞ a).2 (.inl (hgroup.frozen_live h)))
  · exact hd.not_live ((hΞ a).2 (.inr h))

/-- `none_of_dying` against a frozen set `Γf` (as `frozen_not_dying'`). -/
theorem none_of_dying' {Γ Γf : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime}
    {Ξ : BC.LftCtx} (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γ.frozen ∨ a ∈ X) {α : Option Lifetime}
    (hd : BC.LftDead Ξ α)
    (hfr : ∀ a, α = some a → a ∈ Γf.frozen)
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ (Γ.kill Alpha).live ∨ a ∈ X := by
      first
        | exact fun a => BC.LftCtx.extend_nil_live _ _ a
        | exact fun a => Env.hctx_live_mem_iff _ _ a) : α = none := by
  cases α with
  | none => rfl
  | some a => exact (frozen_not_dying' hgroup hfl (hfr a rfl) hd hΞ).elim

/-- `endLft_of_frozen` against a frozen set `Γf` (as `frozen_not_dying'`). -/
theorem endLft_of_frozen' {Γ Γf : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime}
    {Ξ : BC.LftCtx} (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γ.frozen ∨ a ∈ X) {α : Option Lifetime}
    (hfr : ∀ a, α = some a → a ∈ Γf.frozen)
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ (Γ.kill Alpha).live ∨ a ∈ X := by
      first
        | exact fun a => BC.LftCtx.extend_nil_live _ _ a
        | exact fun a => Env.hctx_live_mem_iff _ _ a) :
    Ξ.endLft α = α := by
  apply BC.LftCtx.endLft_eq_self
  cases α with
  | none => exact Or.inl rfl
  | some a =>
      rcases hfl a (hfr a rfl) with h | h
      · exact BC.LftValid_some.mpr ((hΞ a).2 (.inl (hgroup.frozen_live h)))
      · exact BC.LftValid_some.mpr ((hΞ a).2 (.inr h))

/-- A lifetime dead in the phase context stays dead once the hidden lifetimes are added again. -/
theorem dead_extend_hidden {Γk : BC.LftCtx} {X : List Lifetime} {Ω : Env}
    (hX : ∀ a, a ∈ Ω.hidden ↔ a ∈ X) {α : Option Lifetime}
    (hd : BC.LftDead (Γk.extend X []) α) :
    BC.LftDead ((Γk.extend X []).extend Ω.hidden []) α := by
  cases hd with
  | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  | dead hdeq hn =>
      cases hdeq
      refine .dead rfl fun hl => hn ?_
      rcases (BC.LftCtx.extend_nil_live _ _ _).1 hl with h' | h'
      · exact h'
      · exact (BC.LftCtx.extend_nil_live _ _ _).2 (Or.inr ((hX _).1 h'))

/-- Every node of `v` read along a path crossing no forgettability source has its hard initial
    lifetimes in `K`, and is no cycle entry. -/
def Value.HardWithin (K : Finset Lifetime) (v : Value) : Prop :=
  ∀ S u, Read v S u → v.ForgetFreeAlong S → u.hardInitLfts ⊆ K ∧ u.escKind = none

theorem Value.HardWithin.of_children {K : Finset Lifetime} {v : Value} (hv : v.hardInitLfts ⊆ K)
    (hk : v.escKind = none)
    (hc : ∀ e c, v.childAt e = some c → v.forgetSourceAt e = none → c.HardWithin K) :
    v.HardWithin K := by
  intro S u hS hfree
  cases S with
  | nil =>
      obtain rfl : u = v := Read.det hS (.base rfl rfl)
      exact ⟨hv, hk⟩
  | cons e S =>
      obtain ⟨c, hce, hcu⟩ := Read.cons_iff.mp hS
      exact hc e c hce hfree.1 S u hcu (hfree.2 c hce)

theorem Value.HardWithin.of_leaf {K : Finset Lifetime} {v : Value} (hv : v.hardInitLfts ⊆ K)
    (hk : v.escKind = none) (hl : ∀ e, v.childAt e = none) : v.HardWithin K :=
  .of_children hv hk fun e c hc => by rw [hl] at hc; cases hc

theorem Value.HardWithin.mono {K K' : Finset Lifetime} {v : Value} (h : v.HardWithin K)
    (hK : K ⊆ K') : v.HardWithin K' :=
  fun S u hS hfree => ⟨(h S u hS hfree).1.trans hK, (h S u hS hfree).2⟩

/-- A give-back written below a node `n` whose hard initial lifetimes include those of every
    node of the written value, none of which is a cycle entry, is covered as soon as one of them
    needs a cover. -/
theorem hnew_of_hardWithin {Γ : BC.LftCtx} {X : List Lifetime} {root root' n nv : Value}
    {P : PathElems} (hn : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hw : nv.HardWithin n.hardInitLfts) :
    ∀ S u', Read nv S u' → nv.ForgetFreeAlong S →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u'.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ u'.EscapedAt root' (P ++ S) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ a ∈ n.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ n.EscapedAt root P) := by
  intro S u' hS hfree _ hob
  rcases hob with ⟨a, ha, hq⟩ | hesc
  · exact ⟨hn, .inl ⟨a, (hw S u' hS hfree).1 ha, hq⟩⟩
  · have hk := (hw S u' hS hfree).2
    rcases hesc with hk' | ⟨ℓ, hk', -⟩
    · rw [hk] at hk'
      cases hk'
    · rw [hk] at hk'
      cases hk'

/-- A give-back of a value with no node needing a cover. -/
theorem hnew_of_empty {Γ : BC.LftCtx} {X : List Lifetime} {root root' n nv : Value}
    {P : PathElems} (hw : nv.HardWithin ∅) :
    ∀ S u', Read nv S u' → nv.ForgetFreeAlong S →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u'.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ u'.EscapedAt root' (P ++ S) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ a ∈ n.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ n.EscapedAt root P) := by
  intro S u' hS hfree _ hob
  rcases hob with ⟨a, ha, -⟩ | hesc
  · exact absurd ((hw S u' hS hfree).1 ha) (by simp)
  · have hk := (hw S u' hS hfree).2
    rcases hesc with hk' | ⟨ℓ, hk', -⟩
    · rw [hk] at hk'
      cases hk'
    · rw [hk] at hk'
      cases hk'

/-- A give-back below a node `n` that itself needs a cover. -/
theorem hnew_of_obligated {Γ : BC.LftCtx} {X : List Lifetime} {root root' n nv : Value}
    {P : PathElems} (hn : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hq : (∃ a ∈ n.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ n.EscapedAt root P) :
    ∀ S u', Read nv S u' → nv.ForgetFreeAlong S →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u'.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ u'.EscapedAt root' (P ++ S) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ a ∈ n.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ n.EscapedAt root P) :=
  fun _ _ _ _ _ _ => ⟨hn, hq⟩

/-- A give-back below a node `n` with a hard initial lifetime neither frozen nor exempt. -/
theorem hnew_of_qualified {Γ : BC.LftCtx} {X : List Lifetime} {root root' n nv : Value}
    {P : PathElems} (hn : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    {a : Lifetime} (ha : a ∈ n.hardInitLfts) (hq : a ∉ Γ.frozen ∧ a ∉ X) :
    ∀ S u', Read nv S u' → nv.ForgetFreeAlong S →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∃ a ∈ u'.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ u'.EscapedAt root' (P ++ S) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ a ∈ n.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ n.EscapedAt root P) :=
  hnew_of_obligated hn (.inl ⟨a, ha, hq⟩)

/-- The `LftLe` premise of a give-back's new loan lifetime. -/
theorem lftLe_of_live_or_dead {Γ Γ' : BC.LftCtx} {α : Lifetime} {α' : Option Lifetime}
    (h : (BC.LftLive Γ α ∧ α' = some α) ∨ (BC.LftDead Γ (some α) ∧ α' = none)) :
    BC.LftLe Γ' α' (some α) := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .reflOld rfl
  · exact BC.LftLe.empty_left _

/-- A node swapped for itself. -/
theorem Env.OuterRevealedCoveredAt.write_self {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n : Value} {P : PathElems}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω)
    (hl : Ω.lookup i = some root) (hr : Read root P n) (hw : Write root P n root') :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') := by
  rw [Call.write_same (π := ⟨i, P⟩) (.base hl hr) (.base hl hw rfl)]
  exact h

/-- **`outer_revealed_covered` across a visible view-preserving swap**: replacing, at a path `P`
    visible in its binding, a node `n` that is not a typed container by a node `nv` that is not one
    either, with the same children, visible children, forgettability sources and mutable borrow
    identifier: no typed container lies at or above `P` along a visible path, and those below `P`
    keep their subtrees. -/
theorem Env.OuterRevealedCoveredAt.swap_visible {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value}
    {P : PathElems}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root') (hPv : root.VisibleAlong P)
    (hnc : ¬ nv.IsContentContainer)
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hvc : ∀ e, nv.visibleChildAt e = n.visibleChildAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = n.forgetSourceAt e)
    (hid : nv.mutBorrowId = n.mutBorrowId) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hob
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hob
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hnotpre : ¬ Q₀ <+: P ∨ P <+: Q₀ := by
    by_cases hQP : Q₀ <+: P
    · obtain ⟨S, rfl⟩ := hQP
      cases S with
      | nil => exact .inr (by simp)
      | cons e₁ S =>
          obtain ⟨y, y₁, hy, hwS, hwQ⟩ := Write.split hw
          obtain rfl : y₁ = y' := Read.det hwQ.readback hy'
          have hcy : y.IsContentContainer := (hwS.isContentContainer_cons).mp hct
          obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hPv hy)
          rw [hcy.visibleChildAt] at hc
          cases hc
    · exact .inl hQP
  have hobB := fun (hZ : ¬ P <+: Q₀ ++ e :: R ∨ ((∀ e, nv.childAt e = n.childAt e) ∧
      nv.mutBorrowId = n.mutBorrowId)) =>
    hob.imp_right (Value.EscapedAt.back_write (u := u') hw hr hZ rfl)
  by_cases hPQ : P <+: Q₀
  · obtain ⟨S, rfl⟩ := hPQ
    cases S with
    | nil =>
        obtain rfl : y' = nv := by simpa using Read.det hy' (by simpa using hw.readback)
        exact absurd hct hnc
    | cons e₁ S =>
        obtain ⟨m, hm, hmS⟩ := hy'.split
        obtain rfl : m = nv := Read.det hm hw.readback
        obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hmS
        have hd₀ : n.childAt e₁ = some d := by rw [← hchild]; exact hd
        have hy₀ : Read root (P ++ e₁ :: S) y' := hr.append (Read.cons_iff.mpr ⟨d, hd₀, hdS⟩)
        have hvis₀ : root.VisibleAlong (P ++ e₁ :: S) := by
          refine hPv.append hr ?_
          have h₁ := Value.visibleAlong_append_read hvis hw.readback
          obtain ⟨d', hd', hd'v⟩ := Value.visibleAlong_cons.mp h₁
          exact Value.visibleAlong_cons.mpr ⟨d', by rw [← hvc]; exact hd', hd'v⟩
        have hfree₀ : root.ForgetFreeAlong (P ++ e₁ :: S ++ e :: R) := by
          have hPf : root.ForgetFreeAlong P :=
            Write.forgetFreeAlong_back_above hw (fun e' S' hS' => by
              have := congrArg List.length hS'
              simp at this) (Value.ForgetFreeAlong.of_append (A := P) (B := e₁ :: S ++ e :: R)
                (by simpa only [List.append_assoc, List.cons_append] using hfree))
          rw [List.append_assoc]
          refine hPf.append fun w hw' => ?_
          obtain rfl : w = n := Read.det hw' hr
          have h₁ := Value.forgetFreeAlong_append_read
            (by simpa only [List.append_assoc] using hfree) hw.readback
          exact ⟨by rw [← hfs]; exact h₁.1, fun c hc => h₁.2 c (by rw [hchild]; exact hc)⟩
        exact h x root (P ++ e₁ :: S) e R y' c' u' hmem₀ hvis₀ hy₀ hct hyc hu hfree₀ hmb
          (hobB (.inr ⟨hchild, hid⟩))
  · have hQ : ¬ Q₀ <+: P := hnotpre.resolve_right hPQ
    have hd : PathElems.Disjoint P Q₀ := ⟨hPQ, hQ⟩
    have hy₀ : Read root Q₀ y' := (Write.read_disjoint_value hw hd).mp hy'
    have hvis₀ : root.VisibleAlong Q₀ :=
      (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hd.1 ⟨e' :: S, hS.symm⟩)).mp hvis
    have hd' : PathElems.Disjoint P (Q₀ ++ e :: R) := hd.append_right (e :: R)
    have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: R) :=
      Write.forgetFreeAlong_back_above hw (fun e' S hS => hd'.1 ⟨e' :: S, hS.symm⟩) hfree
    exact h x root Q₀ e R y' c' u' hmem₀ hvis₀ hy₀ hct hyc hu hfree₀ hmb (hobB (.inl hd'.1))

/-- A view-preserving swap, at any position. -/
theorem Env.OuterRevealedCoveredAt.swap_same {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω)
    (hl : Ω.lookup i = some root) (hr : Read root P n) (hw : Write root P nv root')
    (hvw : root.VariantsWf D Δ.toBC)
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hvc : ∀ e, nv.visibleChildAt e = n.visibleChildAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = n.forgetSourceAt e)
    (hhard : nv.hardInitLfts = n.hardInitLfts) (hnc : ¬ nv.IsContentContainer)
    (hto : nv.toBC = n.toBC) (hid : nv.mutBorrowId = n.mutBorrowId)
    (hkind : nv.escKind = n.escKind) (hmbn : ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') := by
  by_cases hvis : root.VisibleAlong P
  · exact h.swap_visible hl hr hw hvis hnc hchild hvc hfs hid
  · exact h.swap_hard hl hr hw hvw hid (.inr (.inl hkind)) (.inl hvis) hchild
      (fun e h' => by rw [← hfs]; exact h') (fun a ha => hhard ▸ ha) (fun _ => hmbn)
      (fun Α => by rw [hto]; exact .reflOld rfl)

/-- A leaf swapped for a leaf whose BC view is below. -/
theorem Env.OuterRevealedCoveredAt.swap_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value} {P : PathElems}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω)
    (hid : nv.mutBorrowId = n.mutBorrowId) (hkind : nv.escKind = none ∨ nv.escKind = n.escKind)
    (hl : Ω.lookup i = some root) (hr : Read root P n) (hw : Write root P nv root')
    (hvw : root.VariantsWf D Δ.toBC) (hn : ∀ e, n.childAt e = none) (hnv : ∀ e, nv.childAt e = none)
    (hfsn : ∀ e, n.forgetSourceAt e = none) (hnc : ¬ nv.IsContentContainer)
    (hhard : ∀ a ∈ nv.hardInitLfts, a ∈ n.hardInitLfts)
    (hmbn : nv.hardInitLfts.Nonempty → ∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC Θ Α .regular nv.toBC n.toBC) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') :=
  h.swap_hard hl hr hw hvw hid (hkind.imp_right .inl) (.inr ⟨hnc, hnv⟩) (fun e => by rw [hn, hnv]) (fun e _ => hfsn e)
    hhard hmbn hsub

/-- **`outer_revealed_covered` across a visible container swap**: replacing, at a path `P` visible
    in its binding, a typed container `n` by a typed container `nv` with the same children keeps
    `outer_revealed_covered`: the covers lie strictly below the container, and `nv` shows no
    child, so no other typed container is affected. -/
theorem Env.OuterRevealedCoveredAt.write_visibleContainer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value}
    {P : PathElems}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root') (hid : nv.mutBorrowId = n.mutBorrowId)
    (hPv : root.VisibleAlong P)
    (hn : n.IsContentContainer) (hnv : nv.IsContentContainer)
    (hchild : ∀ e, nv.childAt e = n.childAt e)
    (hfs : ∀ e, nv.forgetSourceAt e = none → n.forgetSourceAt e = none) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hq
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hq
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hnotpre : ¬ Q₀ <+: P ∨ Q₀ = P := by
    by_cases hQP : Q₀ <+: P
    · obtain ⟨S, rfl⟩ := hQP
      cases S with
      | nil => exact .inr (by simp)
      | cons e₁ S =>
          obtain ⟨y, y₁, hy, hwS, hwQ⟩ := Write.split hw
          obtain rfl : y₁ = y' := Read.det hwQ.readback hy'
          have hcy : y.IsContentContainer := (hwS.isContentContainer_cons).mp hct
          obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hPv hy)
          rw [hcy.visibleChildAt] at hc
          cases hc
    · exact .inl hQP
  have hnotext : ∀ e₁ S, Q₀ ≠ P ++ e₁ :: S := by
    rintro e₁ S rfl
    have h₁ := Value.visibleAlong_append_read hvis hw.readback
    obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h₁
    rw [hnv.visibleChildAt] at hc
    cases hc
  rcases hnotpre with hnotpre | rfl
  · have hd : PathElems.Disjoint P Q₀ := ⟨fun ⟨S, hS⟩ => by
        cases S with
        | nil => exact hnotpre (by simp at hS; rw [hS])
        | cons e₁ S => exact hnotext e₁ S hS.symm, hnotpre⟩
    have hy₀ : Read root Q₀ y' := (Write.read_disjoint_value hw hd).mp hy'
    have hvis₀ : root.VisibleAlong Q₀ :=
      (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hd.1 ⟨e' :: S, hS.symm⟩)).mp hvis
    have hd' : PathElems.Disjoint P (Q₀ ++ e :: R) := hd.append_right (e :: R)
    have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: R) :=
      Write.forgetFreeAlong_back_above hw (fun e' S hS => hd'.1 ⟨e' :: S, hS.symm⟩) hfree
    exact h x root Q₀ e R y' c' u' hmem₀ hvis₀ hy₀ hct hyc hu hfree₀ hmb
      (hq.imp_right (Value.EscapedAt.back_write (u := u') hw hr (.inl hd'.1) rfl))
  · obtain rfl : y' = nv := Read.det hy' hw.readback
    have hyc₀ : n.childAt e = some c' := by rw [← hchild]; exact hyc
    have hvis₀ : root.VisibleAlong Q₀ :=
      (Write.visibleAlong_iff hw Q₀ (fun e' S hS => by
        have := congrArg List.length hS
        simp at this)).mp hvis
    have hfreeP : root.ForgetFreeAlong Q₀ :=
      Write.forgetFreeAlong_back_above hw (fun e' S hS => by
        have := congrArg List.length hS
        simp at this) hfree.of_append
    have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: R) := by
      refine hfreeP.append fun w hw' => ?_
      obtain rfl : w = n := Read.det hw' hr
      have h₁ := Value.forgetFreeAlong_append_read hfree hw.readback
      exact ⟨hfs e h₁.1, fun c hc => h₁.2 c (by rw [hchild]; exact hc)⟩
    exact h x root Q₀ e R n c' u' hmem₀ hvis₀ hr hn hyc₀ hu hfree₀ hmb
      (hq.imp_right (Value.EscapedAt.back_write (u := u') hw hr (.inr ⟨hchild, hid⟩) rfl))

/-- **`outer_revealed_covered` across a visible container relabelling**: as
    `Env.OuterRevealedCoveredAt.write_visibleContainer`, for a container `nv` holding the content
    `c₀` of `n` at `e₁` instead of `e₀`. -/
theorem Env.OuterRevealedCoveredAt.write_visibleRelabel {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n nv : Value}
    {P : PathElems}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root') (hid : nv.mutBorrowId = n.mutBorrowId)
    (hPv : root.VisibleAlong P)
    (hn : n.IsContentContainer) (hnv : nv.IsContentContainer)
    {e₀ e₁ : PathElem} {c₀ : Value} (hn0 : n.childAt e₀ = some c₀)
    (hc1 : nv.childAt e₁ = some c₀)
    (hnvc : ∀ e d, nv.childAt e = some d → e = e₁ ∧ d = c₀)
    (hfs : nv.forgetSourceAt e₁ = none → n.forgetSourceAt e₀ = none) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct hyc hu hfree hmb hq
  rcases Env.mem_outFrames_bindings_update Ω i root' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct hyc hu hfree hmb hq
  have hw₀ : w₀ = root := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = root' := hr'
  subst r'
  have hnotpre : ¬ Q₀ <+: P ∨ Q₀ = P := by
    by_cases hQP : Q₀ <+: P
    · obtain ⟨S, rfl⟩ := hQP
      cases S with
      | nil => exact .inr (by simp)
      | cons e₁ S =>
          obtain ⟨y, y₁, hy, hwS, hwQ⟩ := Write.split hw
          obtain rfl : y₁ = y' := Read.det hwQ.readback hy'
          have hcy : y.IsContentContainer := (hwS.isContentContainer_cons).mp hct
          obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hPv hy)
          rw [hcy.visibleChildAt] at hc
          cases hc
    · exact .inl hQP
  have hnotext : ∀ e₁ S, Q₀ ≠ P ++ e₁ :: S := by
    rintro e₁ S rfl
    have h₁ := Value.visibleAlong_append_read hvis hw.readback
    obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h₁
    rw [hnv.visibleChildAt] at hc
    cases hc
  rcases hnotpre with hnotpre | rfl
  · have hd : PathElems.Disjoint P Q₀ := ⟨fun ⟨S, hS⟩ => by
        cases S with
        | nil => exact hnotpre (by simp at hS; rw [hS])
        | cons e₁ S => exact hnotext e₁ S hS.symm, hnotpre⟩
    have hy₀ : Read root Q₀ y' := (Write.read_disjoint_value hw hd).mp hy'
    have hvis₀ : root.VisibleAlong Q₀ :=
      (Write.visibleAlong_iff hw Q₀ (fun e' S hS => hd.1 ⟨e' :: S, hS.symm⟩)).mp hvis
    have hd' : PathElems.Disjoint P (Q₀ ++ e :: R) := hd.append_right (e :: R)
    have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e :: R) :=
      Write.forgetFreeAlong_back_above hw (fun e' S hS => hd'.1 ⟨e' :: S, hS.symm⟩) hfree
    exact h x root Q₀ e R y' c' u' hmem₀ hvis₀ hy₀ hct hyc hu hfree₀ hmb
      (hq.imp_right (Value.EscapedAt.back_write (u := u') hw hr (.inl hd'.1) rfl))
  · obtain rfl : y' = nv := Read.det hy' hw.readback
    obtain ⟨rfl, rfl⟩ := hnvc e c' hyc
    have hvis₀ : root.VisibleAlong Q₀ :=
      (Write.visibleAlong_iff hw Q₀ (fun e' S hS => by
        have := congrArg List.length hS
        simp at this)).mp hvis
    have hfreeP : root.ForgetFreeAlong Q₀ :=
      Write.forgetFreeAlong_back_above hw (fun e' S hS => by
        have := congrArg List.length hS
        simp at this) hfree.of_append
    have hfree₀ : root.ForgetFreeAlong (Q₀ ++ e₀ :: R) := by
      refine hfreeP.append fun w hw' => ?_
      obtain rfl : w = n := Read.det hw' hr
      have h₁ := Value.forgetFreeAlong_append_read hfree hw.readback
      refine ⟨hfs h₁.1, fun c hc => ?_⟩
      rw [hn0] at hc
      cases hc
      exact h₁.2 c' hc1
    exact h x root Q₀ e₀ R n c' u' hmem₀ hvis₀ hr hn hn0 hu hfree₀ hmb
      (hq.imp_right (Value.EscapedAt.back_relabel hw hr hid hn0 hc1))
/-- `ReorgEnd-SharedBorrow-Kill` on a shared borrow whose current lifetime is dead. -/
theorem Env.OuterRevealedCoveredAt.shrBorrowKill {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (horc : Env.OuterRevealedCoveredAt D Δ (Γ.kill Alpha) X Θ Ω)
    {Γf : BC.LftCtx} (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ)) (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω')
    (hdead : BC.LftDead Θ α) (hvw : Env.VariantsWf D Δ Ω) :
    Env.OuterRevealedCoveredAt D Δ (Γ.kill Alpha) X Θ Ω' :=
  horc.envWrite hF hC hr hw fun _ _ hl hrd hwr _ _ =>
    horc.swap_leaf (by rfl) (by simp [Value.escKind]) hl hrd hwr (hvw.root hl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.IsContentContainer])
      (by simp [Value.hardInitLfts]) (fun hne => by simp [Value.hardInitLfts] at hne)
      (fun Α => by
        simp only [Value.toBC]
        exact .shrBorrow rfl rfl (.deadLe hdead) (.reflOld rfl))

/-- **The batch of hard shared borrows keeps `outer_revealed_covered`**, with `outer_frozen` and
    the absence of visible outer cycle entries: each step is ReorgEnd-SharedBorrow-Kill on a shared
    borrow of the source, whose current lifetime is below its dead initial one. -/
theorem ShrEnvEnd.outerRevealedCoveredAt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime} {Ξ Θ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ShrEnvEnd Ξ Ω Ω')
    {Γf : BC.LftCtx} (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hX : ∀ a, a ∈ Ω.hidden ↔ a ∈ X)
    (horc : Env.OuterRevealedCoveredAt D Δ (Γ.kill Alpha) X Θ Ω) (hvw : Env.VariantsWf D Δ Ω)
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe Ξ α (some α₀))
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ (Γ.kill Alpha).live ∨ a ∈ X := by
      first
        | exact fun a => BC.LftCtx.extend_nil_live _ _ a
        | exact fun a => Env.hctx_live_mem_iff _ _ a)
    (hΘ : ∀ {α}, BC.LftDead Ξ α → BC.LftDead Θ α := by
      first
        | exact fun h => h
        | exact fun h => BC.LftDead.of_live_iff hΞ h)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γ.frozen ∨ a ∈ X := by first | exact fun _ h => .inl h) :
    Env.OuterRevealedCoveredAt D Δ (Γ.kill Alpha) X Θ Ω' ∧ Env.OuterFramesFrozen Γf Ω' ∧
      Ω'.OuterCycleFree ∧ ∀ a, a ∈ Ω'.hidden ↔ a ∈ X := by
  induction hsteps with
  | refl => exact ⟨horc, hF, hC, hX⟩
  | @tail b c hprefix hlast ih =>
      obtain ⟨ho, hFb, hCb, hh⟩ := ih
      cases hlast with
      | kill hr hd hw =>
          have hle := hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr)
          obtain ⟨hFc, hCc⟩ := DirectReorgEnd.outerFramesFrozen_of_live (D := D) (Δ := Δ)
            (.shrBorrowKill hr hd hw) hFb hCb fun a h => (hfl a h).elim
              (fun h => (hΞ a).2 (.inl (hgroup.frozen_live h))) fun h => (hΞ a).2 (.inr h)
          exact ⟨ho.shrBorrowKill hFb hCb hr hw (hΘ (hd.leDead hle))
            (ShrEnvEnd.variantsWf hprefix hvw), hFc, hCc,
            fun a => (hw.hidden_mem_iff_of_eq hr rfl a).trans (hh a)⟩

theorem Value.escKind_eraseCyclicSets (v : Value) : v.eraseCyclicSets.escKind = v.escKind := by
  cases v with
  | adt T n cons =>
      cases cons with | false | true => simp [Value.eraseCyclicSets, Value.escKind]
  | bot o τ =>
      cases o with | none | some => simp [Value.eraseCyclicSets, Value.escKind]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | variants | fnPtr | ifThenElse =>
      simp [Value.eraseCyclicSets, Value.escKind]

/-- `outer_revealed_covered` (fixed exemption set) only depends on the environment up to the
    stored cyclic sets. -/
theorem Env.OuterRevealedCoveredAt.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {X : List Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω' := by
  intro x root' Q₀ e R y' c' u' hmem hvis hy' hct' hyc' hu' hfree hmb hob
  have hout : Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
    unfold Env.CyclicSetsEq at heq ⊢
    rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, heq]
  obtain ⟨root, hmem₀, hroot⟩ := hout.mem_bindings hmem
  obtain ⟨y, hy, hye⟩ := Read.cyclicSetsEq hy' hroot
  have hc₀ : y.eraseCyclicSets.childAt e = some c'.eraseCyclicSets := by
    rw [← hye, Value.childAt_eraseCyclicSets, hyc']; rfl
  rw [Value.childAt_eraseCyclicSets] at hc₀
  obtain ⟨c, hyc, hce⟩ := Option.map_eq_some_iff.mp hc₀
  obtain ⟨u, hu, hue⟩ := Read.cyclicSetsEq hu' hce.symm
  have hu_eq : u'.eraseCyclicSets = u.eraseCyclicSets := hue
  have hob₀ : (∃ a ∈ u.hardInitLfts, a ∉ Γ.frozen ∧ a ∉ X) ∨ u.EscapedAt root (Q₀ ++ e :: R) := by
    rcases hob with ⟨a, ha, hfz⟩ | hesc
    · refine .inl ⟨a, ?_, hfz⟩
      rw [← Value.hardInitLfts_eraseCyclicSets, ← hu_eq, Value.hardInitLfts_eraseCyclicSets]
      exact ha
    · have hk : u'.escKind = u.escKind := by
        rw [← Value.escKind_eraseCyclicSets u', hu_eq, Value.escKind_eraseCyclicSets]
      have h' : u.EscapedAt root' (Q₀ ++ e :: R) := by
        unfold Value.EscapedAt at hesc ⊢
        rwa [hk] at hesc
      refine .inr (Value.EscapedAt.back (fun S z _ hz => ?_) h')
      obtain ⟨z', hz', hze⟩ := Read.cyclicSetsEq hz hroot.symm
      refine ⟨z', hz', ?_⟩
      rw [← Value.mutBorrowId_eraseCyclicSets z', ← hze, Value.mutBorrowId_eraseCyclicSets]
  obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h x root Q₀ e R y c u hmem₀
    ((Value.visibleAlong_eraseCyclicSets root Q₀).mp
      (hroot ▸ (Value.visibleAlong_eraseCyclicSets root' Q₀).mpr hvis))
    hy ((Value.isContentContainer_eraseCyclicSets y).mp
      (hye ▸ (Value.isContentContainer_eraseCyclicSets y').mpr hct')) hyc hu
    ((Value.forgetFreeAlong_eraseCyclicSets root _).mp
      (hroot ▸ (Value.forgetFreeAlong_eraseCyclicSets root' _).mpr hfree))
    (fun ℓ α₀ α τ_p_0 τ_p w hw => by
      subst hw
      simp only [Value.eraseCyclicSets] at hu_eq
      obtain ⟨w', rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hu_eq
      exact hmb ℓ α₀ α τ_p_0 τ_p w' rfl) hob₀
  obtain ⟨w', hw', hwe⟩ := Read.cyclicSetsEq hw hce
  refine ⟨R₁, R₂, w', hR, hw', Α, inside, ?_⟩
  rw [← Value.toBC_eraseCyclicSets w', ← hwe, Value.toBC_eraseCyclicSets]
  exact hf

/-- **The phase entry**: under `closed_cycles`, no escaped cycle entry is read along a path
    crossing no forgettability source (a cyclic reserved borrow lies in the content of its cyclic
    reserved loan, a forgettability source; a cyclic mutable loan lies below its cyclic mutable
    borrow), so `outer_revealed_covered` gives its fixed-exemption form. -/
theorem Env.OuterRevealedCovered.at {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterRevealedCovered D Δ Γ Ω) (hcc : Ω.ClosedCycles) :
    Env.OuterRevealedCoveredAt D Δ Γ Ω.hidden (Env.hctx Γ Ω) Ω := by
  intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb hob
  rcases hob with hq | hesc
  · exact h x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb hq
  exfalso
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (Env.mem_bindings_of_mem_outFrames hmem)
  have hlk : Ω.lookup i = some root := by simp [Env.lookup, hi]
  have hZ : Read root (Q₀ ++ e :: R) u := hy.append (Read.cons_iff.mpr ⟨c, hyc, hu⟩)
  have hrd : ∀ {π : Path} {v : Value}, EnvRead Ω π v → π.pos = i → Read root π.projs v := by
    intro π v hv hp
    obtain ⟨hl', hr'⟩ := hv
    rw [hp, hlk] at hl'
    cases hl'
    exact hr'
  rcases hesc with hk | ⟨ℓ, hk, hall⟩
  · cases u with
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
      | variants | bot | fnPtr | ifThenElse => simp [Value.escKind] at hk
    | cyclicResBorrow => ?_
    simp [Value.escKind] at hk
    rename_i ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hl, hpre⟩ := hcc.2 (π_b := ⟨i, Q₀ ++ e :: R⟩) (.base hlk hZ)
    obtain ⟨hpos, T, hT⟩ := hpre
    have hcrl := hrd hl hpos
    have hT' : Q₀ ++ e :: R = π_l.projs ++ PathElem.loan :: T := by
      exact hT.symm.trans (List.append_assoc π_l.projs [PathElem.loan] T)
    have h₁ := Value.forgetFreeAlong_append_read (hT' ▸ hfree) hcrl
    simp [Value.ForgetFreeAlong, Value.forgetSourceAt] at h₁
  · cases u with
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
      | cyclicResLoan | box | adt | variants | bot | fnPtr | ifThenElse =>
        simp [Value.escKind] at hk
    | cyclicMutLoan => ?_
    simp [Value.escKind] at hk
    subst hk
    rename_i vis ℓ Α_c α τ_f τs
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ :=
      hcc.1 (π_l := ⟨i, Q₀ ++ e :: R⟩) (.base hlk hZ)
    obtain ⟨hpos, T, hT⟩ := hpre
    have hcmb := hrd hb hpos
    exact hall π_b.projs (PathElem.cycle :: T) _ (hT.symm.trans (List.append_assoc π_b.projs [PathElem.cycle] T))
      (by simp) hcmb (by simp [Value.mutBorrowId])

/-- The last of two writes at the same path wins. -/
theorem Write.overwrite {v a b r₁ r₂ : Value} {P : PathElems} (h₁ : Write v P a r₁)
    (h₂ : Write v P b r₂) : Write r₁ P b r₂ := by
  induction h₁ generalizing r₂ with
  | base hP hout =>
      subst hP hout
      cases h₂ with
      | base _ h => exact .base rfl h
      | _ => simp_all
  | var hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | var hv' hP' hout' hin' =>
          simp only [Value.var.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .var rfl rfl hout' (ih hin')
      | _ => simp_all
  | derefBox hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | derefBox hv' hP' hout' hin' =>
          simp only [Value.box.injEq, List.cons.injEq] at hv' hP'
          subst hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .derefBox rfl rfl hout' (ih hin')
      | _ => simp_all
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | derefMutBorrow hv' hP' hout' hin' =>
          simp only [Value.mutBorrow.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .derefMutBorrow rfl rfl hout' (ih hin')
      | _ => simp_all
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | cyclicMutBorrow hv' hP' hout' hin' =>
          simp only [Value.cyclicMutBorrow.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .cyclicMutBorrow rfl rfl hout' (ih hin')
      | _ => simp_all
  | pinnedMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | pinnedMutBorrow hv' hP' hout' hin' =>
          simp only [Value.pinnedMutBorrow.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .pinnedMutBorrow rfl rfl hout' (ih hin')
      | _ => simp_all
  | virtualMutLoan hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | virtualMutLoan hv' hP' hout' hin' =>
          simp only [Value.virtualMutLoan.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .virtualMutLoan rfl rfl hout' (ih hin')
      | _ => simp_all
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | fakeMutLoan hv' hP' hout' hin' =>
          simp only [Value.fakeMutLoan.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .fakeMutLoan rfl rfl hout' (ih hin')
      | _ => simp_all
  | bot hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | bot hv' hP' hout' hin' =>
          simp only [Value.bot.injEq, Option.some.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .bot rfl rfl hout' (ih hin')
      | _ => simp_all
  | deadMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | deadMutBorrow hv' hP' hout' hin' =>
          simp only [Value.deadMutBorrow.injEq, Option.some.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .deadMutBorrow rfl rfl hout' (ih hin')
      | _ => simp_all
  | deadShrBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | deadShrBorrow hv' hP' hout' hin' =>
          simp only [Value.deadShrBorrow.injEq, Option.some.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .deadShrBorrow rfl rfl hout' (ih hin')
      | _ => simp_all
  | shrLoan hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | shrLoan hv' hP' hout' hin' =>
          simp only [Value.shrLoan.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .shrLoan rfl rfl hout' (ih hin')
      | _ => simp_all
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | activatedResBorrow hv' hP' hout' hin' =>
          simp only [Value.activatedResBorrow.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .activatedResBorrow rfl rfl hout' (ih hin')
      | _ => simp_all
  | resLoan hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | resLoan hv' hP' hout' hin' =>
          simp only [Value.resLoan.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .resLoan rfl rfl hout' (ih hin')
      | _ => simp_all
  | activatedResLoan hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | activatedResLoan hv' hP' hout' hin' =>
          simp only [Value.activatedResLoan.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .activatedResLoan rfl rfl hout' (ih hin')
      | _ => simp_all
  | cyclicResLoan hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | cyclicResLoan hv' hP' hout' hin' =>
          simp only [Value.cyclicResLoan.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .cyclicResLoan rfl rfl hout' (ih hin')
      | _ => simp_all
  | ifThenElse hv hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | ifThenElse hv' hP' hout' hin' =>
          simp only [Value.ifThenElse.injEq, List.cons.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨-, rfl⟩ := hP'
          exact .ifThenElse rfl rfl hout' (ih hin')
      | _ => simp_all
  | fieldTuple hv hget hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | fieldTuple hv' hget' hP' hout' hin' =>
          simp only [Value.tuple.injEq, List.cons.injEq, PathElem.field.injEq] at hv' hP'
          subst hv'
          obtain ⟨rfl, rfl⟩ := hP'
          obtain rfl := Option.some.inj (hget.symm.trans hget')
          refine .fieldTuple rfl ?_ rfl (by rw [hout', List.set_set]) (ih hin')
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
      | _ => simp_all
  | fieldAdt hv hget hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | fieldAdt hv' hget' hP' hout' hin' =>
          simp only [Value.adt.injEq, List.cons.injEq, PathElem.field.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨rfl, rfl⟩ := hP'
          obtain rfl := Option.some.inj (hget.symm.trans hget')
          refine .fieldAdt rfl ?_ rfl (by rw [hout', List.set_set]) (ih hin')
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
      | _ => simp_all
  | fieldVariants hv hget hP hout _ ih =>
      subst hv hP hout
      cases h₂ with
      | fieldVariants hv' hget' hP' hout' hin' =>
          simp only [Value.variants.injEq, List.cons.injEq, PathElem.field.injEq] at hv' hP'
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hv'
          obtain ⟨rfl, rfl⟩ := hP'
          obtain rfl := Option.some.inj (hget.symm.trans hget')
          refine .fieldVariants rfl ?_ rfl (by rw [hout', List.set_set]) (ih hin')
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
      | _ => simp_all

theorem Env.update_update_same (Ω : Env) (i : Nat) (v w : Value) :
    (Ω.update i v).update i w = Ω.update i w := by
  have h : ∀ es i, Env.updateElems (Env.updateElems es i v) i w =
      Env.updateElems es i w := by
    intro es
    induction es with
    | nil => intro i; rfl
    | cons e es ih =>
        intro i
        cases e with
        | frame => exact congrArg (EnvElem.frame :: ·) (ih i)
        | binding b old =>
            cases i with
            | zero => rfl
            | succ i => exact congrArg (EnvElem.binding b old :: ·) (ih i)
  exact congrArg (fun es => Env.mk es Ω.upConstraints) (h Ω.elems i)

/-- The view of a cyclic mutable loan replacing a mutable loan is below the loan's. -/
theorem cml_toBC_le {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {α'_l : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} (hα : BC.LftLe Γ α'_l (some α_l)) (Α : BC.LftSet) :
    BC.SubtypeM D Δ Γ Α .regular (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC := by
  cases vis with
  | true =>
      simp only [Value.toBC]
      exact .mutLoan rfl rfl hα (.reflOld rfl)
  | false => simp only [Value.toBC]; exact .reflOld rfl

/-- **The cyclic conversion of a borrow at an invisible path** (`ReorgEnd-(Pinned)MutableBorrow-
    Cyclic`): the loan `ℓ` inside the content becomes a cyclic mutable loan (below the borrow `ℓ`,
    so not escaped), then the borrow `n` becomes `nv` with the same content moved from `deref` to
    `cycle`. -/
theorem Env.OuterRevealedCoveredAt.cyclicConvert {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {X : List Lifetime} {Θ : BC.LftCtx} {Ω : Env} {i : Nat} {root root' n n₁ nv v_c v'_c : Value}
    {P π_l : PathElems} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω) (hl : Ω.lookup i = some root)
    (hr : Read root P n) (hw : Write root P nv root') (hvw : root.VariantsWf D Δ.toBC)
    (hP : ¬ root.VisibleAlong P ∨
      (n.IsContentContainer ∧ n₁.IsContentContainer ∧ nv.IsContentContainer))
    (hml : Read root (P ++ PathElem.deref :: π_l) (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hwv : Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c)
    (hα : BC.LftLe Θ α'_l (some α_l))
    (hn₁ : Write n [PathElem.deref] v'_c n₁) (hnc : n.childAt .deref = some v_c)
    (hid₁ : n₁.mutBorrowId = some ℓ) (hidn : nv.mutBorrowId = n₁.mutBorrowId)
    (hn₁0 : n₁.childAt .deref = some v'_c)
    (hc1 : nv.childAt .cycle = some v'_c)
    (hnv : ∀ e d, nv.childAt e = some d → e = .cycle ∧ d = v'_c)
    (hfs : n₁.forgetSourceAt .deref = none)
    (hhard : nv.hardInitLfts = ∅) (hkind : nv.escKind = none)
    (hsub : ∀ Α, BC.SubtypeM D Δ.toBC Θ Α .regular nv.toBC n₁.toBC) :
    Env.OuterRevealedCoveredAt D Δ Γ X Θ (Ω.update i root') := by
  have hcv : Read n [PathElem.deref] v_c := Read.cons_iff.mpr ⟨v_c, hnc, .base rfl rfl⟩
  have hwA : Write n (PathElem.deref :: π_l) (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) n₁ := by
    have := Write.append hcv hwv hn₁
    simpa using this
  obtain ⟨root₁, hw₁⟩ := read_write_exists hr n₁
  have hwA' : Write root (P ++ PathElem.deref :: π_l) (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs)
      root₁ := Write.append hr hwA hw₁
  have hPA : ¬ root.VisibleAlong (P ++ PathElem.deref :: π_l) := fun hv => by
    rcases hP with hP | ⟨hcn, -, -⟩
    · exact hP hv.of_append
    · obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hv hr)
      rw [hcn.visibleChildAt] at hd
      cases hd
  have hnot : ¬ (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).EscapedAt root₁
      (P ++ PathElem.deref :: π_l) := by
    rintro (hk | ⟨ℓ', hk, hall⟩)
    · simp [Value.escKind] at hk
    · simp only [Value.escKind, Option.some.injEq] at hk
      subst hk
      exact hall P (PathElem.deref :: π_l) n₁ rfl (by simp) hw₁.readback hid₁
  have hA := h.swap_hard hl hml hwA' hvw (by rfl) (.inr (.inr hnot)) (.inl hPA)
    (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.hardInitLfts])
    (fun hne => by simp [Value.hardInitLfts] at hne) (cml_toBC_le hα)
  have hl₁ : (Ω.update i root₁).lookup i = some root₁ := Env.lookup_update_self hl
  have hvis₁ : root₁.VisibleAlong P ↔ root.VisibleAlong P := Write.visibleAlong_iff hw₁ P
    (fun e S h' => by
      have := congrArg List.length h'
      simp at this)
  rw [← Env.update_update_same Ω i root₁]
  by_cases hv : root.VisibleAlong P
  · obtain ⟨-, hc₁, hcv⟩ := hP.resolve_left (not_not_intro hv)
    exact hA.write_visibleRelabel hl₁ hw₁.readback (Write.overwrite hw₁ hw) hidn
      (hvis₁.mpr hv) hc₁ hcv hn₁0 hc1 hnv (fun _ => hfs)
  · have hvn := hvw.read hr
    have hv'c := hwv.variantsWf (hvn.child hnc) (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
    exact hA.write_relabel hl₁ hw₁.readback (Write.overwrite hw₁ hw)
      (hw₁.variantsWf hvw (hn₁.variantsWf hvn hv'c)) (fun h' => hv (hvis₁.mp h'))
      hsub hn₁0 hnv (fun _ => hfs) hhard hkind hidn

set_option maxHeartbeats 800000 in
/-- **One runtime step of `Reorg-EndLifetimes` keeps `outer_revealed_covered`** (with the
    exemption set of the phase entry). -/
theorem DirectReorgEnd.outerRevealedCoveredAt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime} {Ξ Θ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hwf : Env.WellFormed D Δ Ξ Ω true)
    (h : DirectReorgEnd D Δ Ξ Ω Ω')
    {Γf : BC.LftCtx} (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hX : ∀ a, a ∈ Ω.hidden ↔ a ∈ X)
    (horc : Env.OuterRevealedCoveredAt D Δ (Γ.kill Alpha) X Θ Ω)
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ (Γ.kill Alpha).live ∨ a ∈ X := by
      first
        | exact fun a => BC.LftCtx.extend_nil_live _ _ a
        | exact fun a => Env.hctx_live_mem_iff _ _ a)
    (hΘ : ∀ {α}, BC.LftDead Ξ α → BC.LftDead Θ α := by
      first
        | exact fun h => h
        | exact fun h => BC.LftDead.of_live_iff hΞ h)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γ.frozen ∨ a ∈ X := by first | exact fun _ h => .inl h) :
    Env.OuterRevealedCoveredAt D Δ (Γ.kill Alpha) X Θ Ω' := by
  have hperm : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => h.hidden_perm.mem_iff
  have hD : D.WellFormed := hwf.declsWf
  have hvwΩ : Env.VariantsWf D Δ Ω := hwf.variantsWf
  cases h with
  | @deadMutBorrow π _ _ _ _ _ v? hr hw =>
    have hwfr := Env.wellFormed_read_at hwf.bindingsWf hr
    cases v? with
    | none =>
      have hdead := hΘ <| BC.LftDead.of_hctx <| hwfr.2.1
      exact horc.envWrite hF hC hr hw fun root root' hl hrd hwr _ _ =>
        horc.swap_leaf (by rfl) (by simp [Value.escKind]) hl hrd hwr (hvwΩ.root hl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts]) (fun hne => by simp [Value.hardInitLfts] at hne)
          (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hdead) (.reflOld rfl) (.reflOld rfl))
    | some w =>
      have hdead := hΘ <| BC.LftDead.of_hctx <| hwfr.2.1
      exact horc.envWrite hF hC hr hw fun root root' hl hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π.projs
        · /- the lifetime reset of a dead borrow holding a value keeps its children, shows none
             of them and keeps its forgettability sources -/
          exact horc.swap_visible hl hrd hwr hvis (by simp [Value.IsContentContainer])
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            rfl
        · exact horc.swap_hard hl hrd hwr (hvwΩ.root hl) rfl (by simp [Value.escKind]) (.inl hvis)
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun e h => by
              cases e with
              | bot => exact h
              | deref | loan | var | cycle | field | ifThenElse => rfl)
            (by simp [Value.hardInitLfts]) (fun hne => by simp [Value.hardInitLfts] at hne)
            (fun Α => by
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe hdead) (.reflOld rfl) (.reflOld rfl))
  | @deadShrBorrow π _ _ _ v? hr hw =>
    have hwfr := Env.wellFormed_read_at hwf.bindingsWf hr
    cases v? with
    | none =>
      have hdead := hΘ <| BC.LftDead.of_hctx <| hwfr.1
      exact horc.envWrite hF hC hr hw fun root root' hl hrd hwr _ _ =>
        horc.swap_leaf (by rfl) (by simp [Value.escKind]) hl hrd hwr (hvwΩ.root hl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.IsContentContainer])
          (by simp [Value.hardInitLfts]) (fun hne => by simp [Value.hardInitLfts] at hne)
          (fun Α => by
            simp only [Value.toBC]
            exact .shrBorrow rfl rfl (.deadLe hdead) (.reflOld rfl))
    | some w =>
      have hdead := hΘ <| BC.LftDead.of_hctx <| hwfr.1
      exact horc.envWrite hF hC hr hw fun root root' hl hrd hwr _ _ => by
        by_cases hvis : root.VisibleAlong π.projs
        · /- the lifetime reset of a dead borrow holding a value keeps its children, shows none
             of them and keeps its forgettability sources -/
          exact horc.swap_visible hl hrd hwr hvis (by simp [Value.IsContentContainer])
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            rfl
        · exact horc.swap_hard hl hrd hwr (hvwΩ.root hl) rfl (by simp [Value.escKind]) (.inl hvis)
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun e h => by
              cases e with
              | bot => exact h
              | deref | loan | var | cycle | field | ifThenElse => rfl)
            (by simp [Value.hardInitLfts]) (fun hne => by simp [Value.hardInitLfts] at hne)
            (fun Α => by
              simp only [Value.toBC]
              exact .shrBorrow rfl rfl (.deadLe hdead) (.reflOld rfl))
  | shrBorrowKeep hr hdead _ hw =>
    exact horc.envWrite hF hC hr hw fun root root' hl hrd hwr _ _ =>
      horc.swap_leaf (by rfl) (by simp [Value.escKind]) hl hrd hwr (hvwΩ.root hl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.IsContentContainer])
        (by simp [Value.hardInitLfts]) (fun hne => by simp [Value.hardInitLfts] at hne)
        (fun Α => by
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe (hΘ hdead)) (.reflOld rfl))
  | shrBorrowKill hr hd hw =>
    exact horc.shrBorrowKill hF hC hr hw (hΘ <| BC.LftDead.of_hctx <| (BC.LftDead.leDead
      (BC.LftDead.hctx_of_hidden_live hΞ hX hd) (Env.wellFormed_read_at hwf.bindingsWf hr).1))
      hvwΩ
  | @shrLoan π vis ℓ α v hr hd hw =>
    exact horc.envWrite hF hC hr hw fun root root' hlk hrd hwr hΩ hvisF => by
      cases vis with
      | false =>
          exact horc.swap_same hlk hrd hwr (hvwΩ.root hlk) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) rfl
            (by simp [Value.IsContentContainer]) (by simp [Value.toBC]) rfl rfl
            (fun _ _ _ _ _ _ hne => by cases hne)
      | true =>
          by_cases hvis : root.VisibleAlong π.projs
          · obtain ⟨hfr, -⟩ := hvisF hvis
            obtain rfl : α = none := none_of_dying' (hΞ := hΞ) hgroup hfl hd fun a ha => hfr (by
              subst ha; simp [Value.toBC, BC.Ty.lifetimes])
            exact horc.write_self hlk hrd hwr
          · exact horc.swap_hard hlk hrd hwr (hvwΩ.root hlk) rfl (by simp [Value.escKind]) (.inl hvis) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
              (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.hardInitLfts])
              (fun hne => by simp [Value.hardInitLfts] at hne) (fun Α => by
                simp only [Value.toBC]
                exact .shrLoanOld rfl rfl (BC.LftLe.empty_left _) (.reflOld rfl))
  | @mutBorrowKeep π ℓ α₀ α τ_p_0 τ_p v_c hr hd _ hw =>
    exact horc.envWrite hF hC hr hw fun root root' hlk hrd hwr hΩ hvisF => by
      by_cases hvis : root.VisibleAlong π.projs
      · obtain ⟨hfr, -⟩ := hvisF hvis
        obtain rfl : α = none := none_of_dying' (hΞ := hΞ) hgroup hfl hd fun a ha => hfr (by
          subst ha; simp [Value.toBC, BC.Ty.lifetimes])
        exact horc.write_self hlk hrd hwr
      · exact horc.swap_hard hlk hrd hwr (hvwΩ.root hlk) rfl (by simp [Value.escKind]) (.inl hvis) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.hardInitLfts])
          (fun hne => by simp [Value.hardInitLfts] at hne) (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe (hΘ hd)) (.reflOld rfl) (.reflOld rfl))
  | @mutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f v_src Ω₁ Α_l
      P_src hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
    have hdead : BC.LftDead Θ α :=
      hΘ <| BC.LftDead.of_hctx (BC.LftDead.leDead (BC.LftDead.hctx_of_hidden_live hΞ hX hd)
        (Env.wellFormed_read_at hwf.bindingsWf hb).1)
    have h₁ := horc.envWrite hF hC hb hw₁ fun root root' hlk hrd hwr _ hvisF =>
      horc.write_cover hlk hrd hwr (hvwΩ.root hlk)
        (fun hvis => frozen_not_dying' (hΞ := hΞ) hgroup hfl
          ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd)
        (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hdead) (.reflOld rfl) (.reflOld rfl))
        (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)))
    obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
      (frozen_not_dying' (hΞ := hΞ) hgroup hfl (hold (by simp [Value.initLfts])) hd).elim
    have hvw₁ : Env.VariantsWf D Δ Ω₁ := hw₁.variantsWf hvwΩ (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
    exact h₁.envWrite hF₁ hC₁ ((hw₁.read_disjoint hdisj).mpr hl) hw₂
      fun root root' hlk hrd hwr _ hvisF => by
        have hP : ¬ root.VisibleAlong π_l.projs := fun hvis => frozen_not_dying' (hΞ := hΞ) hgroup hfl
          ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd
        refine h₁.write_cover hlk hrd hwr (hvw₁.root hlk) hP (fun Α => ?_)
          (hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
            (by simp [Value.hardInitLfts]) (dying_not_frozen_hidden (hΞ := hΞ) hgroup hd))
        cases vis_l with
        | true =>
            simp only [Value.toBC, hseq.toBC_latest, if_true]
            exact .mutLoan rfl rfl (lftLe_of_live_or_dead hα) (.reflOld rfl)
        | false =>
            simp only [Value.toBC, hseq.toBC_latest, Bool.false_eq_true, if_false]
            exact .reflOld rfl
  | virtualMutLoan hl hd hα hsrc hout hseq hw =>
    exact horc.envWrite hF hC hl hw fun root root' hlk hrd hwr _ hvisF =>
      horc.write_cover hlk hrd hwr (hvwΩ.root hlk)
        (fun hvis => frozen_not_dying' (hΞ := hΞ) hgroup hfl
          ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd)
        (fun Α => by
          simp only [Value.toBC, hseq.toBC_latest]
          exact .mutLoan rfl rfl (lftLe_of_live_or_dead hα) (.reflOld rfl))
        (hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne) (by simp [Value.hardInitLfts])
          (dying_not_frozen_hidden (hΞ := hΞ) hgroup hd))
  | @fakeMutLoan π α v hr hd hw =>
    exact horc.envWrite hF hC hr hw fun root root' hlk hrd hwr hΩ hvisF => by
      by_cases hvis : root.VisibleAlong π.projs
      · obtain ⟨hfr, -⟩ := hvisF hvis
        obtain rfl : α = none := none_of_dying' (hΞ := hΞ) hgroup hfl hd fun a ha => hfr (by
          subst ha; simp [Value.toBC, BC.Ty.lifetimes])
        exact horc.write_self hlk hrd hwr
      · exact horc.swap_hard hlk hrd hwr (hvwΩ.root hlk) rfl (by simp [Value.escKind]) (.inl hvis) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.hardInitLfts])
          (fun hne => by simp [Value.hardInitLfts] at hne) (fun Α => by
            simp only [Value.toBC]
            exact .mutLoan rfl rfl (BC.LftLe.empty_left _) (.reflOld rfl))
  | @cyclicMutBorrowKeep π ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hr hw =>
    have hdead := hΘ <| BC.LftDead.of_hctx <| (Env.wellFormed_read_at hwf.bindingsWf hr).2.1
    exact horc.envWrite hF hC hr hw fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π.projs
      · exact horc.write_visibleContainer hlk hrd hwr rfl hvis (by simp [Value.IsContentContainer])
          (by simp [Value.IsContentContainer]) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      · exact horc.swap_hard hlk hrd hwr (hvwΩ.root hlk) rfl (by simp [Value.escKind]) (.inl hvis) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.hardInitLfts])
          (fun hne => by simp [Value.hardInitLfts] at hne) (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hdead) (.reflOld rfl) (.reflOld rfl))
  | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr hd hw =>
    exact horc.envWrite hF hC hr hw fun root root' hl hrd hwr _ _ =>
      horc.swap_leaf (by rfl) (by simp [Value.escKind]) hl hrd hwr (hvwΩ.root hl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.IsContentContainer])
        (by simp [Value.hardInitLfts]) (fun hne => by simp [Value.hardInitLfts] at hne)
        (fun Α => by
          cases vis with
          | true =>
              simp only [Value.toBC]
              exact .mutLoan rfl rfl (BC.LftLe.empty_left _) (.reflOld rfl)
          | false => simp only [Value.toBC]; exact .reflOld rfl)
  | @mutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hb hl hd hα hwv
      hw =>
    have hdead : BC.LftDead Θ α :=
      hΘ <| BC.LftDead.of_hctx (BC.LftDead.leDead (BC.LftDead.hctx_of_hidden_live hΞ hX hd)
        (Env.wellFormed_read_at hwf.bindingsWf hb).1)
    exact horc.envWrite hF hC hb hw fun root root' hlk hrd hwr _ hvisF => by
      have hP : ¬ root.VisibleAlong π_b.projs := fun hvis => frozen_not_dying' (hΞ := hΞ) hgroup hfl
        ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd
      have hml : Read root (π_b.projs ++ PathElem.deref :: π_l)
          (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := by
        obtain ⟨hl', hr'⟩ := hl
        rw [show (π_b ++ (PathElem.deref :: π_l)).pos = π_b.pos from rfl, hlk] at hl'
        cases hl'
        exact hr'
      exact horc.cyclicConvert hlk hrd hwr (hvwΩ.root hlk) (.inl hP) hml hwv (lftLe_of_live_or_dead hα)
        (.derefMutBorrow rfl rfl rfl (.base rfl rfl)) rfl rfl rfl rfl rfl
        (fun e d hd' => by
          cases e with
          | deref | loan | bot | var | field | ifThenElse => simp [Value.childAt] at hd' ⊢
          | cycle =>
            simp [Value.childAt] at hd' ⊢
            exact hd'.symm) rfl
        (by simp [Value.hardInitLfts]) rfl (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hdead) (.reflOld rfl) (.reflOld rfl))
  | @pinnedMutBorrowKill π_b π_l π_src vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hd hα hw₁ hsrc hout hseq hw₂ =>
    have hβ := hΘ <| BC.LftDead.of_hctx <|
      (Env.wellFormed_read_at hwf.bindingsWf hb).2.2.2.2.2.2
    have h₁ := horc.envWrite hF hC hb hw₁ fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π_b.projs
      · exact horc.write_visibleLeaf hlk hrd hwr hvis
          ⟨by simp [Value.IsContentContainer], fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl⟩
      · exact horc.write_cover hlk hrd hwr (hvwΩ.root hlk) hvis (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hβ) (.reflOld rfl) (.reflOld rfl))
          (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)))
    obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
      ⟨fun x hx => hold (by
        simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto), .of_leaf rfl fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
    have hvw₁ : Env.VariantsWf D Δ Ω₁ := hw₁.variantsWf hvwΩ (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
    exact h₁.envWrite hF₁ hC₁ ((hw₁.read_disjoint hdisj).mpr hl) hw₂
      fun root root' hlk hrd hwr _ hvisF => by
        have hP : ¬ root.VisibleAlong π_l.projs := fun hvis => frozen_not_dying' (hΞ := hΞ) hgroup hfl
          ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd
        refine h₁.write_cover hlk hrd hwr (hvw₁.root hlk) hP (fun Α => ?_)
          (hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
            (by simp [Value.hardInitLfts]) (dying_not_frozen_hidden (hΞ := hΞ) hgroup hd))
        cases vis_l with
        | true =>
            simp only [Value.toBC, hseq.toBC_latest, if_true]
            exact .mutLoan rfl rfl (lftLe_of_live_or_dead hα) (.reflOld rfl)
        | false =>
            simp only [Value.toBC, hseq.toBC_latest, Bool.false_eq_true, if_false]
            exact .reflOld rfl
  | @pinnedMutBorrowReset π ℓ α₀ β τ_p_0 τ_p τ_c v_c hr hdead hw =>
    exact horc.envWrite hF hC hr hw fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π.projs
      · exact horc.write_visibleContainer hlk hrd hwr rfl hvis (by simp [Value.IsContentContainer])
          (by simp [Value.IsContentContainer]) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      · exact horc.swap_hard hlk hrd hwr (hvwΩ.root hlk) rfl (by simp [Value.escKind]) (.inl hvis) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.hardInitLfts])
          (fun hne => by simp [Value.hardInitLfts] at hne) (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe (hΘ hdead)) (.reflOld rfl) (.reflOld rfl))
  | @pinnedMutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hb hl hd
      hα hwv hw =>
    have hβ := hΘ <| BC.LftDead.of_hctx <|
      (Env.wellFormed_read_at hwf.bindingsWf hb).2.2.2.2.2.2
    exact horc.envWrite hF hC hb hw fun root root' hlk hrd hwr _ _ => by
      have hml : Read root (π_b.projs ++ PathElem.deref :: π_l)
          (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := by
        obtain ⟨hl', hr'⟩ := hl
        rw [show (π_b ++ (PathElem.deref :: π_l)).pos = π_b.pos from rfl, hlk] at hl'
        cases hl'
        exact hr'
      have hP : ¬ root.VisibleAlong π_b.projs ∨
          ((Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c).IsContentContainer ∧
            (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v'_c).IsContentContainer ∧
            (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c
              v'_c).IsContentContainer) :=
        .inr ⟨by simp [Value.IsContentContainer], by simp [Value.IsContentContainer],
          by simp [Value.IsContentContainer]⟩
      exact horc.cyclicConvert hlk hrd hwr (hvwΩ.root hlk) hP hml hwv (lftLe_of_live_or_dead hα)
        (.pinnedMutBorrow rfl rfl rfl (.base rfl rfl)) rfl rfl rfl rfl rfl
        (fun e d hd' => by
          cases e with
          | deref | loan | bot | var | field | ifThenElse => simp [Value.childAt] at hd' ⊢
          | cycle =>
            simp [Value.childAt] at hd' ⊢
            exact hd'.symm) rfl
        (by simp [Value.hardInitLfts]) rfl (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hβ) (.reflOld rfl) (.reflOld rfl))
  | @cyclicMutBorrow π_b π_l π_src vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f v_src Ω₁
      Α_l P_src hb hl hdisj hw₁ hsrc hout hseq hw₂ =>
    have hdead := hΘ <| BC.LftDead.of_hctx <| (Env.wellFormed_read_at hwf.bindingsWf hb).2.1
    have h₁ := horc.envWrite hF hC hb hw₁ fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π_b.projs
      · exact horc.write_visibleLeaf hlk hrd hwr hvis
          ⟨by simp [Value.IsContentContainer], fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl⟩
      · exact horc.write_cover hlk hrd hwr (hvwΩ.root hlk) hvis (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hdead) (.reflOld rfl) (.reflOld rfl))
          (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)))
    obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hb hw₁ fun _ _ hold _ =>
      ⟨fun x hx => hold (by
        simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
        tauto), .of_leaf rfl fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
    /- The give-back into the cyclic mutable loan, at an invisible outer path: the loan is an
       escaped cycle entry (its borrow, at the disjoint `π_b`, is the only one of identifier `ℓ`). -/
    have hvw₁ : Env.VariantsWf D Δ Ω₁ := hw₁.variantsWf hvwΩ (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))
    refine h₁.envWrite hF₁ hC₁ ((hw₁.read_disjoint hdisj).mpr hl) hw₂ fun root root' hlk hrd hwr _ hvisF => ?_
    have hP : ¬ root.VisibleAlong π_l.projs := fun hvis => by
      have := (hvisF hvis).2 [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
      simp [Value.isCycleEntry] at this
    have hesc : (Value.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs).EscapedAt root π_l.projs := by
      refine .inr ⟨ℓ, rfl, fun S T y hPS hT hy hid => ?_⟩
      have hq : EnvRead Ω₁ ⟨π_l.pos, S⟩ y := .base hlk hy
      have hSl : Path.IsPrefix ⟨π_l.pos, S⟩ π_l := ⟨rfl, ⟨T, hPS.symm⟩⟩
      rcases EnvWrite.read_cases hw₁ hq with ⟨hd, hq₀⟩ | ⟨S', hqe, hS'⟩ |
          ⟨S', hpe, hS'ne, old, hold, hwo⟩
      · have he := hwf.borrowUnique hb hq₀ (by simp [Value.mutBorrowId]) hid
        exact hdisj.1 (he ▸ hSl)
      · cases S' with
        | nil =>
            obtain rfl : y = _ := Read.det hS' (.base rfl rfl)
            simp [Value.mutBorrowId] at hid
        | cons e S' =>
            obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hS'
            cases e with
            | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hd
      · cases S' with
        | nil => exact hS'ne rfl
        | cons e₁ S' =>
            have he := hwf.borrowUnique hb hold (by simp [Value.mutBorrowId])
              (hwo.mutBorrowId_cons ▸ hid)
            rw [he] at hpe
            have := congrArg (fun p : Path => p.projs.length) hpe
            simp at this
    refine h₁.write_cover hlk hrd hwr (hvw₁.root hlk) hP (fun Α => ?_)
      (hnew_of_obligated (fun _ _ _ _ _ _ hne => by cases hne) (.inr hesc))
    cases vis_l with
    | true =>
        simp only [Value.toBC, hseq.toBC_latest, if_true]
        exact .reflOld rfl
    | false =>
        simp only [Value.toBC, hseq.toBC_latest, Bool.false_eq_true, if_false]
        exact .reflOld rfl
  | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr hdead hl hw =>
    exact horc.envWrite hF hC hr hw fun root root' hl hrd hwr _ _ =>
      horc.swap_leaf (by rfl) (by simp [Value.escKind]) hl hrd hwr (hvwΩ.root hl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.IsContentContainer])
        (fun a ha => by cases res with | false | true => simpa [Value.hardInitLfts] using ha)
        (fun _ _ _ _ _ _ _ hne => by cases hne)
        (fun Α => by
          cases res with
          | true =>
              simp only [Value.toBC]
              exact .resBorrow (α := some α) (α' := some α) (β := none) (β' := β)
                (τ_p := latestFuture τ_p τs) (τ'_p := latestFuture τ_p τs) (τ_f := τ_f)
                (τ'_f := τ_f) rfl (by cases β with | none | some => rfl) (.reflOld rfl) (.deadLe (hΘ hdead))
                (.reflOld rfl) (.reflOld rfl)
          | false =>
              simp only [Value.toBC]
              exact .mutBorrow rfl rfl (.deadLe (hΘ hdead)) (.reflOld rfl) (.reflOld rfl))
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hd hdisj hsrc hout hseq hvb hvb' hβ hvis hvl hvl' hvl'' hw₁ hw₂ =>
    subst hvb hvb' hβ hvis hvl hvl' hvl''
    have h₁ := horc.envWrite hF hC hl hw₁ fun root root' hlk hrd hwr _ hvisF => by
      have hP : ¬ root.VisibleAlong π_l.projs := fun hvis => frozen_not_dying' (hΞ := hΞ) hgroup hfl
        ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd
      refine horc.write_cover hlk hrd hwr (hvwΩ.root hlk) hP (fun Α => ?_) ?_
      · cases res_l with
        | false | true =>
            cases vis with
            | false | true => cases β_l with | none | some => simp [Value.toBC]; exact .reflOld rfl
      · cases res_l with
        | true =>
            exact hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
              (by simp [Value.hardInitLfts]) (dying_not_frozen_hidden (hΞ := hΞ) hgroup hd)
        | false =>
            refine hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne) ?_
            cases vis with
            | false =>
              cases β_l with
              | none | some =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, Option.isNone_none, Option.isSome_none, Option.isNone_some, Option.isSome_some, Option.getD_none, Option.getD_some]
                exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                  cases e with
                  | deref | loan | bot | var | cycle | field | ifThenElse =>
                      simp [Value.childAt] at hc
            | true =>
              cases β_l with
              | some =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, Option.isNone_some, Option.isSome_some, Option.getD_some]
                exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                  cases e with
                  | deref | loan | bot | var | cycle | field | ifThenElse =>
                      simp [Value.childAt] at hc
              | none =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, Option.isNone_none, Option.isSome_none, Option.getD_none]
                exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                  cases e with
                  | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
                  | loan =>
                    simp [Value.childAt] at hc
                    subst hc
                    exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                      cases e with
                      | deref | loan | bot | var | cycle | field | ifThenElse =>
                        simp [Value.childAt] at hc
    obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₁ fun _ _ hold _ =>
      (frozen_not_dying' (hΞ := hΞ) hgroup hfl (hold (by simp [Value.initLfts])) hd).elim
    have hvw₁ : Env.VariantsWf D Δ Ω₁ := hw₁.variantsWf hvwΩ Value.resBorrowActivate_loan_variantsWf
    exact h₁.envWrite hF₁ hC₁ ((hw₁.read_disjoint hdisj).mpr hb) hw₂
      fun root root' hlk hrd hwr _ hvisF => by
        have hP : ¬ root.VisibleAlong π_b.projs := fun hvis => frozen_not_dying' (hΞ := hΞ) hgroup hfl
          ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd
        refine h₁.write_cover hlk hrd hwr (hvw₁.root hlk) hP (fun Α => ?_)
          (hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
            (by simp [Value.hardInitLfts]) (dying_not_frozen_hidden (hΞ := hΞ) hgroup hd))
        cases res_b with | false | true => simp [Value.toBC, hseq.toBC_latest]; exact .reflOld rfl
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl hrv hd hvb hvb' hwv hβ hvis hvl hvl' hvl'' hw =>
    subst hvb hvb' hβ hvis hvl hvl' hvl''
    have hc : v'_c.toBC = v_c.toBC := hwv.toBC_congr hrv (by cases res_b with | false | true => simp [Value.toBC])
    exact horc.envWrite hF hC hl hw fun root root' hlk hrd hwr _ hvisF => by
      have hP : ¬ root.VisibleAlong π_l.projs := fun hvis => frozen_not_dying' (hΞ := hΞ) hgroup hfl
        ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd
      refine horc.write_cover hlk hrd hwr (hvwΩ.root hlk) hP (fun Α => ?_) ?_
      · cases res_l with
        | false | true =>
            cases vis with
            | false | true => cases β_l with | none | some => simp [Value.toBC, hc]; exact .reflOld rfl
      · cases res_l with
        | true =>
            exact hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
              (by simp [Value.hardInitLfts]) (dying_not_frozen_hidden (hΞ := hΞ) hgroup hd)
        | false =>
            refine hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne) ?_
            have hcrl : ∀ vis'' β'', (Value.cyclicResLoan vis'' ℓ Α_c β₀ β'' τ_f_l τ_s_l v'_c).HardWithin
                {β₀} := fun vis'' β'' => .of_children (by simp [Value.hardInitLfts]) rfl
              fun e c hc hfs => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp_all [Value.forgetSourceAt, Value.childAt]
            cases vis with
            | false =>
              cases β_l with
              | none | some =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, Option.isNone_none, Option.isSome_none, Option.isNone_some, Option.isSome_some, Option.getD_none, Option.getD_some]
                exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc hfs => by
                  cases e with
                  | deref | loan | bot | var | cycle | field | ifThenElse =>
                    simp [Value.childAt, Value.forgetSourceAt] at hc hfs
            | true =>
              cases β_l with
              | some =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, Option.isNone_some, Option.isSome_some, Option.getD_some]
                exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc hfs => by
                  cases e with
                  | deref | loan | bot | var | cycle | field | ifThenElse =>
                    simp [Value.childAt, Value.forgetSourceAt] at hc hfs
              | none =>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false, Option.isNone_none, Option.isSome_none, Option.getD_none]
                exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc hfs => by
                  cases e with
                  | deref | bot | var | cycle | field | ifThenElse =>
                    simp [Value.childAt] at hc hfs
                  | loan =>
                    simp [Value.childAt, Value.forgetSourceAt] at hc hfs
                    subst hc
                    exact (hcrl _ _).mono (by simp [Value.hardInitLfts])
  | @cyclicResBorrow π_l π_b π_src vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p v_src Ω₁
      P_src Α_b hl hb hdisj hsrc hout hseq hw₁ hw₂ =>
    have h₁ := horc.envWrite hF hC hl hw₁ fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π_l.projs
      · exact horc.write_visibleLeaf hlk hrd hwr hvis
          ⟨by simp [Value.IsContentContainer], fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl⟩
      · exact horc.write_cover hlk hrd hwr (hvwΩ.root hlk) hvis
          (fun Α => by cases vis with | false | true => simp only [Value.toBC]; exact .reflOld rfl)
          (hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne)
            (.of_leaf (by simp [Value.hardInitLfts]) rfl (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)))
    obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hl hw₁ fun _ _ hold _ =>
      ⟨fun x hx => hold (by
        cases vis with
        | false => simpa [Value.toBC, Value.initLfts] using hx
        | true =>
            simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
              at hx ⊢
            tauto), .of_leaf rfl fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
    /- The cyclic reserved borrow, an escaped cycle entry, becomes a mutable borrow over the
       retained content,
       at an invisible outer path. -/
    have hvw₁ : Env.VariantsWf D Δ Ω₁ := hw₁.variantsWf hvwΩ Value.VariantsWf.mutLoan
    refine h₁.envWrite hF₁ hC₁ ((hw₁.read_disjoint hdisj).mpr hb) hw₂ fun root root' hlk hrd hwr _ hvisF => ?_
    have hP : ¬ root.VisibleAlong π_b.projs := fun hvis => by
      have := (hvisF hvis).2 [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
      simp [Value.isCycleEntry] at this
    refine h₁.write_cover hlk hrd hwr (hvw₁.root hlk) hP (fun Α => ?_)
      (hnew_of_obligated (fun _ _ _ _ _ _ hne => by cases hne) (.inr (.inl rfl)))
    simp only [Value.toBC, hseq.toBC_latest]
    exact .reflOld rfl
  | @cyclicResBorrowMutReturn π_l π_src Pi_b vis ℓ Α_c β₀ β_l β_b β'_l τ_f τ_b_0 τ_b τ_p τs τs'
      v_c v'_c v_p v_f v'_f v_src P_src Α_l hl hrv hd hwv hseq₁ hsrc hout hseq₂ hβ hv hw =>
    subst hβ hv
    exact horc.envWrite hF hC hl hw fun root root' hlk hrd hwr _ hvisF => by
      have hP : ¬ root.VisibleAlong π_l.projs := fun hvis => frozen_not_dying' (hΞ := hΞ) hgroup hfl
        ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts]))) hd
      refine horc.write_cover hlk hrd hwr (hvwΩ.root hlk) hP (fun Α => ?_)
        (hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
          (by simp [Value.hardInitLfts]) (dying_not_frozen_hidden (hΞ := hΞ) hgroup hd))
      cases vis with
      | true =>
          simp only [Value.toBC, hseq₂.toBC_latest, if_true]
          exact .mutLoan rfl rfl (BC.LftLe.endLft_left _) (.reflOld rfl)
      | false =>
          simp only [Value.toBC, hseq₂.toBC_latest, Bool.false_eq_true, if_false]
          exact .reflOld rfl
  | cyclicResBorrowKeep hr hdead hl hw =>
    exact horc.envWrite hF hC hr hw fun root root' hl hrd hwr _ _ =>
      horc.swap_leaf (by rfl) (by simp [Value.escKind]) hl hrd hwr (hvwΩ.root hl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.IsContentContainer])
        (fun a ha => by simpa [Value.hardInitLfts] using ha)
        (fun _ _ _ _ _ _ _ hne => by cases hne)
        (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe (hΘ hdead)) (.reflOld rfl) (.reflOld rfl))
  | @activatedResBorrow π α α' β β' τ_p τ_f v_b hr hα hβ hw =>
    subst hα hβ
    exact horc.envWrite hF hC hr hw fun root root' hlk hrd hwr hΩ hvisF => by
      by_cases hvis : root.VisibleAlong π.projs
      · obtain ⟨hfr, -⟩ := hvisF hvis
        rw [endLft_of_frozen' (hΞ := hΞ) (α := α) hgroup hfl fun a ha => hfr (by
            subst ha; simp [Value.toBC, BC.Ty.lifetimes]),
          endLft_of_frozen' (hΞ := hΞ) (α := β) hgroup hfl fun a ha => hfr (by
            subst ha; simp [Value.toBC, BC.Ty.lifetimes])] at hwr
        exact horc.write_self hlk hrd hwr
      · exact horc.swap_hard hlk hrd hwr (hvwΩ.root hlk) rfl (by simp [Value.escKind]) (.inl hvis) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.hardInitLfts])
          (fun hne => by simp [Value.hardInitLfts] at hne) (fun Α => by
            simp only [Value.toBC]
            exact .resBorrow rfl rfl (BC.LftLe.endLft_left _) (BC.LftLe.endLft_right hΘ _)
              (.reflOld rfl) (.reflOld rfl))
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd _ hw =>
    exact horc.envWrite hF hC hr hw fun root root' hlk hrd hwr hΩ hvisF => by
      cases res with
      | false =>
          exact horc.swap_same hlk hrd hwr (hvwΩ.root hlk) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) rfl
            (by simp [Value.IsContentContainer]) (by cases vis with | false | true => simp [Value.toBC]) rfl rfl
            (fun _ _ _ _ _ _ hne => by cases hne)
      | true =>
          by_cases hvis : root.VisibleAlong π.projs
          · obtain ⟨hfr, -⟩ := hvisF hvis
            obtain rfl : α = none := none_of_dying' (hΞ := hΞ) hgroup hfl hd fun a ha => hfr (by
              subst ha; simp [Value.toBC, BC.Ty.lifetimes])
            exact horc.write_self hlk hrd hwr
          · exact horc.swap_hard hlk hrd hwr (hvwΩ.root hlk) rfl (by simp [Value.escKind]) (.inl hvis) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
              (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun a ha => ha)
              (fun _ _ _ _ _ _ _ hne => by cases hne) (fun Α => by
                simp only [Value.toBC]
                exact .resLoan rfl rfl (.deadLe (hΘ hd)) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
                  (.reflOld rfl))
  | @activatedResLoan π α α' β β' τ_p τ_c τ_f v_l hr hα hβ hw =>
    subst hα hβ
    exact horc.envWrite hF hC hr hw fun root root' hlk hrd hwr hΩ hvisF => by
      by_cases hvis : root.VisibleAlong π.projs
      · obtain ⟨hfr, -⟩ := hvisF hvis
        rw [endLft_of_frozen' (hΞ := hΞ) (α := α) hgroup hfl fun a ha => hfr (by
            subst ha; simp [Value.toBC, BC.Ty.lifetimes]),
          endLft_of_frozen' (hΞ := hΞ) (α := β) hgroup hfl fun a ha => hfr (by
            subst ha; simp [Value.toBC, BC.Ty.lifetimes])] at hwr
        exact horc.write_self hlk hrd hwr
      · exact horc.swap_hard hlk hrd hwr (hvwΩ.root hlk) rfl (by simp [Value.escKind]) (.inl hvis) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (fun e _ => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (by simp [Value.hardInitLfts])
          (fun hne => by simp [Value.hardInitLfts] at hne) (fun Α => by
            simp only [Value.toBC]
            exact .resLoan rfl rfl (BC.LftLe.endLft_right hΘ _) (BC.LftLe.endLft_left _)
              (.reflOld rfl) (.reflOld rfl) (.reflOld rfl))
  | enlargeCyclicSets he =>
    exact horc.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)

/-- **A checked run of `Reorg-EndLifetimes` keeps `outer_revealed_covered`**, with `outer_frozen`,
    the absence of visible outer cycle entries and the hidden lifetimes. -/
theorem ReorgEnd.Checked.outerRevealedCoveredAt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {X : List Lifetime} {Ξ Θ : BC.LftCtx} {Ω Ω' : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd.Checked D Δ Ξ Ω Ω')
    {Γf : BC.LftCtx} (hF : Env.OuterFramesFrozen Γf Ω) (hC : Ω.OuterCycleFree)
    (hX : ∀ a, a ∈ Ω.hidden ↔ a ∈ X)
    (horc : Env.OuterRevealedCoveredAt D Δ (Γ.kill Alpha) X Θ Ω)
    (hΞ : ∀ a, a ∈ Ξ.live ↔ a ∈ (Γ.kill Alpha).live ∨ a ∈ X := by
      first
        | exact fun a => BC.LftCtx.extend_nil_live _ _ a
        | exact fun a => Env.hctx_live_mem_iff _ _ a)
    (hΘ : ∀ {α}, BC.LftDead Ξ α → BC.LftDead Θ α := by
      first
        | exact fun h => h
        | exact fun h => BC.LftDead.of_live_iff hΞ h)
    (hfl : ∀ a ∈ Γf.frozen, a ∈ Γ.frozen ∨ a ∈ X := by first | exact fun _ h => .inl h) :
    Env.OuterRevealedCoveredAt D Δ (Γ.kill Alpha) X Θ Ω' ∧ Env.OuterFramesFrozen Γf Ω' ∧
      Ω'.OuterCycleFree ∧ ∀ a, a ∈ Ω'.hidden ↔ a ∈ X := by
  induction hsteps with
  | refl => exact ⟨horc, hF, hC, hX⟩
  | tail _ hlast ih =>
      obtain ⟨ho, hFb, hCb, hh⟩ := ih
      obtain ⟨hwfs, -, hstep, -⟩ := hlast
      obtain ⟨hFc, hCc⟩ := hstep.outerFramesFrozen_of_live hFb hCb fun a h => (hfl a h).elim
        (fun h => (hΞ a).2 (.inl (hgroup.frozen_live h))) fun h => (hΞ a).2 (.inr h)
      exact ⟨hstep.outerRevealedCoveredAt hgroup hwfs hFb hCb hh ho hΞ hΘ hfl, hFc, hCc,
        fun a => hstep.hidden_perm.mem_iff.trans (hh a)⟩

end BorrowCheck.LLBCA

end
