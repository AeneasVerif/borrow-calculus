module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerFresh
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19ViewKS395
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19LiveKS401
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MbSynCaller443
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.NfSynCaller537
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned

/-!
# The G-19 carry: hidden initial lifetimes reached from the caller's live lifetimes

Proof-only (`reports/bc3-inv-g19.md` §2.2, `reports/bc3-hcs-design-v17.md` R27.9 #4).

`Env.InitProtAt Z Ω u`: every hidden initial lifetime of `u` (`Value.initLfts`, the initial
lifetimes BC sees) is reached from `Z` along the anchor pairs of `Ω`. Its rooted form
`Env.InitRootedAt Z Ω u` also places the non-hidden initial lifetimes in `Z`; this is the
per-binding form of the depth-indexed `Env.OuterFrz Z k`, which the callee carry `Env.FrzCarry`
(a field of `Env.KillCarry`) already transports across every callee step, for **every** `Z` in the
tracked set. The carry of a call is therefore the rooted form at depth `0` of the callee
(`CallerInitProt`), established from the caller's environment before the operands are evaluated
(`Env.NamedInitRooted`), e.g. from L7.1 (`Env.NamedInitRooted.of_simInvariant`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: the hidden initial lifetimes of `u` are reached from `Z` in `Ω`. -/
def Env.InitProtAt (Z : Finset Lifetime) (Ω : Env) (u : Value) : Prop :=
  ∀ a ∈ u.initLfts, a ∈ Ω.hidden → a ∈ Ω.reach Z

/-- Proof-only: the initial lifetimes of `u` are in `Z` or reached from `Z` in `Ω`. -/
def Env.InitRootedAt (Z : Finset Lifetime) (Ω : Env) (u : Value) : Prop :=
  u.initLfts ⊆ Z ∪ Ω.reach Z

/-- Proof-only: every named binding of `Ω`, in every frame, is rooted at `Z`. -/
def Env.NamedInitRooted (Z : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (x : String) (u : Value), (BC.Binder.named x, u) ∈ Ω.bindings → Env.InitRootedAt Z Ω u

/-- Proof-only: the G-19 carry of a call made in `Γ` from `Ω`, at a named binding `u` of the
    caller's frame after the call (in `Ω'`): for every set `Z` of the caller's live lifetimes
    rooting the named bindings of `Ω`, `u` is rooted at `Z` in `Ω'`. -/
def CallerInitProt (Γ : BC.LftCtx) (Ω Ω' : Env) (u : Value) : Prop :=
  ∀ Z : Finset Lifetime, Z ⊆ Γ.live → Env.NamedInitRooted Z Ω → Env.InitRootedAt Z Ω' u

/-! ### The anchor half (plan 7c′ step C, round m205B; lemmas in `Call/Frame/AnchProt.lean`) -/

/-- Proof-only (m198's `Env.NamedAnchRooted`, at every frame): the named bindings satisfy the
    peeled per-root form of `outer_anchor` against `Z` and what `Z` reaches. -/
def Env.NamedAnchRooted_m201I (Z : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value), (BC.Binder.named x, root) ∈ Ω.bindings →
    root.AnchStoredP_m155I (Z ∪ Ω.reach Z)

/-- Proof-only (m201's addition to step C): the BC views of the named bindings are rooted at `Z`
    (the half of `Env.OuterFrzB_m155I` that `Env.NamedInitRooted` does not give). -/
def Env.NamedViewRooted_m201I (Z : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (x : String) (u : Value), (BC.Binder.named x, u) ∈ Ω.bindings →
    u.toBC.lifetimes ⊆ Z ∪ Ω.reach Z

/-- Proof-only (step C, m201's corrected `CallerAnchProt`): the anchor half of the facts carried
    at a named binding `u` of the caller's frame after a call made in `Γ` from `Ω`: for every set
    `Z` of the caller's live lifetimes rooting the initial lifetimes, the BC views and the
    per-root form of the named bindings of `Ω`, `u` satisfies the per-root form against `Z` and
    what it reaches in `Ω'`. -/
def CallerAnchProt_m201I (Γ : BC.LftCtx) (Ω Ω' : Env) (u : Value) : Prop :=
  ∀ Z : Finset Lifetime, Z ⊆ Γ.live → Env.NamedInitRooted Z Ω → Env.NamedViewRooted_m201I Z Ω →
    Env.NamedAnchRooted_m201I Z Ω → u.AnchStoredP_m155I (Z ∪ Ω'.reach Z)

/-- Proof-only (TRAP #4B): per-binding outer facts of a caller binding `u` kept across a call
    `(Γ, Ω) ↦ (Γ', Ω')`, inherited directly from the callee return invariant `hi_b` (where
    `Γ_l_b.frozen = Γ.live` and `Γ_l_b.live = Γ'.live`) for the callee-added eliminated lifetimes
    `Γ'.live \ Γ.live`. -/
def CallerElimFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : BC.LftCtx) (Ω' : Env)
    (u : Value) : Prop :=
  u.FreshCovered D Δ (Env.hctx Γ' Ω') (Γ'.live \ Γ.live) ∧
  u.ContainerViewKS_m395A D Δ (Env.hctx Γ' Ω')
    (fun α₀ a => a ∈ Γ'.live \ Γ.live ∨
      (a ∈ Ω'.hidden ∧ a ∈ Env.prot Γ' Ω' ∧ a ∉ Ω'.reach Γ.live ∧ a ≠ α₀)) ∧
  u.ContainerSelfViewKS D Δ (Env.hctx Γ' Ω') Γ' Ω' Γ.live

/-- Proof-only: the facts carried at a named binding of the caller's frame after a call: the
    container facts (`CallerFreshFacts`), the G-19 carry (`CallerInitProt`), round m205B (plan
    7c′ step C, `reports/bc3-wI-m201.md`) its anchor half (`CallerAnchProt_m201I`) and, round
    m395A (`reports/bc3-wA-m395.md`), the depth-0 view kill-steps of the lifetimes fresh at the
    call (`CallerViewKS_m395A`, read by the CallPtr's `End {γ}` for E1) and, round m401B
    (`reports/bc3-wB-m401.md`, route O of `reports/bc3-wI-m397.md`), the depth-0 view-less live
    forms (`CallerLiveForms_m401`, read by the same `End {γ}` for E1 at the view-less borrows) and,
    round m443A (`reports/bc3-wA-m443.md`), the caller's own frame off the folded spine at every
    set of live lifetimes whose rest is fresh at the call (`CallerMbSyn_m443A`, read by the same
    `End {γ}`: its new subjects sit at no pinnable position at the End's entry) and, round m537A
    (`reports/bc3-wA-m537.md`), its loan twin (`CallerNfSyn_m537`, read by the same `End {γ}`: its
    landing sites at the caller's relevant roots are off the folded spines), and the per-binding
    outer facts for callee-eliminated lifetimes `Γ'.live \ Γ.live` (`CallerElimFacts`). -/
def CallerFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (Γ' : BC.LftCtx) (Ω' : Env) (u : Value) : Prop :=
  CallerFreshFacts D Δ Γ Ω Γ' Ω' u ∧ CallerInitProt Γ Ω Ω' u ∧ CallerAnchProt_m201I Γ Ω Ω' u ∧
    CallerViewKS_m395A D Δ Γ Ω Γ' Ω' u ∧ CallerLiveForms_m401 D Δ Γ Ω Γ' Ω' u ∧
    CallerMbSyn_m443A Γ Ω Ω' u ∧ CallerNfSyn_m537 Γ Ω Ω' u ∧ CallerElimFacts D Δ Γ Γ' Ω' u

/-- The rooted form gives `Env.InitProtAt` when `Z` holds no hidden lifetime. -/
theorem Env.InitRootedAt.initProtAt {Z : Finset Lifetime} {Ω : Env} {u : Value}
    (h : Env.InitRootedAt Z Ω u) (hZ : ∀ a ∈ Ω.hidden, a ∉ Z) : Env.InitProtAt Z Ω u := by
  intro a ha hh
  rcases Finset.mem_union.mp (h ha) with hz | hr
  · exact absurd hz (hZ a hh)
  · exact hr

/-- The rooted form grows along a change of the environment keeping every anchor pair, for a
    value with no more initial lifetimes. -/
theorem Env.InitRootedAt.mono {Z : Finset Lifetime} {Ω Ω' : Env} {u u' : Value}
    (h : Env.InitRootedAt Z Ω u) (hu : u'.initLfts ⊆ u.initLfts)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.InitRootedAt Z Ω' u' :=
  hu.trans (h.trans (Finset.union_subset_union subset_rfl
    (Env.reach_mono_of_anchors subset_rfl ha)))

/-- **Establishment from L7.1**: in a simulated environment, every named binding is rooted at
    the live lifetimes. Its initial lifetimes are live in `Γ ∪ hidden(Ω)` (`all_live`), and the
    hidden ones are protected (`hidden_pinned`). -/
theorem Env.NamedInitRooted.of_simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω) : Env.NamedInitRooted Γ.live Ω := by
  intro x u hu a ha
  have hmem : (BC.Binder.named x, u) ∈ (Env.consAnonList [] Ω).bindings := by
    simpa only [Env.consAnonList] using hu
  have hv := Value.AllValidLifetimes.hctx_iff.mp (hi.core.wellFormedAndLive.allLive _ hmem)
  simp only [Env.consAnonList] at hv
  rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 (Value.initLfts_live u hv a ha) with h | h
  · exact Finset.mem_union_left _ h
  · have hp := hi.hiddenPinned x u (by simpa only [Env.consAnonList] using hu)
    simp only [Env.consAnonList] at hp
    exact Finset.mem_union_right _
      (hp (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h, ha⟩))

/-! ### Operand evaluation -/

/-- Writing a moved-out bottom adds no initial lifetime. -/
theorem Write.initLfts_bot {u u' : Value} {P : PathElems} {τ : BC.Ty}
    (hw : Write u P (.bot none τ) u') : u'.initLfts ⊆ u.initLfts := by
  obtain ⟨old, -, hr, -, -⟩ := Write.split (π₀ := P) (π₁ := []) (by simpa using hw)
  exact Write.initLfts_mono hw hr (by simp [Value.initLfts])

/-- A write at a path changes at most one binding (in any frame), by a `Write` of the new
    value. -/
theorem EnvWrite.named_mem_any {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') {x : String} {u' : Value}
    (hmem : (BC.Binder.named x, u') ∈ Ω'.bindings) :
    ∃ u, (BC.Binder.named x, u) ∈ Ω.bindings ∧ (u' = u ∨ ∃ P, Write u P new u') := by
  cases hw with
  | @base root root' hl hwr hΩ =>
      subst hΩ
      obtain ⟨⟨b, w₀⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
      change w₀ = root at heq
      subst w₀
      rw [Env.bindings_update _ _ _ hg] at hmem
      rcases List.mem_or_eq_of_mem_set hmem with hm | he
      · exact ⟨u', hm, .inl rfl⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨root, List.mem_of_getElem? hg, .inr ⟨π.projs, hwr⟩⟩

/-- Proof-only: every named binding of `Ω'` (in any frame) comes from a named binding of `Ω`
    with no more initial lifetimes. -/
def NamedInitShrink (Ω Ω' : Env) : Prop :=
  ∀ {x : String} {u' : Value}, (BC.Binder.named x, u') ∈ Ω'.bindings →
    ∃ u, (BC.Binder.named x, u) ∈ Ω.bindings ∧ u'.initLfts ⊆ u.initLfts

theorem NamedInitShrink.refl (Ω : Env) : NamedInitShrink Ω Ω :=
  fun hmem => ⟨_, hmem, subset_rfl⟩

theorem NamedInitShrink.trans {Ω Ω₁ Ω₂ : Env} (h : NamedInitShrink Ω Ω₁)
    (h' : NamedInitShrink Ω₁ Ω₂) : NamedInitShrink Ω Ω₂ := by
  intro x u' hmem
  obtain ⟨u₁, hm₁, hs₁⟩ := h' hmem
  obtain ⟨u, hm, hs⟩ := h hm₁
  exact ⟨u, hm, hs₁.trans hs⟩

theorem Env.consAnonList_named_mem_any {held : List Value} {Ω : Env} {x : String}
    {u : Value} :
    (BC.Binder.named x, u) ∈ (Env.consAnonList held Ω).bindings ↔
      (BC.Binder.named x, u) ∈ Ω.bindings := by
  rw [Env.bindings_consAnonList, List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨v, -, hv⟩ := List.mem_map.mp h
      simp at hv
    · exact h
  · exact .inr

theorem NamedInitShrink.consAnonList {held held' : List Value} {Ω Ω' : Env}
    (h : NamedInitShrink (Env.consAnonList held Ω) (Env.consAnonList held' Ω')) :
    NamedInitShrink Ω Ω' := by
  intro x u' hmem
  obtain ⟨u, hm, hs⟩ := h (Env.consAnonList_named_mem_any.mpr hmem)
  exact ⟨u, Env.consAnonList_named_mem_any.mp hm, hs⟩

private theorem namedInitShrink_chain {Ωs : List Env} {n : Nat} (hn : n < Ωs.length)
    (h : ∀ i (hi : i + 1 < Ωs.length), NamedInitShrink Ωs[i] Ωs[i + 1]) :
    NamedInitShrink Ωs[0] Ωs[n] := by
  induction n with
  | zero => exact NamedInitShrink.refl _
  | succ k ih => exact NamedInitShrink.trans (ih (by omega)) (h k hn)

/-- **Operand evaluation only moves values out**: a named binding after it has no more initial
    lifetimes than before. -/
theorem EvalOp.namedInitShrink {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (h : EvalOp D Δ Γ Ω op v Ω') : NamedInitShrink Ω Ω' := by
  induction h with
  | move _ _ _ _ hw =>
      intro x u' hmem
      obtain ⟨u, hm, hu⟩ := EnvWrite.named_mem_any hw hmem
      rcases hu with rfl | ⟨P, hwr⟩
      · exact ⟨u', hm, subset_rfl⟩
      · exact ⟨u, hm, Write.initLfts_bot hwr⟩
  | copy _ _ _ hΩ =>
      subst hΩ
      exact NamedInitShrink.refl _
  | lit _ _ hΩ =>
      subst hΩ
      exact NamedInitShrink.refl _
  | literalValue _ _ hΩ =>
      subst hΩ
      exact NamedInitShrink.refl _
  | tuple _ _ henvs h0 hlast _ _ ih =>
      subst h0 hlast
      exact namedInitShrink_chain (by omega)
        (fun i hi => NamedInitShrink.consAnonList (ih i (by omega)))
  | cons _ _ henvs h0 _ _ _ _ _ _ _ _ _ hlast ih =>
      subst h0 hlast
      exact namedInitShrink_chain (by omega)
        (fun i hi => NamedInitShrink.consAnonList (ih i (by omega)))

/-- The arguments of a call, evaluated in sequence and held, only move values out. -/
theorem EvalOp.chain_namedInitShrink {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} (h0 : Ωs 0 = Ω)
    (hchain : ∀ k < ops.length, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)) op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) :
    ∀ k ≤ ops.length, NamedInitShrink Ω (Ωs k) := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [h0]
      exact NamedInitShrink.refl _
  | succ k ih =>
      intro hk
      exact NamedInitShrink.trans (ih (by omega)) (NamedInitShrink.consAnonList (EvalOp.namedInitShrink
        (hchain k (by omega) ops[k] (List.getElem?_eq_getElem (by omega)))))

/-- `Env.NamedInitRooted` across a change of the environment that only shrinks the named
    bindings and keeps the anchor pairs. -/
theorem Env.NamedInitRooted.of_shrink {Z : Finset Lifetime} {Ω Ω' : Env}
    (h : Env.NamedInitRooted Z Ω) (hs : NamedInitShrink Ω Ω')
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.NamedInitRooted Z Ω' := by
  intro x u' hmem
  obtain ⟨u, hm, hsub⟩ := hs hmem
  exact (h x u hm).mono hsub ha

end BorrowCheck.LLBCA.Call

end
