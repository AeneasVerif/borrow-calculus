module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact103
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf

@[expose] public section

/-! # Alternative F′ of `fks_view_all`: held forms, `popFrame`, the REAL residue (round m107B, F1″)

Proof-only (`reports/bc3-wB-m107.md`, round F1″ of `reports/bc3-wB-m103.md` cp. 7).

* `Value.ForgetContextHeld_m107B`, `Env.SimInvariant.killStep_forgetContextHeld_m107B`,
  `Env.FksViewAllFH_m107B`, `Env.SimInvariant.fksViewAllFH_m107B`: **the theorem of round m93B at a
  state with held values** (`Ω_H = consAnonList held Ω`). A held value is an anonymous binding but
  not a forgettability source (it is not droppable), so the anonymous case asks a persistent
  position (`held.length ≤ pos`). Path-level forms: `Env.SimInvariant.killStep_forgetRead_m107B`,
  `Env.SimInvariant.killStep_anonRead_m107B`.
* `Env.HiddenWf.visible_view_not_hidden_m107B`: a mutable borrow at a visible path has a view
  that is not hidden (`hidden_wf`); so the hidden half of F′ needs no visibility premise
  (`Env.FksViewUnseen_m99B.hiddenAny_m107B`).
* `Env.SimInvariant.hiddenView_mem_chain_held_m107B`,
  `Env.SimInvariant.hiddenView_not_insideFoldedHiding_held_m107B`: the chain lemma of round
  m103B with held values (a hidden view `a ≠ α₀` lies in `chain(α₀)`).
* `Env.FksViewUnseen_m99B.outerSub_pop_m107B`, `Env.FksViewUnseen_m99B.popFrame_m107B`,
  `Env.SimInvariant.fksViewUnseen_popFrame_m107B`: **the `popFrame` twin** of
  `Env.FksViewKillProt.outerSub_pop`. The callee's bindings become anonymous: the outer half moves
  as P2-K's (the outer positions are outer positions of the source with the same bindings); the
  hidden half moves because its subjects are never visible.
* `Env.FksVAChangedH_m107B`: **the REAL-step residue `Env.FksVAChanged_m77B` restated for F′**
  (premise `a ∈ Ω'.hidden`: a REAL step acts in a named current-frame binding, where F′ has only
  its hidden half); `Env.FksVAChanged_m77B.hidden_m107B` (weakening),
  `Env.FksVAChangedH_m107B.of_unseen_m107B` (implied by F′ at the target),
  `Env.FksVAChangedH_m107B.of_noH3_m107B` (vacuity: no H3 member, i.e. no borrow with a hidden
  protected initial lifetime and a hidden view at a pinnable position, given that the step's
  changed borrows are at pinnable positions), `Env.SimInvariant.h3_prot_m107B` (an H3 member's
  initial lifetime is protected, `hidden_pinned2`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The theorem of round m93B with held values -/

/-- Proof-only (round m107B): **the forgettability contexts at a state with `h` held values**:
    `Value.ForgetContextAlong_m93B` whose anonymous case is restricted to a persistent position
    (`h ≤ pos`; the `h` held bindings on top are anonymous but not droppable). -/
def Value.ForgetContextHeld_m107B (h pos : Nat) (b : BC.Binder) (v : Value) (P : PathElems) :
    Prop :=
  (b = .anon ∧ h ≤ pos) ∨ v.ForgetBlockedAlong P ∨
    ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (u : Value) (r : LoanId),
      P = Q ++ e :: R ∧ Read v Q u ∧ u.resLoanFlag = some (r, false)

/-- A held forgettability context is a forgettability context. -/
theorem Value.ForgetContextHeld_m107B.along_m107B {h pos : Nat} {b : BC.Binder} {v : Value}
    {P : PathElems} (hc : Value.ForgetContextHeld_m107B h pos b v P) :
    Value.ForgetContextAlong_m93B b v P := by
  rcases hc with ⟨hb, -⟩ | hc | hc
  · exact .inl hb
  · exact .inr (.inl hc)
  · exact .inr (.inr hc)

/-- Without held values the two notions agree. -/
theorem Value.ForgetContextAlong_m93B.held_zero_m107B {pos : Nat} {b : BC.Binder} {v : Value}
    {P : PathElems} (hc : Value.ForgetContextAlong_m93B b v P) :
    Value.ForgetContextHeld_m107B 0 pos b v P := by
  rcases hc with hb | hc | hc
  · exact .inl ⟨hb, Nat.zero_le _⟩
  · exact .inr (.inl hc)
  · exact .inr (.inr hc)

/-- A persistent position of `Ω_H` is a binding of `Ω`. -/
theorem Env.consAnonList_mem_of_le_m107B {held : List Value} {Ω : Env} {pos : Nat}
    {b : BC.Binder} {v : Value} (hpos : held.length ≤ pos)
    (hget : (Env.consAnonList held Ω).bindings[pos]? = some (b, v)) : (b, v) ∈ Ω.bindings := by
  rw [consAnonList_bindings, List.getElem?_append_right (by simpa using hpos)] at hget
  exact List.mem_of_getElem? hget

/-- **Below a forgettability source the kill-step at the view follows from well-formedness, with
    held values** (`Env.SimInvariant.killStep_forgetContext_m93B` at `Ω_H = consAnonList held Ω`):
    a mutable borrow of a binding of `Ω_H` at a path in a held forgettability context has its
    kill-step at its view in `Γ^{Ω_H}`, or lies at one of the two residues of
    `Forgettable.killStep_or_pinnedAnchored`. -/
theorem Env.SimInvariant.killStep_forgetContextHeld_m107B {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ held Ω) {pos : Nat} {b : BC.Binder} {v : Value}
    (hget : (Env.consAnonList held Ω).bindings[pos]? = some (b, v)) {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hctx : Value.ForgetContextHeld_m107B held.length pos b v P) :
    HasType D Δ ((Env.hctx Γ (Env.consAnonList held Ω)).killOpt α) ∅ w τ_p ∨
      Value.ForgetResidueAt_m93B (Env.hctx Γ (Env.consAnonList held Ω)) v P
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwf := hinv.core.wellFormedAndLive.mono_allowDead
  have hmem : (b, v) ∈ (Env.consAnonList held Ω).bindings := List.mem_of_getElem? hget
  have hwfv : v.WellFormed D Δ (Env.hctx Γ (Env.consAnonList held Ω)) ∅ true :=
    hwf.bindingsWf _ hmem
  have hlv : ∀ η ∈ v.hidden, η ∈ (Env.hctx Γ (Env.consAnonList held Ω)).live := fun η hη => by
    rw [Env.hctx_live]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨(b, v), hmem, hη⟩))
  have hcv : v.AnchorsContained (Env.hctx Γ (Env.consAnonList held Ω)) :=
    hinv.anchorsContained b v hmem
  have hacl : v.AnchorClosed (Env.hctx Γ (Env.consAnonList held Ω)) :=
    Env.anchorClosed_of_mem (Γ := Γ) hmem
  have hforget : ∀ {Q R : PathElems} {c : Value}, Read v Q c →
      (∃ Α inside, Forgettable D Δ (Env.hctx Γ (Env.consAnonList held Ω)) Α inside c) →
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → P = Q ++ R →
      HasType D Δ ((Env.hctx Γ (Env.consAnonList held Ω)).killOpt α) ∅ w τ_p ∨
        Value.ForgetResidueAt_m93B (Env.hctx Γ (Env.consAnonList held Ω)) v P
          (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    intro Q R c hQ hf hR hP
    rcases Forgettable.killStep_or_pinnedAnchored hD hwfv hlv hacl hcv hQ (.inl hf) hR with
      hk | ⟨Q', e, R', y, d, hP', hy, hyd, hdR, hres⟩
    · exact .inl hk
    · exact .inr ⟨Q', e, R', y, d, hP.trans hP', hy, hyd, hdR, hres⟩
  have hblk : ∀ {Q : PathElems} {e : PathElem} {R : PathElems} {u : Value},
      P = Q ++ e :: R → Read v Q u →
      (u.IsForgetBlocker ∨ ∃ r, u.resLoanFlag = some (r, false)) →
      HasType D Δ ((Env.hctx Γ (Env.consAnonList held Ω)).killOpt α) ∅ w τ_p ∨
        Value.ForgetResidueAt_m93B (Env.hctx Γ (Env.consAnonList held Ω)) v P
          (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    intro Q e R u hP hu hb
    subst hP
    obtain ⟨u', hu', huR⟩ := Read.split hr
    obtain rfl := Read.det hu hu'
    obtain ⟨c, huc, hcR⟩ := Read.cons_iff.mp huR
    obtain ⟨Α', hwfu⟩ := hwfv.read hu hD
    have hQc : Read v (Q ++ [e]) c := hu.append (Read.cons_iff.mpr ⟨c, huc, .base rfl rfl⟩)
    have hP : Q ++ e :: R = (Q ++ [e]) ++ R := by simp
    rcases Value.forgetContext_child_m93B huc hb with ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact hforget hQc ⟨_, _, hwfu.2.2.2.2.1⟩ hcR hP
    · exact hforget hQc ⟨_, _, (hwfu.2.2.2.2.2.2.2.1 rfl).2.2⟩ hcR hP
    · exact hforget hQc ⟨_, _, hwfu.2.2.2.2.1⟩ hcR hP
    · exact hforget hQc ⟨_, _, hwfu.1⟩ hcR hP
    · obtain ⟨-, -, -, -, -, -, -, hfc, -⟩ := hwfu
      exact hforget hQc ⟨_, _, hfc⟩ hcR hP
    · obtain ⟨-, -, -, -, hfc, -⟩ := hwfu
      exact hforget hQc ⟨_, _, hfc⟩ hcR hP
  rcases hctx with ⟨rfl, hpos⟩ | ⟨Q, e, R, u, hP, hu, hb⟩ | ⟨Q, e, R, u, r, hP, hu, hrl⟩
  · exact hforget (Q := []) (.base rfl rfl)
      ⟨_, _, hinv.core.anonDroppable (Env.consAnonList_mem_of_le_m107B hpos hget) rfl⟩ hr rfl
  · exact hblk hP hu (.inl hb)
  · exact hblk hP hu (.inr ⟨r, hrl⟩)

/-- Proof-only (round m107B): **`Env.FksViewAllF_m93B` with held values** — the clause of
    `fks_view_all` restricted to the held forgettability contexts, off the two residues of
    `Forgettable.killStep_or_pinnedAnchored`. -/
def Env.FksViewAllFH_m107B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (h : Nat)
    (Ω : Env) : Prop :=
  ∀ (pos : Nat) (b : BC.Binder) (v : Value), Ω.bindings[pos]? = some (b, v) →
    ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Value.ForgetContextHeld_m107B h pos b v P →
      ¬ Value.ForgetResidueAt_m93B (Env.hctx Γ Ω) v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p

/-- **`Env.FksViewAllFH_m107B` holds at every state of the simulation invariant**, held values
    included: it is not a conjunct. -/
theorem Env.SimInvariant.fksViewAllFH_m107B {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    Env.FksViewAllFH_m107B D Δ Γ held.length (Env.consAnonList held Ω) :=
  fun _ _ _ hget _ _ _ _ _ _ _ hr hctx hres =>
    (hinv.killStep_forgetContextHeld_m107B hget hr hctx).resolve_right hres

/-- Without held values, `Env.FksViewAllFH_m107B` is `Env.FksViewAllF_m93B`. -/
theorem Env.FksViewAllFH_m107B.toF_m107B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FksViewAllFH_m107B D Δ Γ 0 Ω) : Env.FksViewAllF_m93B D Δ Γ Ω :=
  fun pos b v hget P ℓ α₀ α τ_p_0 τ_p w hr hctx hres =>
    h pos b v hget P ℓ α₀ α τ_p_0 τ_p w hr hctx.held_zero_m107B hres

/-- **Path-level form**: a mutable borrow read at a path of `Ω_H` whose root binding is a held
    forgettability context for the path has its kill-step at its view, or lies at a residue of
    `Forgettable.killStep_or_pinnedAnchored` below its root. -/
theorem Env.SimInvariant.killStep_forgetRead_m107B {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ held Ω) {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hctx : ∀ b v, (Env.consAnonList held Ω).bindings[π.pos]? = some (b, v) →
      Value.ForgetContextHeld_m107B held.length π.pos b v π.projs) :
    HasType D Δ ((Env.hctx Γ (Env.consAnonList held Ω)).killOpt α) ∅ w τ_p ∨
      ∃ b v, (Env.consAnonList held Ω).bindings[π.pos]? = some (b, v) ∧
        Value.ForgetResidueAt_m93B (Env.hctx Γ (Env.consAnonList held Ω)) v π.projs
          (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  obtain ⟨b, v, hb, hrv⟩ := EnvRead.iff_bindings.mp hr
  rcases hinv.killStep_forgetContextHeld_m107B hb hrv (hctx b v hb) with hk | hres
  · exact .inl hk
  · exact .inr ⟨b, v, hb, hres⟩

/-- **Path-level form at a persistent anonymous root** (the anonymous bindings below the held
    values are droppable). -/
theorem Env.SimInvariant.killStep_anonRead_m107B {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ held Ω) {π : Path} {v : Value}
    (hb : (Env.consAnonList held Ω).bindings[π.pos]? = some (.anon, v))
    (hpos : held.length ≤ π.pos) {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrv : Read v π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx Γ (Env.consAnonList held Ω)).killOpt α) ∅ w τ_p ∨
      Value.ForgetResidueAt_m93B (Env.hctx Γ (Env.consAnonList held Ω)) v π.projs
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
  hinv.killStep_forgetContextHeld_m107B hb hrv (.inl ⟨rfl, hpos⟩)

/-! ### Visible borrows have a non-hidden view -/

/- `Env.HiddenWf.visible_view_not_hidden_m107B` moved to `ViewFact107Pre.lean` (round m114D). -/

/-- **The hidden half of F′ needs no visibility premise**: a subject with a hidden view is never
    visible. -/
theorem Env.FksViewUnseen_m99B.hiddenAny_m107B {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) (h : Env.FksViewUnseen_m99B D Δ Γ Ω) {π : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hh : α₀ ∈ Ω.hidden)
    (hne : a ≠ α₀) (hex : ¬ Ω.InsideFoldedHidingChain π α₀) (ha : a ∈ Ω.hidden) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p :=
  h π ℓ α₀ a τ_p_0 τ_p w hr (fun hv => hhw.visible_view_not_hidden_m107B hr hv ha)
    (List.mem_toFinset.mpr hh) hne hex (.inl ha)

/-! ### The chain lemma with held values -/

/-- **A hidden view `a ≠ α₀` lies in the anchor chain of `α₀`**, at a state with held values
    (`Env.SimInvariant.hiddenView_mem_chain_m103B` at `Ω_H`). -/
theorem Env.SimInvariant.hiddenView_mem_chain_held_m107B {Γ : BC.LftCtx} {held : List Value}
    {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) (hup : Ω.upConstraints = ∅)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (ha : a ∈ (Env.consAnonList held Ω).hidden) (hne : a ≠ α₀) :
    a ∈ Env.chain (Env.consAnonList held Ω) α₀ := by
  have hle := h.core.wellFormedAndLive.toWellFormed.viewLe_m107B hr
  have hup' : (Env.consAnonList held Ω).upConstraints = ∅ := by
    rw [Env.upConstraints_consAnonList, hup]
  obtain ⟨b, hb, hab⟩ := Env.lftLe_hidden_chain_m103B h.hiddenWf.not_live hup' hle rfl ha
  obtain rfl : α₀ = b := Option.some.inj hb
  rcases hab with rfl | hab
  · exact absurd rfl hne
  · exact Env.mem_chain.mpr hab

/-- **A subject of the hidden half of F′ lies in no fold hiding its view**, with held values. -/
theorem Env.SimInvariant.hiddenView_not_insideFoldedHiding_held_m107B {Γ : BC.LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) (hup : Ω.upConstraints = ∅)
    {π : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (ha : a ∈ (Env.consAnonList held Ω).hidden) (hne : a ≠ α₀)
    (hex : ¬ (Env.consAnonList held Ω).InsideFoldedHidingChain π α₀) :
    ¬ (Env.consAnonList held Ω).InsideFoldedHiding π a := by
  rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hm⟩
  exact hex ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf,
    .inr ⟨a, hm, h.hiddenView_mem_chain_held_m107B hup hr ha hne⟩⟩

/-! ### The `popFrame` twin -/

/-- **F′ across a step that keeps every value at its position and the outer bindings** (round
    m107B; the twin of `Env.FksViewKillProt.outerSub_pop` for the frame pop, which makes the
    callee's bindings anonymous). The outer half moves at the outer positions of the target, which
    are outer positions of the source with the same bindings; the hidden half moves at every
    position, its subjects being never visible in the source (`hidden_wf`). -/
theorem Env.FksViewUnseen_m99B.outerSub_pop_m107B {Γ : BC.LftCtx} {E E' : Env}
    (hhw : Env.HiddenWf Γ E) (h : Env.FksViewUnseen_m99B D Δ Γ E)
    (hval : ∀ j : Nat, (E'.bindings[j]?).map Prod.snd = (E.bindings[j]?).map Prod.snd)
    (hs : ∀ j, E'.curFrame.bindings.length ≤ j →
      E.curFrame.bindings.length ≤ j ∧ E'.bindings[j]? = E.bindings[j]?)
    (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (hA : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors)
    (hu : E'.upConstraints = E.upConstraints := by rfl) :
    Env.FksViewUnseen_m99B D Δ Γ E' := by
  have hK : Env.hctx Γ E' = Env.hctx Γ E := Env.hctx_congr hH hA hu
  have hread : ∀ {ρ : Path} {y : Value}, EnvRead E' ρ y ↔ EnvRead E ρ y := by
    intro ρ y
    rw [EnvRead.iff_bindings, EnvRead.iff_bindings]
    constructor
    · rintro ⟨b, v, hb, hrv⟩
      have hm := hval ρ.pos
      rw [hb] at hm
      obtain ⟨⟨b₀, v₀⟩, hb₀, hv₀⟩ := Option.map_eq_some_iff.mp hm.symm
      cases hv₀
      exact ⟨b₀, v, hb₀, hrv⟩
    · rintro ⟨b, v, hb, hrv⟩
      have hm := hval ρ.pos
      rw [hb] at hm
      obtain ⟨⟨b₀, v₀⟩, hb₀, hv₀⟩ := Option.map_eq_some_iff.mp hm
      cases hv₀
      exact ⟨b₀, v, hb₀, hrv⟩
  have hch : ∀ α₀, Env.chain E' α₀ = Env.chain E α₀ := Env.chain_congr_perm hH hA
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hview
  have hrE := hread.mp hr
  have hhE : α₀ ∈ E.hidden := (hH α₀).mp (List.mem_toFinset.mp hh)
  have hexE : ¬ E.InsideFoldedHidingChain π α₀ := by
    rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hm⟩
    refine hex ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hread.mpr hrf, ?_⟩
    rwa [hch α₀]
  rw [hK]
  rcases hview with ha | ⟨hout, hnf⟩
  · exact Env.FksViewUnseen_m99B.hiddenAny_m107B hhw h hrE hhE hne hexE ((hH a).mp ha)
  · obtain ⟨hle, hb⟩ := hs _ hout
    refine h π ℓ α₀ a τ_p_0 τ_p w hrE ?_ (List.mem_toFinset.mpr hhE) hne hexE (.inr ⟨hle, hnf⟩)
    rintro ⟨x, v, hv, hvv⟩
    exact hnv ⟨x, v, by rw [hb]; exact hv, hvv⟩

/-- Popping a frame keeps every value at its position (a copy of the private
    `popFrame` helpers of `Call/Return/Pop.lean`). -/
theorem Env.popFrame_getElem?_map_m107B (Ω : Env) (j : Nat) :
    (Ω.popFrame.bindings[j]?).map Prod.snd = (Ω.bindings[j]?).map Prod.snd := by
  rw [← List.getElem?_map, ← List.getElem?_map, Call.popFrame_values]

/-- Popping a frame only grows the current frame. -/
theorem Env.curFrame_length_le_popFrame_m107B (Ω : Env) :
    Ω.curFrame.bindings.length ≤ Ω.popFrame.curFrame.bindings.length := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => simp [Env.curFrame, Env.popFrame, Env.popFrameElems, Env.bindings]
      | cons e es ih =>
          cases e with
          | frame => simp [Env.curFrame, Env.bindings]
          | binding b w =>
              simpa [Env.curFrame, Env.popFrame, Env.popFrameElems, Env.bindings] using ih

/-- The bindings outside the current frame of the popped environment are kept at their
    positions. -/
theorem Env.popFrame_outer_getElem?_m107B (Ω : Env) {j : Nat}
    (hj : Ω.popFrame.curFrame.bindings.length ≤ j) : Ω.popFrame.bindings[j]? = Ω.bindings[j]? := by
  cases Ω with
  | mk es U =>
      induction es generalizing j with
      | nil => simp [Env.popFrame, Env.popFrameElems, Env.bindings]
      | cons e es ih =>
          cases e with
          | frame => simp [Env.popFrame, Env.popFrameElems, Env.bindings]
          | binding b w =>
              cases j with
              | zero => simp [Env.curFrame, Env.popFrame, Env.popFrameElems, Env.bindings] at hj
              | succ j =>
                  have hj' : (Env.mk es U).popFrame.curFrame.bindings.length ≤ j := by
                    simpa [Env.curFrame, Env.popFrame, Env.popFrameElems, Env.bindings] using hj
                  simpa [Env.popFrame, Env.popFrameElems, Env.bindings] using ih hj'

/-- **F′ across `popFrame`** at a fixed `Γ`. -/
theorem Env.FksViewUnseen_m99B.popFrame_m107B {Γ : BC.LftCtx} {E : Env}
    (hhw : Env.HiddenWf Γ E) (h : Env.FksViewUnseen_m99B D Δ Γ E) :
    Env.FksViewUnseen_m99B D Δ Γ E.popFrame := by
  exact Env.FksViewUnseen_m99B.outerSub_pop_m107B hhw h (Env.popFrame_getElem?_map_m107B E)
    (fun j hj => ⟨(Env.curFrame_length_le_popFrame_m107B E).trans hj,
      Env.popFrame_outer_getElem?_m107B E hj⟩)
    (fun a => by rw [(Call.popFrame_chain E a).1])
    (fun p => by rw [Call.anchors_of_values_eq (Call.popFrame_values E)])

/-- `consAnonList` commutes with `popFrame` (a copy of the private helper of `Pop.lean`). -/
theorem Env.consAnonList_popFrame_m107B (held : List Value) (Ω : Env) :
    Env.consAnonList held Ω.popFrame = (Env.consAnonList held Ω).popFrame := by
  induction held with
  | nil => rfl
  | cons w held ih =>
      change Env.consAnon w (Env.consAnonList held Ω.popFrame) =
        ⟨Env.popFrameElems (.binding .anon w :: (Env.consAnonList held Ω).elems),
          (Env.consAnonList held Ω).upConstraints⟩
      rw [ih]
      rfl

/- `Env.SimInvariant.fksViewUnseen_popFrame_m107B` (F′ across `popFrame` read off the invariant)
   is deleted (round m114D): F′ is no longer a consequence of the invariant. The conjunct
   `fks_view_hid` crosses `popFrame` by `Env.FksViewHidUnprot_m112D.of_values_m114D`
   (`ViewFact107Pre.lean`), wired in `Call.popFrame_invariant_held`. -/

/-! ### The REAL-step residue under F′ -/

/-- Proof-only (round m107B): **the REAL-step residue `Env.FksVAChanged_m77B` restated for F′**:
    the same clause with the premise `a ∈ Ω'.hidden`. A REAL step acts in a named binding of the
    current frame, where F′ has only its hidden half (`reports/bc3-wB-m103.md` cp. 4). Verdict:
    vacuous on every state without an H3 member (`Env.FksVAChangedH_m107B.of_noH3_m107B`);
    otherwise UNKNOWN, TRUE-leaning (`promise_landed`, m103B cp. 4). -/
def Env.FksVAChangedH_m107B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → w'.toBC ≠ w.toBC →
    ¬ Ω'.VisiblePath π → α₀ ∈ Ω'.hidden.toFinset → a ≠ α₀ →
    ¬ Ω'.InsideFoldedHidingChain π α₀ → a ∈ Ω'.hidden →
    HasType D Δ ((Env.hctx Γ Ω').killOpt (some a)) ∅ w' τ_p

/-- The restated residue is a slice of the old one. -/
theorem Env.FksVAChanged_m77B.hidden_m107B {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FksVAChanged_m77B D Δ Γ Ω Ω') : Env.FksVAChangedH_m107B D Δ Γ Ω Ω' :=
  fun π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hnv hh ha hex _ =>
    h π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne hnv hh ha hex

/-- The restated residue is a slice of F′ at the target. -/
theorem Env.FksVAChangedH_m107B.of_unseen_m107B {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FksViewUnseen_m99B D Δ Γ Ω') : Env.FksVAChangedH_m107B D Δ Γ Ω Ω' :=
  fun π ℓ α₀ a τ_p_0 τ_p _ w' _ hr' _ hnv hh ha hex hah =>
    h π ℓ α₀ a τ_p_0 τ_p w' hr' hnv hh ha hex (.inl hah)

/-- Proof-only (round m107B): **no H3 member** (`reports/bc3-wB-m103.md` cp. 1, class H3): no
    live mutable borrow of `Ω'` at a position pinnable for its initial lifetime, with that
    initial lifetime hidden and protected and a hidden view other than it, off the folds hiding
    its chain. (A pinnable position with a hidden initial lifetime has it protected,
    `Env.SimInvariant.h3_prot_m107B`; building one needs two nested anchored hides.) -/
def Env.NoH3_m107B (Γ : BC.LftCtx) (Ω' : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Ω'.PinnablePath α₀ π →
    α₀ ∈ Ω'.hidden → α₀ ∈ Env.prot Γ Ω' → a ∈ Ω'.hidden → a ≠ α₀ →
    ¬ Ω'.InsideFoldedHidingChain π α₀ → False

/-- **A pinnable position with a hidden initial lifetime has it protected** (`hidden_pinned2`):
    the members of the restated residue at pinnable positions are H3 members. -/
theorem Env.SimInvariant.h3_prot_m107B {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ held Ω) {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hpin : (Env.consAnonList held Ω).PinnablePath α₀ π)
    (hh : α₀ ∈ (Env.consAnonList held Ω).hidden) :
    α₀ ∈ Env.prot Γ (Env.consAnonList held Ω) :=
  h.hiddenPinned2.real π ℓ α₀ α τ_p_0 τ_p w hr hpin hh

/-- **The restated residue is vacuous without an H3 member**, given that the borrows whose
    content's BC view the step changed lie at pinnable positions of the target (the REAL steps
    rewrite the folded spine of a field of a named current-frame binding; the in-field
    ancestors that are not pinnable are inside a PMB / CMB content, which the spines do not
    enter — the step-side obligation `hpin`, to be discharged in the `HidingShapes*` files) and
    that `hidden_pinned2` holds at the target. -/
theorem Env.FksVAChangedH_m107B.of_noH3_m107B {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hp2 : Env.HiddenPinned2 Γ Ω')
    (hpin : ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      EnvRead Ω' π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') → w'.toBC ≠ w.toBC →
      Ω'.PinnablePath α₀ π)
    (hno : Env.NoH3_m107B Γ Ω') : Env.FksVAChangedH_m107B D Δ Γ Ω Ω' := by
  intro π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne _ hh ha hex hah
  have hh' : α₀ ∈ Ω'.hidden := List.mem_toFinset.mp hh
  have hpn := hpin π ℓ α₀ a τ_p_0 τ_p w w' hr hr' hne
  exact (hno π ℓ α₀ a τ_p_0 τ_p w' hr' hpn hh' (hp2 π ℓ α₀ (some a) τ_p_0 τ_p w' hr' hpn hh')
    hah ha hex).elim

end BorrowCheck.LLBCA

end
