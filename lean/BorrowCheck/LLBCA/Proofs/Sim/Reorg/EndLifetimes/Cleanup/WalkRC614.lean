module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRCCore627
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldExistsLink
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActDesc470
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkChain
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DeadGoodPath256
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkCovCarry463
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion
public import Mathlib.Data.Set.Finite.Lattice

/-!
# The post-walk retarget cascade RC-W (round m615A)

Proof-only (`reports/bc3-wA-m615.md`; design `reports/bc3-wI-m614.md`, the pass's cascade
`Reorg/FoldPassRC606.lean`, `reports/bc3-wB-m608.md`).

* (HF) **the hidden floor** (`M614I.hiddenFloor`): in the walk's context `Γ^Ω` the only LIVE lifetimes
  below a hidden UNPROTECTED `α₀` are `α₀` and the hidden lifetimes of its anchor chain
  (`Env.chain Ω α₀`): the constraints of `Γ` name no hidden lifetime (`hidden_wf`), and an anchor
  pair with a live anchor would protect `α₀`.
* (DG) a mutable borrow whose BC view is dead-good and whose view is dead passes (R) (`M614I.dg_R`);
  hence a failing subject with a dead-good BC view has a HIDDEN view (`M614I.trig_view_hidden`), and a
  subject whose view is neither `α₀` nor in its chain passes (R) (`M614I.image_full`).
* the walk carry of a same-view current-frame rewrite at the ACTUAL loan set
  (`M614I.anchorRewrite_carryAt`) and the RC-STEPs of a walk state (`M614I.rcStepA_walk`,
  `M614I.rcStepF_walk`): an exact realization of a container's content is a legal walk move except
  for exactly one obligation, the target's pre-wrap FKS.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
namespace M614I

open Classical

/-! ### (HF) and (DG) (kernel-checked by m614I, `Tests/M614IDGScratch.lean`) -/

/-- Below a dead lifetime only dead lifetimes (constraints relate live lifetimes). -/
theorem lftDead_of_le {Θ : _root_.BorrowCheck.BC.LftCtx} {x z : Option Lifetime}
    (h : _root_.BorrowCheck.BC.LftLe Θ x z) :
    _root_.BorrowCheck.BC.LftDead Θ z → _root_.BorrowCheck.BC.LftDead Θ x := by
  induction h using _root_.BorrowCheck.BC.LftLe.rec with
  | refl => exact id
  | @assum α β hc =>
      intro hd
      cases hd with
      | dead heq hnl =>
          cases heq
          exact absurd (Θ.liveValid _ hc).2 hnl
      | emptyDead heq => cases heq
  | trans _ _ ih1 ih2 => exact fun hd => ih1 (ih2 hd)
  | deadLe h => exact fun _ => h

/-- A hidden chain is an anchor-reach path (every target of a chain step is hidden). -/
theorem anchor_of_chain {Ω : Env} {a b : Lifetime} (h : Relation.TransGen (Env.ChainStep Ω) a b) :
    b ∈ Ω.hidden → Relation.TransGen (Env.AnchorStep Ω) a b := by
  induction h with
  | single hs => exact fun hb => .single ⟨hs.1, hb⟩
  | tail _ hs ih => exact fun hb => (ih hs.2).tail ⟨hs.1, hb⟩

/-- `prot` is closed under anchor reach. -/
theorem prot_of_reach {Γ : _root_.BorrowCheck.BC.LftCtx} {Ω : Env} {ζ η : Lifetime}
    (hζ : ζ ∈ Env.prot Γ Ω) (hr : Relation.TransGen (Env.AnchorStep Ω) ζ η) (hη : η ∈ Ω.hidden) :
    η ∈ Env.prot Γ Ω := by
  unfold Env.prot Env.reach at hζ ⊢
  obtain ⟨-, ζ₀, h₀, hr₀⟩ := Finset.mem_filter.mp hζ
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hη, ζ₀, h₀, hr₀.trans hr⟩

/-- **(HF) the hidden floor**: in `Γ^Ω`, below a hidden unprotected `η` lie only dead lifetimes,
    `η` itself, and the hidden lifetimes of `η`'s anchor chain. -/
theorem hiddenFloor {Γ : _root_.BorrowCheck.BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {x y : Option Lifetime} (hle : _root_.BorrowCheck.BC.LftLe (Env.hctx Γ Ω) x y) :
    ∀ η, y = some η → η ∈ Ω.hidden.toFinset \ Env.prot Γ Ω →
      _root_.BorrowCheck.BC.LftDead (Env.hctx Γ Ω) x ∨ x = some η ∨
        ∃ ζ, x = some ζ ∧ ζ ∈ Env.chain Ω η := by
  induction hle using _root_.BorrowCheck.BC.LftLe.rec with
  | refl => exact fun η hy _ => .inr (.inl hy)
  | @assum α β hc =>
      intro η hy hη
      cases hy
      obtain ⟨hηh, hηp⟩ := Finset.mem_sdiff.mp hη
      have hc' : (⟨α, β⟩ : _root_.BorrowCheck.BC.LftConstraint) ∈
          (Γ.constraints ∪ Env.hctxAnchors Γ Ω) ∪ Env.hctxUp Γ Ω := hc
      rcases Finset.mem_union.mp hc' with hΓA | hU
      · rcases Finset.mem_union.mp hΓA with hΓ | hA
        · exfalso
          have hl : β ∈ Γ.lifetimes := Finset.mem_union_left _ (Γ.liveValid _ hΓ).2
          have hm : β ∈ Ω.hidden.toFinset ∩ Γ.lifetimes := Finset.mem_inter.mpr ⟨hηh, hl⟩
          rw [hhw.2.1] at hm
          simp at hm
        · unfold Env.hctxAnchors at hA
          obtain ⟨hA, hsh⟩ := Finset.mem_filter.mp hA
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
          obtain ⟨hpa, -⟩ := List.mem_filter.mp hp
          obtain ⟨p1, p2⟩ := p
          simp only [_root_.BorrowCheck.BC.LftConstraint.mk.injEq] at hpe
          obtain ⟨rfl, rfl⟩ := hpe
          simp only at hsh
          rcases hsh with hlive | hhid
          · exfalso
            refine hηp ?_
            unfold Env.prot Env.reach
            exact Finset.mem_filter.mpr ⟨hηh, p1, hlive, .single ⟨hpa, List.mem_toFinset.mp hηh⟩⟩
          · refine .inr (.inr ⟨p1, rfl, ?_⟩)
            unfold Env.chain
            exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hhid, .single ⟨hpa, hhid⟩⟩
      · exfalso
        have hl : β ∈ Γ.lifetimes := Finset.mem_union_left _ (Finset.mem_filter.mp hU).2.2.1
        have hm : β ∈ Ω.hidden.toFinset ∩ Γ.lifetimes := Finset.mem_inter.mpr ⟨hηh, hl⟩
        rw [hhw.2.1] at hm
        simp at hm
  | trans h1 _ ih1 ih2 =>
      intro η hy hη
      rcases ih2 η hy hη with hd | hz | ⟨ζ, hz, hζ⟩
      · exact .inl (lftDead_of_le h1 hd)
      · exact ih1 η hz hη
      · unfold Env.chain at hζ
        obtain ⟨hζh, hζc⟩ := Finset.mem_filter.mp hζ
        have hζp : ζ ∉ Env.prot Γ Ω := fun hp =>
          (Finset.mem_sdiff.mp hη).2 (prot_of_reach hp (anchor_of_chain hζc
            (List.mem_toFinset.mp (Finset.mem_sdiff.mp hη).1)) (List.mem_toFinset.mp
              (Finset.mem_sdiff.mp hη).1))
        rcases ih1 ζ hz (Finset.mem_sdiff.mpr ⟨hζh, hζp⟩) with hd | hx | ⟨ζ', hx, hζ'⟩
        · exact .inl hd
        · exact .inr (.inr ⟨ζ, hx, by unfold Env.chain; exact Finset.mem_filter.mpr ⟨hζh, hζc⟩⟩)
        · unfold Env.chain at hζ'
          obtain ⟨hζ'h, hζ'c⟩ := Finset.mem_filter.mp hζ'
          exact .inr (.inr ⟨ζ', hx, by
            unfold Env.chain
            exact Finset.mem_filter.mpr ⟨hζ'h, hζ'c.trans hζc⟩⟩)
  | deadLe h => exact fun _ _ _ => .inl h

/-- (HF) for a live lifetime: it is `α₀` or in `α₀`'s hidden chain. -/
theorem hiddenFloor_live {Γ : _root_.BorrowCheck.BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {r α₀ : Lifetime} (hle : _root_.BorrowCheck.BC.LftLe (Env.hctx Γ Ω) (some r) (some α₀))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hr : r ∈ (Env.hctx Γ Ω).live) :
    r = α₀ ∨ r ∈ Env.chain Ω α₀ := by
  rcases hiddenFloor hhw hle α₀ rfl hα with hd | hx | ⟨ζ, hx, hζ⟩
  · cases hd with
    | dead heq hnl =>
        cases heq
        exact absurd hr hnl
    | emptyDead heq => cases heq
  · exact .inl (Option.some.inj hx)
  · cases hx
    exact .inr hζ

/-- **(DG) a mutable borrow with a dead-good BC view and a dead view passes (R)** (its content is
    typed at its promise at `∅`). -/
theorem dg_R {D : _root_.BorrowCheck.BC.DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Θ : _root_.BorrowCheck.BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {r : Option Lifetime} {τ_p_0 τ_p : _root_.BorrowCheck.BC.Ty} {w : Value}
    (hg : _root_.BorrowCheck.BC.Ty.DeadGood_m256A D Δ.toBC Θ
      (Value.mutBorrow ℓ α₀ r τ_p_0 τ_p w).toBC)
    (hd : _root_.BorrowCheck.BC.LftDead Θ r) : LLBCA.HasType D Δ Θ ∅ w τ_p := by
  have hg' : _root_.BorrowCheck.BC.Ty.DeadGood_m256A D Δ.toBC Θ
      (.mutBorrow (_root_.BorrowCheck.BC.LftVar.ofOpt r) τ_p w.toBC) := by
    simpa [Value.toBC] using hg
  exact hg'.apply (P := []) .nil hd

/-- **Why a trigger exists**: a failing subject (`α₀` hidden unprotected, view `some a ≤ α₀`) whose
    BC view is dead-good (a G_vis cover pushed down its pin path, `Value.deadGood_pinChild_m256A`)
    has a HIDDEN view: `α₀` itself or a member of its anchor chain. -/
theorem trig_view_hidden {D : _root_.BorrowCheck.BC.DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Γ : _root_.BorrowCheck.BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : _root_.BorrowCheck.BC.Ty} {w : Value}
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hle : _root_.BorrowCheck.BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀))
    (hg : _root_.BorrowCheck.BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω)
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC)
    (hnt : ¬ LLBCA.HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) :
    a = α₀ ∨ a ∈ Env.chain Ω α₀ := by
  rcases hiddenFloor hhw hle α₀ rfl hα with hd | hx | ⟨ζ, hx, hζ⟩
  · exact absurd (dg_R hg hd) hnt
  · exact .inl (Option.some.inj hx)
  · cases hx
    exact .inr hζ

/-- **The terminal of the post-walk cascade**: a mutable borrow with a dead-good BC view whose
    view is below its hidden unprotected `α₀` but neither `α₀` nor in its chain passes (R). -/
theorem image_full {D : _root_.BorrowCheck.BC.DeclCtx} {Δ : LLBCA.TyVarCtx}
    {Γ : _root_.BorrowCheck.BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {ℓ : LoanId}
    {α₀ : Lifetime} {r : Option Lifetime} {τ_p_0 τ_p : _root_.BorrowCheck.BC.Ty} {w : Value}
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hle : _root_.BorrowCheck.BC.LftLe (Env.hctx Γ Ω) r (some α₀))
    (hnh : ∀ x, r = some x → x ≠ α₀ ∧ x ∉ Env.chain Ω α₀)
    (hg : _root_.BorrowCheck.BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω)
      (Value.mutBorrow ℓ α₀ r τ_p_0 τ_p w).toBC) :
    LLBCA.HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p := by
  rcases hiddenFloor hhw hle α₀ rfl hα with hd | hx | ⟨ζ, hx, hζ⟩
  · exact dg_R hg hd
  · exact absurd rfl (hnh α₀ hx).1
  · exact absurd hζ (hnh ζ hx).2


/-! ### The RC-STEPs of a walk state (kernel-checked by m614I, `Tests/M614IRCStepScratch.lean`;
    round m615A: through the FKS-free carry `M614I.Carry0`) -/

variable {D : BC.DeclCtx}

/-- Replacing a child twice is replacing it once (a copy of `Value.setChildTuD_setChildTuD_tuD`). -/
theorem setChildTuD_twice {v c a b : Value} {e : PathElem}
    (hc : v.childAt e = some c) : (v.setChildTuD e a).setChildTuD e b = v.setChildTuD e b := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simp [Value.setChildTuD, List.set_set]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n cn hd τs vs ηs ζ φ =>
      cases e with
      | field i => simp [Value.setChildTuD, List.set_set]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field i => simp [Value.setChildTuD, List.set_set]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => rfl
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => rfl
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | var | box | mutBorrow | pinnedMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan | shrLoan | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp_all [Value.setChildTuD, Value.childAt]

/-- **Two writes at the same path are one write.** -/
theorem write_write : ∀ {P : PathElems} {v a b w₁ w₂ : Value}, Write v P a w₁ → Write w₁ P b w₂ →
    Write v P b w₂
  | [], _, _, _, _, _, h₁, h₂ => by
      cases h₁ with
      | base _ ho =>
          subst ho
          cases h₂ with
          | base _ ho₂ =>
              subst ho₂
              exact .base rfl rfl
          | _ => simp_all
      | _ => simp_all
  | e :: P, v, a, b, w₁, w₂, h₁, h₂ => by
      obtain ⟨c, c₁, hc, hw₁, rfl⟩ := Write.cons_tuD h₁
      obtain ⟨c₁', c₂, hc₁, hw₂, rfl⟩ := Write.cons_tuD h₂
      rw [Value.childAt_setChildTuD_self hc] at hc₁
      cases hc₁
      rw [setChildTuD_twice hc]
      exact Write.of_cons_tuD hc (write_write hw₁ hw₂)

theorem List.set_eq_self_m615A {α : Type} {xs : List α} {i : Nat} {a : α}
    (hget : xs[i]? = some a) : xs.set i a = xs := by
  induction xs generalizing i with
  | nil => simp at hget
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst x
          rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          rw [ih hget]

theorem updateElems_self :
    ∀ (elems : List EnvElem) (i : Nat) (v : Value),
      (Env.mk elems ∅).lookup i = some v → Env.updateElems elems i v = elems
  | [], _, _, _ => rfl
  | .frame :: t, i, v, h => by
      simp only [Env.updateElems]
      exact congrArg (List.cons .frame) (updateElems_self t i v (by simpa using h))
  | .binding b w :: t, 0, v, h => by
      simp only [Env.lookup, Env.bindings_cons_binding, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq] at h
      subst h
      rfl
  | .binding b w :: t, i + 1, v, h => by
      simp only [Env.updateElems]
      exact congrArg (List.cons (.binding b w)) (updateElems_self t i v (by simpa using h))

/-- Writing a binding back is the identity. -/
theorem update_self {Ω : Env} {i : Nat} {v : Value} (hlook : Ω.lookup i = some v) :
    Ω.update i v = Ω := by
  cases Ω with
  | mk elems U => exact congrArg (fun es => Env.mk es U) (updateElems_self elems i v hlook)

/-- The binding written by an update. -/
theorem bindings_update_self {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) : (Ω.update i out).bindings[i]? = some (b, out) := by
  rw [Env.bindings_update Ω i out hget]
  simp [(List.getElem?_eq_some_iff.mp hget).1]

/-- Proof-only (round m615A): **the FKS-free part of the walk carry** (`Env.PostWalkCarry` without
    its pre-wrap FKS, with the outer frames kept): what one RC-STEP gives at any walk state, and what
    a run of RC-STEPs composes. The pre-wrap FKS is checked once, at the end of the run. -/
def Carry0 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧
    Ω'.anchors = Ω.anchors ∧
    (∀ Γ₀ : BC.LftCtx, Env.VarPayloadsFrozen Γ₀ Ω → Env.VarPayloadsFrozen Γ₀ Ω') ∧
    (Env.EndPinPremises D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω') ∧ Ω'.outFrames = Ω.outFrames ∧
    (Env.PmbAnchorsHidden Γ Ω → Env.PmbAnchorsHidden Γ Ω') ∧
    (Env.PhiFoldExists Ω → Env.PhiFoldExists Ω')

theorem Carry0.refl {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) : Carry0 D Δ Γ Ω Ω :=
  ⟨.refl, hinv, rfl, rfl, rfl, fun _ h => h, id, rfl, id, id⟩

theorem Carry0.trans {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} (h₁ : Carry0 D Δ Γ Ω Ω₁)
    (h₂ : Carry0 D Δ Γ Ω₁ Ω₂) : Carry0 D Δ Γ Ω Ω₂ := by
  obtain ⟨r₁, -, t₁, e₁, a₁, v₁, p₁, o₁, m₁, f₁⟩ := h₁
  obtain ⟨r₂, c₂, t₂, e₂, a₂, v₂, p₂, o₂, m₂, f₂⟩ := h₂
  exact ⟨.trans r₁ r₂, c₂, t₂.trans t₁, e₂.trans e₁, a₂.trans a₁, fun Γ₀ h => v₂ Γ₀ (v₁ Γ₀ h),
    fun h => p₂ (p₁ h), o₂.trans o₁, fun h => m₂ (m₁ h), fun h => f₂ (f₁ h)⟩

theorem Carry0.core {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Carry0 D Δ Γ Ω Ω') :
    Env.SimInvariantCore D Δ Γ Ω' := h.2.1

/-- The FKS-free carry and the target's pre-wrap FKS are the walk carry. -/
theorem Carry0.toCarry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Carry0 D Δ Γ Ω Ω')
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω') : Env.PostWalkCarry D Δ Γ Ω Ω' := by
  obtain ⟨r, c, t, e, a, v, p, o, -, -⟩ := h
  refine ⟨r, c, hfks, t, e, a, v, p, ?_⟩
  rw [o]
  exact Call.FrameTransport.refl _

/-- Proof-only (round m615A): **the positional origin of the mutable borrows across a run** — the
    composite of `Value.MbOrigin` and `Value.PinOriginW` of every step's LLBCα subtyping, for every
    lifetime class `H`. -/
def MbChain (v v' : Value) : Prop :=
  (∀ H : Lifetime → Prop, v.MbOrigin H v' ∧ v.PinOriginW H v') ∧ v.PmbExactOrigins v' ∧
    (∀ {Q : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value},
      Read v' Q (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (Q₀ : PathElems) (β : Option Lifetime) (σ_p_0 σ_p σ_c_0 σ_c : BC.Ty),
        Read v Q₀ (.cyclicMutBorrow ℓ Α_c β σ_p_0 σ_p σ_c_0 σ_c v_c)) ∧
    ∀ H : List Lifetime, v.RbEqOn H → v'.RbEqOn H

theorem MbChain.refl (v : Value) : MbChain v v :=
  ⟨fun _ => ⟨MbOrigin.refl v, PinOriginW.refl v⟩,
    ⟨fun {Q _ α₀ β_c _ τ_p τ_c v_c} hr => ⟨Q, α₀, β_c, τ_p, τ_c, v_c, hr, rfl, rfl⟩⟩,
    fun {Q _ _ α τ_p_0 τ_p τ_c_0 τ_c _} hr => ⟨Q, α, τ_p_0, τ_p, τ_c_0, τ_c, hr⟩, fun _ h => h⟩

theorem MbChain.trans {v₀ v₁ v₂ : Value} (h₁ : MbChain v₀ v₁) (h₂ : MbChain v₁ v₂) :
    MbChain v₀ v₂ := by
  obtain ⟨h₁, p₁, c₁, b₁⟩ := h₁
  obtain ⟨h₂, p₂, c₂, b₂⟩ := h₂
  refine ⟨fun H => ⟨MbOrigin.trans (h₁ H).1 (h₂ H).1 (h₁ H).2, PinOriginW.trans (h₁ H).2 (h₂ H).2⟩,
    ⟨fun hr => ?_⟩, fun hr => ?_, fun H h => b₂ H (b₁ H h)⟩
  · obtain ⟨Q₁, β₀, β'_c, σ_p, σ_c, w_c, hr₁, rfl, rfl⟩ := p₂.read hr
    obtain ⟨Q₀, γ₀, γ_c, ρ_p, ρ_c, u_c, hr₀, rfl, rfl⟩ := p₁.read hr₁
    exact ⟨Q₀, γ₀, γ_c, ρ_p, ρ_c, u_c, hr₀, rfl, rfl⟩
  · obtain ⟨Q₁, β, a, b, c, d, hr₁⟩ := c₂ hr
    obtain ⟨Q₀, β', a', b', c', d', hr₀⟩ := c₁ hr₁
    exact ⟨Q₀, β', a', b', c', d', hr₀⟩

theorem MbChain.of_subtype {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v') (hvl : v.VmlLive Γ) : MbChain v v' :=
  ⟨fun H => ⟨hs.mbOrigin H hvl, (hs.pinOriginW H hvl).2⟩, hs.pmbExactOrigins, fun hr => by
    obtain ⟨Q₀, β, a, b, c, d, hr₀, -⟩ := (hs.cyclicLinks).borrowOrigin hr
    exact ⟨Q₀, β, a, b, c, d, hr₀⟩, fun _ h => h.subtype hs⟩

/-- **(C1) the FKS-free carry of a current-frame same-view anchor rewrite, at the actual loan set**,
    with the root-level LLBCα subtyping of the write. -/
theorem anchorRewrite_carry0 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω)
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {K K' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q K) (hwK : Write root Q K' out)
    (hto : K'.toBC = K.toBC)
    (hsubK : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet K K')
    (hwfK' : K'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (half : K.AllValidLifetimes (Env.hctx Γ Ω) → K'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : K.ACKept K') (hres : K.ResKept K')
    (hKv' : ∀ e, K'.visibleChildAt e = none)
    (hKmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hctK : K.IsContentContainer) (hctK' : K'.IsContentContainer) :
    Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrE : EnvRead Ω ⟨i, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ K' (Ω.update i out) := .base hl hwK rfl
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset hsubK
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halOut := halRoot.write hwK (half (halRoot.read hrK))
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (hwK.acKept hrK hQ.bot_not_mem hanc)
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hinv.hiddenWf hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hr : Reorg D Δ Γ Ω Γ (Ω.update i out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have hh : (Ω.update i out).hidden = Ω.hidden := hb.hidden_eq
  have ha : (Ω.update i out).anchors = Ω.anchors := hb.anchors_eq
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := hb.hctx_eq
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK hto
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  have hof : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) :=
    hinv.outerRevealedCovered.of_outFrames_hctx (fun p hp => by rwa [hof] at hp)
      (fun a => by rw [hh]) hK
  have hf := Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_of_kept hwK hrK hres) horc (fun hge => absurd hcur (Nat.not_lt.mpr hge))
  exact ⟨⟨hr, hf.simInvariantCore hinv, Env.toBC_update_of_toBC hl hto', hh, ha,
    fun Γ₀ hvf => hvf.write_samePayloads hrE hwE (fun hm => hQ.var_not_mem hm)
      (Call.subtype_varPayloads hsubK),
    fun hpre => hpre.chainAt hrE hwE hto hKv' hKmb hK hh ha, hof,
    fun hpmb => hpmb.of_retarget hK hb.forall₂, fun hφ => Env.PhiFoldExists.of_retarget hφ hb.forall₂⟩,
    MbChain.of_subtype hs (VmlLive.of_allValidLifetimes halRoot)⟩

/-- **(C1) the walk carry of a current-frame same-view anchor rewrite, at the actual loan set**
    (m614I's statement: the FKS-free carry and the target's pre-wrap FKS). -/
theorem anchorRewrite_carryAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω)
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {K K' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q K) (hwK : Write root Q K' out)
    (hto : K'.toBC = K.toBC)
    (hsubK : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet K K')
    (hwfK' : K'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (half : K.AllValidLifetimes (Env.hctx Γ Ω) → K'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : K.ACKept K') (hres : K.ResKept K')
    (hfks' : (Ω.update i out).hidden = Ω.hidden → (Ω.update i out).anchors = Ω.anchors →
      Env.FrozenKillStepsPreWrap D Δ Γ (Ω.update i out))
    (hKv' : ∀ e, K'.visibleChildAt e = none)
    (hKmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hctK : K.IsContentContainer) (hctK' : K'.IsContentContainer) :
    Env.PostWalkCarry D Δ Γ Ω (Ω.update i out) := by
  obtain ⟨h0, -⟩ := anchorRewrite_carry0 hinv hget hcur hQ hrK hwK hto hsubK hwfK' half hanc hres
    hKv' hKmb hctK hctK'
  exact h0.toCarry (hfks' h0.2.2.2.1 h0.2.2.2.2.1)

/-- **(C2) RC-STEP at an activated container in a WALK state**: the content of the activated node
    `u` of a current-frame binding, read at a folded spine `Q`, re-realized EXACTLY against `u`'s
    stored type, `u ↦ u.actSet c'`: the FKS-free carry and the positional origin of the write. -/
theorem rcStepA_walk {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root u c : Value}
    {Q : PathElems} {τ_s : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) :
    ∃ c' out, Write root (Q ++ [.loan]) c' out ∧ Write root Q (u.actSet c') out ∧ c'.toBC = τ_s ∧
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet c c' ∧
      c'.adtCount ≤ c.adtCount ∧ c.ResKept c' ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfRoot := hwf.bindingsWf _ hmem
  have hwfK : u.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK hwfRoot hQ
  have hwfc : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hty : BC.Subtype D Δ.toBC Γh ΑK c.toBC τ_s := RC608.actStored_hasType hs hc hwfK
  have hrc₁ : Read u [.loan] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
  have hrAll : Read root (Q ++ [.loan]) c := hrK.append hrc₁
  have hrc : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c := .base hl hrAll
  have halc : c.AllValidLifetimes Γh := hwf.allLive_read_hctx hrc
  have halu : u.AllValidLifetimes Γh := hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hHLc : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  have hsp : root.FoldedSpineAlong (Q ++ [.loan]) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, RC608.actStored_spine hs hc⟩
  have hbot : PathElem.bot ∉ Q ++ [.loan] := hsp.var_bot_not_mem.2
  have hADany : ∀ Γa : BC.LftCtx, c.AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  obtain ⟨c', hsc, hto', halc', hwfc', -, -, hres, hac, hadt⟩ := RC608.realize (Ω := Ω)
    (Λ := Ω.loanSet) hD hty halc hwfc (hwf.mutBorrowLinked_hctx_of_envRead hrc)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrc) hrc.loanSet_subset
    (RC608.actStored_valid hs halu) hHLc (hADany Γh)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hwu : Write u [.loan] c' (u.actSet c') := Value.actStored_write hs c'
  have hwAll : Write root (Q ++ [.loan]) c' out := Write.append hrK hwu hwK
  have hre : BC.Subtype D Δ.toBC Γh ΑK c'.toBC τ_s := by
    rw [hto']
    exact .reflOld rfl
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwfc' hre
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hsK : Subtype D Δ Γh ΑK Ω.loanSet u (u.actSet c') := Subtype.actSet hs hc hwfK hsc hre
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  obtain ⟨h0, hmc⟩ := anchorRewrite_carry0 hinv hget hcur hQ hrK hwK hto hsK hwfK'
    (fun _ => halu.write hwu halc')
    (Value.ACKept.of_anchors (hwu.anchors_of_anchors hrc₁
      ⟨fun h => (hac h).1, fun h => (hac (hADany _)).2 h⟩))
    (hwu.resKept_of fun r hr' => by
      obtain rfl := hr'.det hrc₁
      exact hres)
    (fun e => by rw [hctK'.visibleChildAt_none])
    (fun ℓ α₀ α τ_p_0 τ_p w => RC608.actSet_ne_mutBorrow_m627B hs ℓ α₀ α τ_p_0 τ_p w)
    hctK hctK'
  exact ⟨c', out, hwAll, hwK, hto', hsc, hadt, hres, h0, hmc⟩

/-- **(C3) RC-STEP at a fold-field container in a WALK state** (round m615A; the realization part
    of `RC608.fold_pass_rcStepF_m608` with the FKS-free carry): the field `k` of the unanchored
    headed fold `K` of a current-frame binding, read at a folded spine `Q`, re-realized EXACTLY
    against its declared field type, `K ↦ K[k ↦ f']`. -/
theorem rcStepF_walk {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {T_d : BC.TypeDecl}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hk : k < vs.length) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    ∃ f' out, Write root (Q ++ [.field k]) f' out ∧
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
      f'.toBC = (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet vs[k] f' ∧
      f'.adtCount ≤ vs[k].adtCount ∧ vs[k].ResKept f' ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  set K := Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ
  set τf := (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
  have hwfRoot := hwf.bindingsWf _ hmem
  have hwfK : K.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK hwfRoot hQ
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hty : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC τf := (hfield T_d hT hk').2
  have hkc : K.childAt (.field k) = some vs[k] := by simp [K, Value.childAt, hk]
  have hrk₁ : Read K [.field k] vs[k] := Read.cons_iff.mpr ⟨vs[k], hkc, .base rfl rfl⟩
  have hrAll : Read root (Q ++ [.field k]) vs[k] := hrK.append hrk₁
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] := .base hl hrAll
  have hKRead : EnvRead Ω ⟨i, Q⟩ K := .base hl hrK
  have half : vs[k].AllValidLifetimes Γh := hwf.allLive_read_hctx hrf
  have halK : K.AllValidLifetimes Γh := hwf.allLive_read_hctx hKRead
  have hvτ : BC.Ty.ValidLifetimes Γh τf := by
    obtain ⟨ha₁, ha₂, -, -, -⟩ := halK
    refine BC.TypeDecl.fieldTypesExists_allLive ha₁ (BC.Tys.allValidLifetimes_iff.mpr ha₂) n
      (fun γ hγ => ?_) (List.getElem_mem hk')
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact BC.LftValid_some.mpr ((Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr (hKRead.hidden_subset η (by simp [K, Value.hidden, hη]))))
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hspQ : root.FoldedSpineAlong (Q ++ [.field k]) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, by
      simp only [K, Value.FoldedSpineAlong]
      exact ⟨vs[k], List.getElem?_eq_getElem hk, trivial⟩⟩
  have hbot : PathElem.bot ∉ Q ++ [.field k] := hspQ.var_bot_not_mem.2
  have hADany : ∀ Γa : BC.LftCtx, vs[k].AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  obtain ⟨f', hsf, hto', half', hwff', -, -, hres, hac, hadt⟩ := RC608.realize (Ω := Ω)
    (Λ := Ω.loanSet) hD hty half hwff (hwf.mutBorrowLinked_hctx_of_envRead hrf)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrf) hrf.loanSet_subset hvτ hHLf (hADany Γh)
  set K' := Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ
  obtain ⟨out, hwK⟩ := read_write_exists hrK K'
  have hwk₁ : Write K [.field k] f' K' :=
    Write.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  have hwAll : Write root (Q ++ [.field k]) f' out := Write.append hrK hwk₁ hwK
  have hfty : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt none) ΑK f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    obtain rfl := hT.unique hT'
    refine ⟨?_, ?_⟩
    · rw [hto']
      exact BC.Compat.reflOld rfl
    · rw [hto']
      exact .reflOld rfl
  obtain ⟨hwfK', hsK⟩ := Value.WellFormed.replaceFoldedField_at_m109C hwfK hk hfty hwff'
    hKRead.loanSet_subset hsf
  have hto : K'.toBC = K.toBC := Value.toBC_wrapFoldedField k _
  obtain ⟨h0, hmc⟩ := anchorRewrite_carry0 hinv hget hcur hQ hrK hwK hto hsK hwfK'
    (fun _ => halK.write hwk₁ half')
    (Value.ACKept.of_anchors (hwk₁.anchors_of_anchors hrk₁
      ⟨fun h => (hac h).1, fun h => (hac (hADany _)).2 h⟩))
    (hwk₁.resKept_of fun r hr' => by
      obtain rfl := hr'.det hrk₁
      exact hres)
    (fun e => by simp [K', Value.visibleChildAt])
    (fun _ _ _ _ _ _ h => by simp [K'] at h) trivial trivial
  exact ⟨f', out, hwAll, hwK, hto', hsf, hadt, hres, h0, hmc⟩

/-! ### The run of RC-W: the top-down exact realization of every opaque node (round m615A) -/

theorem update_update (Ω : Env) (i : Nat) (v w : Value) :
    (Ω.update i v).update i w = Ω.update i w := by
  have h : ∀ es i, Env.updateElems (Env.updateElems es i v) i w = Env.updateElems es i w := by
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

/-- Proof-only (round m615A): **the component of an opaque pin child** — the stored type of an
    activated node (its content, at `loan`), or the declared field type of a headed fold (its field
    `k`). -/
def Comp (D : BC.DeclCtx) (F : Value) (e : PathElem) (κ : BC.Ty) : Prop :=
  (F.actStored = some κ ∧ e = .loan) ∨
  ∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
    (T_d : BC.TypeDecl),
    F = .adt T n false (some (αs, θ)) τs vs ηs ζ φ ∧ e = .field k ∧ D.HasTypeDecl T T_d ∧
    ∃ hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      κ = (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- Proof-only (round m615A): **saturation** — every pin child is saturated, and the content of every
    opaque (not BC-visible) pin child is EXACTLY typed by its component (`M614I.Comp`). The end
    condition of RC-W at its top container. -/
inductive Sat (D : BC.DeclCtx) : Value → Prop
  | mk {v : Value} (hsat : ∀ e d, v.pinChildAt e = some d → Sat D d)
      (hex : ∀ e d, v.pinChildAt e = some d → v.visibleChildAt e = none →
        ∃ κ, Comp D v e κ ∧ d.toBC = κ) : Sat D v

/-- Build a saturation from the per-child facts. -/
theorem Sat.of {v : Value}
    (h : ∀ e d, v.pinChildAt e = some d → Sat D d ∧
      (v.visibleChildAt e = none → ∃ κ, Comp D v e κ ∧ d.toBC = κ)) : Sat D v :=
  .mk (fun e d hp => (h e d hp).1) (fun e d hp => (h e d hp).2)

theorem Sat.child {v d : Value} {e : PathElem} (h : Sat D v) (hp : v.pinChildAt e = some d) :
    Sat D d := by
  cases h with
  | mk hs _ => exact hs e d hp

theorem Sat.exact {v d : Value} {e : PathElem} (h : Sat D v) (hp : v.pinChildAt e = some d)
    (hn : v.visibleChildAt e = none) : ∃ κ, Comp D v e κ ∧ d.toBC = κ := by
  cases h with
  | mk _ hx => exact hx e d hp hn

theorem Sat.of_noPin {v : Value} (h : ∀ e, v.pinChildAt e = none) : Sat D v :=
  .of fun e d hp => by
    rw [h e] at hp
    cases hp

/-- A pin path extended by a pin child. -/
theorem pinAlong_snoc : ∀ {P : PathElems} {root v w : Value} {E : PathElem}, root.PinAlong P →
    Read root P v → v.pinChildAt E = some w → root.PinAlong (P ++ [E])
  | [], _, _, w, _, _, hr, hp => by
      cases Read.det hr (.base rfl rfl)
      exact Value.pinAlong_cons.mpr ⟨w, hp, trivial⟩
  | _ :: _, _, _, _, _, hpa, hr, hp => by
      obtain ⟨c, hc, hP⟩ := Value.pinAlong_cons.mp hpa
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      rw [Value.pinChildAt_childAt hc] at hc₁
      cases hc₁
      exact Value.pinAlong_cons.mpr ⟨c, hc, pinAlong_snoc hP hr₁ hp⟩

/-- A write below a child is a write of the node with that child replaced. -/
theorem lift_child {root out v w w' : Value} {P : PathElems} {E : PathElem}
    (hr : Read root P v) (hc : v.childAt E = some w) (hw : Write root (P ++ [E]) w' out) :
    Write root P (v.setChildTuD E w') out := by
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hw
  cases Read.det hr₁ hr
  obtain rfl := Write.det hw₁ (Write.of_cons_tuD hc (Write.base rfl rfl))
  exact hw₀

/-- Proof-only (round m615A): **the result of saturating the value `v` at `P` of the binding `i`**. -/
def SatRes (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (root : Value)
    (P : PathElems) (v : Value) : Prop :=
  ∃ v' out, Write root P v' out ∧ v'.toBC = v.toBC ∧ Sat D v' ∧
    Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out

/-- Proof-only (round m615A): **the run of RC-W at a container of measure `(N, M)`** (the ADT nodes
    of its content, the size of its component). -/
def RunStmt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (N M : Nat) : Prop :=
  ∀ {Ω : Env} {i : Nat} {x : String} {root : Value} {Q : PathElems} {e : PathElem} {c : Value}
    {κ : BC.Ty}, c.adtCount = N → sizeOf κ = M → Env.SimInvariantCore D Δ Γ Ω →
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    root.PinAlong (Q ++ [e]) → RC608.Cont D root Q e c κ →
    ∃ c' out, Write root (Q ++ [e]) c' out ∧ c'.toBC = κ ∧ Sat D c' ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out

/-- **RC-STEP at a cascade container** (either kind): the FKS-free carry. -/
theorem rcStep {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    {i : Nat} {x : String} {root c : Value} {Q : PathElems} {e : PathElem} {κ : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hcont : RC608.Cont D root Q e c κ) :
    ∃ c' out, Write root (Q ++ [e]) c' out ∧ c'.toBC = κ ∧ c'.adtCount ≤ c.adtCount ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out := by
  rcases hcont with ⟨X, hrX, hs, rfl, hc⟩ |
    ⟨T, n, αs, θ, τs, vs, ηs, φ, k, T_d, hrK, rfl, hck, hT, hk', rfl⟩
  · obtain ⟨c', out, hw, -, hto, -, hadt, -, h0, hmc⟩ := rcStepA_walk hinv hcur hget hQ hrX hs hc
    exact ⟨c', out, hw, hto, hadt, h0, hmc⟩
  · obtain ⟨hkv, hck'⟩ := List.getElem?_eq_some_iff.mp hck
    subst hck'
    obtain ⟨f', out, hw, -, hto, -, hadt, -, h0, hmc⟩ :=
      rcStepF_walk hinv hcur hget hQ hrK hkv hT hk'
    exact ⟨f', out, hw, hto, hadt, h0, hmc⟩

/-- Saturation at a node with one pin child, BC-visible. -/
theorem satVis_one {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root v w : Value}
    {P : PathElems} {E : PathElem} (hr : Read root P v) (hc : v.childAt E = some w)
    (hpin : ∀ c' e d, (v.setChildTuD E c').pinChildAt e = some d → e = E ∧ d = c')
    (hvis : ∀ c', (v.setChildTuD E c').visibleChildAt E = some c')
    (ih : SatRes D Δ Γ Ω i root (P ++ [E]) w) : SatRes D Δ Γ Ω i root P v := by
  obtain ⟨w', out, hw, hto, hsat, h0, hmc⟩ := ih
  refine ⟨v.setChildTuD E w', out, lift_child hr hc hw, ?_, ?_, h0, hmc⟩
  · exact Write.toBC_congr (Write.of_cons_tuD hc (.base rfl rfl))
      (Read.cons_iff.mpr ⟨w, hc, .base rfl rfl⟩) hto
  · refine .of fun e d hp => ?_
    obtain ⟨rfl, rfl⟩ := hpin w' e d hp
    exact ⟨hsat, fun hn => by
      rw [hvis d] at hn
      cases hn⟩

/-- Saturation at an activated node: its content run. -/
theorem satVis_act {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {root v d : Value}
    {P : PathElems} {τ : BC.Ty} (hr : Read root P v) (hs : v.actStored = some τ)
    (hc : v.childAt .loan = some d)
    (ih : ∃ d' out, Write root (P ++ [.loan]) d' out ∧ d'.toBC = τ ∧ Sat D d' ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out) : SatRes D Δ Γ Ω i root P v := by
  obtain ⟨d', out, hw, hto, hsat, h0, hmc⟩ := ih
  refine ⟨v.setChildTuD .loan d', out, lift_child hr hc hw, ?_, ?_, h0, hmc⟩
  · cases v with
    | activatedResBorrow => simp only [Value.setChildTuD, Value.toBC]
    | activatedResLoan => simp only [Value.setChildTuD, Value.toBC]
    | _ => simp [Value.actStored] at hs
  · refine .of fun e y hp => ?_
    cases v with
    | activatedResBorrow α τ_p β τ_f u =>
        cases e with
        | loan =>
            simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at hp
            subst hp
            exact ⟨hsat, fun _ => ⟨τ, .inl ⟨hs, rfl⟩, hto⟩⟩
        | var | deref | cycle | bot | field | ifThenElse =>
            simp [Value.setChildTuD, Value.pinChildAt] at hp
    | activatedResLoan α τ_p τ_c β τ_f u =>
        cases e with
        | loan =>
            simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at hp
            subst hp
            exact ⟨hsat, fun _ => ⟨τ, .inl ⟨hs, rfl⟩, hto⟩⟩
        | var | deref | cycle | bot | field | ifThenElse =>
            simp [Value.setChildTuD, Value.pinChildAt] at hp
    | _ => simp [Value.actStored] at hs

/-- **The fields loop**: the fields of a node at `P` processed one by one, left to right. -/
theorem fieldsLoop {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root : Value} {P : PathElems} (mk : List Value → Value) (vs : List Value)
    (hmkc : ∀ ws j, (mk ws).childAt (.field j) = ws[j]?)
    (hmks : ∀ ws j c', (mk ws).setChildTuD (.field j) c' = mk (ws.set j c'))
    (Good : Nat → Value → Prop)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hget : Ω.bindings[i]? = some (.named x, root))
    (hr : Read root P (mk vs)) (hpa : root.PinAlong P)
    (hstep : ∀ j (hj : j < vs.length) {root' : Value} {ws : List Value},
      Carry0 D Δ Γ Ω (Ω.update i root') → Read root' P (mk ws) → ws.length = vs.length →
      ws[j]? = some vs[j] → root'.PinAlong P →
      ∃ w' out, Write root' (P ++ [.field j]) w' out ∧ Good j w' ∧
        Carry0 D Δ Γ (Ω.update i root') ((Ω.update i root').update i out) ∧ MbChain root' out) :
    ∃ ws out, Write root P (mk ws) out ∧ ws.length = vs.length ∧
      (∀ j (hj : j < ws.length), Good j ws[j]) ∧ Carry0 D Δ Γ Ω (Ω.update i out) ∧
      MbChain root out := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have key : ∀ m, m ≤ vs.length → ∃ ws out, Write root P (mk ws) out ∧ ws.length = vs.length ∧
      (∀ j, m ≤ j → ws[j]? = vs[j]?) ∧ (∀ j (hj : j < ws.length), j < m → Good j ws[j]) ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨vs, root, hr.write_self, rfl, fun _ _ => rfl,
          fun _ _ h => absurd h (Nat.not_lt_zero _), ?_, MbChain.refl _⟩
        rw [update_self hl]
        exact Carry0.refl hinv
    | succ m ih =>
        intro hm
        obtain ⟨ws, out, hw, hlen, hsame, hgood, h0, hmc⟩ := ih (by omega)
        have hrw : Read out P (mk ws) := hw.readback
        have hwj : ws[m]? = some vs[m] := by
          rw [hsame m le_rfl]
          exact List.getElem?_eq_getElem (by omega)
        obtain ⟨w', out', hw', hg, h0', hmc'⟩ :=
          hstep m (by omega) h0 hrw hlen hwj (Write.pinAlong hw hpa)
        have hc : (mk ws).childAt (.field m) = some vs[m] := by
          rw [hmkc]
          exact hwj
        have hw'' : Write out P (mk (ws.set m w')) out' := by
          rw [← hmks]
          exact lift_child hrw hc hw'
        refine ⟨ws.set m w', out', write_write hw hw'', by simp [hlen], ?_, ?_, ?_,
          hmc.trans hmc'⟩
        · intro j hj
          rw [List.getElem?_set_ne (by omega)]
          exact hsame j (by omega)
        · intro j hj hjm
          by_cases hjm' : j = m
          · subst hjm'
            simp only [List.getElem_set_self]
            exact hg
          · simp only [List.getElem_set_ne (Ne.symm hjm')]
            exact hgood j (by simpa using hj) (by omega)
        · rw [update_update] at h0'
          exact h0.trans h0'
  obtain ⟨ws, out, hw, hlen, -, hgood, h0, hmc⟩ := key vs.length le_rfl
  exact ⟨ws, out, hw, hlen, fun j hj => hgood j hj (hlen ▸ hj), h0, hmc⟩

/-- Saturation at an activated node, from the run at its content (the measure checked). -/
theorem satVis_actIH {Δ : TyVarCtx} {Γ : BC.LftCtx} {N M : Nat}
    (IH : ∀ N' M', N' < N ∨ (N' = N ∧ M' < M) → RunStmt D Δ Γ N' M') {Ω : Env} {i : Nat}
    {x : String} {root v w : Value} {P : PathElems} {τ : BC.Ty}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hpa : root.PinAlong P) (hr : Read root P v)
    (hN : v.adtCount ≤ N) (hM : sizeOf v.toBC ≤ M) (hs : v.actStored = some τ)
    (hc : v.childAt .loan = some w) (hp : v.pinChildAt .loan = some w) :
    SatRes D Δ Γ Ω i root P v := by
  have h1 := RC608.adtCount_child_le hc
  have h2 := RC608.actStored_size hs
  have hlt : w.adtCount < N ∨ (w.adtCount = N ∧ sizeOf τ < M) := by
    by_cases h : w.adtCount < N
    · exact .inl h
    · exact .inr ⟨by omega, by omega⟩
  exact satVis_act hr hs hc (IH _ _ hlt rfl rfl hinv hcur hget (pinAlong_snoc hpa hr hp)
    (.inl ⟨v, hr, hs, rfl, hc⟩))

/-- **Saturation of a value at a pin path** (round m615A): the visible skeleton is walked, every
    opaque pin child's content is run (the oracle `IH`, at a smaller measure). By strong induction on
    the size of the value. -/
theorem satVis {Δ : TyVarCtx} {Γ : BC.LftCtx} (N M : Nat)
    (IH : ∀ N' M', N' < N ∨ (N' = N ∧ M' < M) → RunStmt D Δ Γ N' M') :
    ∀ (s : Nat) (v : Value), sizeOf v = s → ∀ {Ω : Env} {i : Nat} {x : String} {root : Value}
      {P : PathElems}, Env.SimInvariantCore D Δ Γ Ω → i < Ω.curFrame.bindings.length →
      Ω.bindings[i]? = some (.named x, root) → root.PinAlong P → Read root P v →
      v.adtCount ≤ N → sizeOf v.toBC ≤ M → SatRes D Δ Γ Ω i root P v := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  intro v hs Ω i x root P hinv hcur hget hpa hr hN hM
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  /- a BC-visible child, at any state of the run of this binding -/
  have hvisRec : ∀ (E : PathElem) (w : Value) {root' : Value} {ws : Value},
      Carry0 D Δ Γ Ω (Ω.update i root') → root'.PinAlong P → Read root' P ws →
      ws.visibleChildAt E = some w → v.childAt E = some w → v.visibleChildAt E = some w →
      SatRes D Δ Γ (Ω.update i root') i root' (P ++ [E]) w := by
    intro E w root' ws h0 hpa' hr' hvw hcv hvv
    have hcw := Value.childAt_of_visibleChildAt hvw
    exact ihs (sizeOf w) (hs ▸ Value.sizeOf_childAt hcv) w rfl h0.core
      (by rw [Env.curFrame_bindings_length_update]; exact hcur) (bindings_update_self hget)
      (pinAlong_snoc hpa' hr' (Value.visibleChildAt_pinChildAt hvw))
      (hr'.append (Read.cons_iff.mpr ⟨w, hcw, .base rfl rfl⟩))
      (le_trans (RC608.adtCount_child_le hcv) hN)
      (le_trans (RC608.sizeOf_toBC_visibleChild hvv) hM)
  have h00 : Carry0 D Δ Γ Ω (Ω.update i root) := by
    rw [update_self hl]
    exact Carry0.refl hinv
  have hupd : Ω.update i root = Ω := update_self hl
  have hvisRec0 : ∀ (E : PathElem) (w : Value), v.visibleChildAt E = some w →
      SatRes D Δ Γ Ω i root (P ++ [E]) w := fun E w hvv => by
    have h := hvisRec E w h00 hpa hr hvv (Value.childAt_of_visibleChildAt hvv) hvv
    rwa [hupd] at h
  cases hh : v.pinSpineHead with
  | false =>
      have hnp : ∀ e, v.pinChildAt e = none := fun e => by
        cases hpc : v.pinChildAt e with
        | none => rfl
        | some d =>
            have := Value.pinSpineHead_of_pinChildAt hpc
            rw [hh] at this
            cases this
      exact ⟨v, root, hr.write_self, rfl, Sat.of_noPin hnp, h00, MbChain.refl _⟩
  | true =>
  cases v with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      exact satVis_one (E := .deref) hr rfl
        (fun c' e d h => by
          cases e with
          | deref =>
              simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse =>
              simp [Value.setChildTuD, Value.pinChildAt] at h)
        (fun c' => rfl) (hvisRec0 .deref w rfl)
  | box w =>
      exact satVis_one (E := .deref) hr rfl
        (fun c' e d h => by
          cases e with
          | deref =>
              simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | loan | cycle | bot | field | ifThenElse =>
              simp [Value.setChildTuD, Value.pinChildAt] at h)
        (fun c' => rfl) (hvisRec0 .deref w rfl)
  | fakeMutLoan α w =>
      exact satVis_one (E := .loan) hr rfl
        (fun c' e d h => by
          cases e with
          | loan =>
              simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse =>
              simp [Value.setChildTuD, Value.pinChildAt] at h)
        (fun c' => rfl) (hvisRec0 .loan w rfl)
  | shrLoan vis ℓ α w =>
      exact satVis_one (E := .loan) hr rfl
        (fun c' e d h => by
          cases e with
          | loan =>
              simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | cycle | bot | field | ifThenElse =>
              simp [Value.setChildTuD, Value.pinChildAt] at h)
        (fun c' => rfl) (hvisRec0 .loan w rfl)
  | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
      cases res with
      | false => simp [Value.pinSpineHead] at hh
      | true =>
          exact satVis_one (E := .loan) hr rfl
            (fun c' e d h => by
              cases e with
              | loan =>
                  simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
                  exact ⟨rfl, h.symm⟩
              | var | deref | cycle | bot | field | ifThenElse =>
                  simp [Value.setChildTuD, Value.pinChildAt] at h)
            (fun c' => rfl) (hvisRec0 .loan w rfl)
  | ifThenElse sv b w τ_i_0 τ =>
      exact satVis_one (E := .ifThenElse) hr rfl
        (fun c' e d h => by
          cases e with
          | ifThenElse =>
              simp only [Value.setChildTuD, Value.pinChildAt, Option.some.injEq] at h
              exact ⟨rfl, h.symm⟩
          | var | deref | loan | cycle | bot | field =>
              simp [Value.setChildTuD, Value.pinChildAt] at h)
        (fun c' => rfl) (hvisRec0 .ifThenElse w rfl)
  | activatedResBorrow α τ_p β τ_f w =>
      exact satVis_actIH IH hinv hcur hget hpa hr hN hM rfl rfl rfl
  | activatedResLoan α τ_p τ_c β τ_f w =>
      exact satVis_actIH IH hinv hcur hget hpa hr hN hM rfl rfl rfl
  | tuple vs =>
      obtain ⟨ws, out, hw, hlen, hgood, h0, hmc⟩ := fieldsLoop (D := D) (x := x) Value.tuple vs
        (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun j w' => ∃ w, vs[j]? = some w ∧ w'.toBC = w.toBC ∧ Sat D w') hinv hget hr hpa
        (fun j hj root' ws h0 hr' hlen' hwj hpa' => by
          obtain ⟨w', out, hw', hto, hsat, h0', hmc'⟩ :=
            hvisRec (.field j) vs[j] h0 hpa' hr' (by simpa [Value.visibleChildAt] using hwj)
              (by simp [Value.childAt, hj]) (by simp [Value.visibleChildAt, hj])
          exact ⟨w', out, hw', ⟨vs[j], List.getElem?_eq_getElem hj, hto, hsat⟩, h0', hmc'⟩)
      refine ⟨.tuple ws, out, hw, ?_, ?_, h0, hmc⟩
      · simp only [Value.toBC, BC.Ty.tuple.injEq]
        apply List.ext_getElem (by simp [hlen])
        intro j h1 h2
        simp only [List.getElem_map]
        obtain ⟨w, hw', hto, -⟩ := hgood j (by simpa using h1)
        rw [hto, (List.getElem?_eq_some_iff.mp hw').2.symm]
      · refine .of fun e d hp => ?_
        cases e with
        | field j =>
            simp only [Value.pinChildAt] at hp
            obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
            obtain ⟨w, -, -, hsat⟩ := hgood j hj
            refine ⟨hsat, fun hn => ?_⟩
            simp [Value.visibleChildAt, hj] at hn
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.pinChildAt] at hp
  | variants T n τs vs V =>
      have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
        simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
      have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
      have hn : n < V.length :=
        (hwf.bindingsWf _ hmem).variantsGuarded_m638 P T n τs vs V hr
      obtain ⟨ws, out, hw, hlen, hgood, h0, hmc⟩ := fieldsLoop (D := D) (x := x)
        (fun ws => Value.variants T n τs ws V) vs
        (fun _ _ => rfl) (fun _ _ _ => rfl)
        (fun j w' => ∃ w, vs[j]? = some w ∧ w'.toBC = w.toBC ∧ Sat D w') hinv hget hr hpa
        (fun j hj root' ws h0 hr' hlen' hwj hpa' => by
          obtain ⟨w', out, hw', hto, hsat, h0', hmc'⟩ :=
            hvisRec (.field j) vs[j] h0 hpa' hr' (by simpa [Value.visibleChildAt, hn] using hwj)
              (by simp [Value.childAt, hj]) (by simp [Value.visibleChildAt, hn, hj])
          exact ⟨w', out, hw', ⟨vs[j], List.getElem?_eq_getElem hj, hto, hsat⟩, h0', hmc'⟩)
      refine ⟨.variants T n τs ws V, out, hw, ?_, ?_, h0, hmc⟩
      · have hmap : ws.map Value.toBC = vs.map Value.toBC := by
          apply List.ext_getElem (by simp [hlen])
          intro j h1 h2
          simp only [List.getElem_map]
          obtain ⟨w, hw', hto, -⟩ := hgood j (by simpa using h1)
          rw [hto, (List.getElem?_eq_some_iff.mp hw').2.symm]
        simp only [Value.toBC, hmap]
      · refine .of fun e d hp => ?_
        cases e with
        | field j =>
            simp only [Value.pinChildAt] at hp
            obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
            obtain ⟨w, -, -, hsat⟩ := hgood j hj
            refine ⟨hsat, fun hnv => ?_⟩
            simp [Value.visibleChildAt, hn, hj] at hnv
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.pinChildAt] at hp
  | adt T n cons hdr τs vs ηs ζ φ =>
      cases cons with
      | true =>
          obtain ⟨ws, out, hw, hlen, hgood, h0, hmc⟩ := fieldsLoop (D := D) (x := x)
            (fun ws => Value.adt T n true hdr τs ws ηs ζ φ) vs
            (fun _ _ => rfl) (fun _ _ _ => rfl)
            (fun j w' => ∃ w, vs[j]? = some w ∧ w'.toBC = w.toBC ∧ Sat D w') hinv hget hr hpa
            (fun j hj root' ws h0 hr' hlen' hwj hpa' => by
              obtain ⟨w', out, hw', hto, hsat, h0', hmc'⟩ :=
                hvisRec (.field j) vs[j] h0 hpa' hr' (by simpa [Value.visibleChildAt] using hwj)
                  (by simp [Value.childAt, hj]) (by simp [Value.visibleChildAt, hj])
              exact ⟨w', out, hw', ⟨vs[j], List.getElem?_eq_getElem hj, hto, hsat⟩, h0', hmc'⟩)
          refine ⟨.adt T n true hdr τs ws ηs ζ φ, out, hw, ?_, ?_, h0, hmc⟩
          · simp only [Value.toBC, BC.Ty.cons.injEq, true_and]
            apply List.ext_getElem (by simp [hlen])
            intro j h1 h2
            simp only [List.getElem_map]
            obtain ⟨w, hw', hto, -⟩ := hgood j (by simpa using h1)
            rw [hto, (List.getElem?_eq_some_iff.mp hw').2.symm]
          · refine .of fun e d hp => ?_
            cases e with
            | field j =>
                simp only [Value.pinChildAt] at hp
                obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
                obtain ⟨w, -, -, hsat⟩ := hgood j hj
                refine ⟨hsat, fun hn => ?_⟩
                simp [Value.visibleChildAt, hj] at hn
            | var | deref | loan | cycle | bot | ifThenElse => simp [Value.pinChildAt] at hp
      | false =>
          have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
            simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
          have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
          have hζ : ζ = none := Read.adt_anchor_none hinv.hiddenWf (p := (.named x, root)) hmem hr
            hpa.bot_not_mem
          subst hζ
          have hwfF := Value.WellFormed.read_at_spine hr (hwf.bindingsWf _ hmem)
            (Value.PinAlong.foldedSpine _ hpa)
          obtain ⟨T_d, hT, hcons, -, -, -, -, -, hflen, -, -, -, -⟩ := hwfF
          obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hdr = some (αs, θ) := by
            cases hdr with
            | none => exact absurd (hcons.mpr rfl) (by simp)
            | some h => exact ⟨h.1, h.2, rfl⟩
          simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hflen
          set fts := T_d.fieldTypesExists n αs τs (ηs.map some)
          obtain ⟨ws, out, hw, hlen, hgood, h0, hmc⟩ := fieldsLoop (D := D) (x := x)
            (fun ws => Value.adt T n false (some (αs, θ)) τs ws ηs none φ) vs
            (fun _ _ => rfl) (fun _ _ _ => rfl)
            (fun j w' => ∃ hk' : j < fts.length, w'.toBC = fts[j] ∧ Sat D w') hinv hget hr hpa
            (fun j hj root' ws h0 hr' hlen' hwj hpa' => by
              have hk' : j < fts.length := hflen ▸ hj
              have hlt : vs[j].adtCount < N := by
                have h1 := (RC608.adtCount_child_lt (v := Value.adt T n false (some (αs, θ)) τs vs
                  ηs none φ) (c := vs[j]) (e := .field j) (by simp [Value.childAt, hj])).2 _ _ _ _ _ _ _ _ _ rfl
                omega
              obtain ⟨d', out, hw', hto, hsat, h0', hmc'⟩ := IH _ _ (.inl hlt) rfl rfl h0.core
                (by rw [Env.curFrame_bindings_length_update]; exact hcur)
                (bindings_update_self hget)
                (pinAlong_snoc hpa' hr' (by simpa [Value.pinChildAt] using hwj))
                (.inr ⟨T, n, αs, θ, τs, ws, ηs, φ, j, T_d, hr', rfl, hwj, hT, hk', rfl⟩)
              exact ⟨d', out, hw', ⟨hk', hto, hsat⟩, h0', hmc'⟩)
          refine ⟨.adt T n false (some (αs, θ)) τs ws ηs none φ, out, hw,
            Value.toBC_adtFolded_m605B, ?_, h0, hmc⟩
          refine .of fun e d hp => ?_
          cases e with
          | field j =>
              simp only [Value.pinChildAt] at hp
              obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp
              obtain ⟨hk', hto, hsat⟩ := hgood j hj
              exact ⟨hsat, fun _ => ⟨fts[j], .inr ⟨T, n, αs, θ, τs, ws, ηs, none, φ, j, T_d, rfl, rfl,
                hT, hk', rfl⟩, hto⟩⟩
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.pinChildAt] at hp
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
  | bot | fnPtr => simp [Value.pinSpineHead] at hh

/-- **RC-W, the run** (round m615A): from any container of a current-frame binding at a pin path,
    a composite of RC-STEPs (an FKS-free carry, a positional origin) after which the container's
    content is EXACT against its component and SATURATED. By strong induction on the ADT nodes of the
    content, then on the size of the component (m608B's measure). -/
theorem run_all (Δ : TyVarCtx) (Γ : BC.LftCtx) : ∀ N M, RunStmt D Δ Γ N M := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro Ω i x root Q e c κ hN hM hinv hcur hget hpa hcont
  have IH : ∀ N' M', N' < N ∨ (N' = N ∧ M' < M) → RunStmt D Δ Γ N' M' := fun N' M' h => by
    rcases h with hlt | ⟨rfl, hlt⟩
    · exact ihN N' hlt M'
    · exact ihM M' hlt
  obtain ⟨c', out, hw, hto, hadt, h0, hmc⟩ := rcStep hinv hcur hget
    (Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix hpa)) hcont
  obtain ⟨c'', out₂, hw₂, hto₂, hsat, h0₂, hmc₂⟩ := satVis N M IH (sizeOf c') c' rfl h0.core
    (by rw [Env.curFrame_bindings_length_update]; exact hcur) (bindings_update_self hget)
    (Write.pinAlong hw hpa) hw.readback (hN ▸ hadt) (by rw [hto, hM])
  refine ⟨c'', out₂, write_write hw hw₂, hto₂.trans hto, hsat, ?_, hmc.trans hmc₂⟩
  rw [update_update] at h0₂
  exact h0.trans h0₂

/-! ### The end condition of RC-W (E1–E4, round m615A) -/

/-- The BC view of a headed fold (a copy of `Value.toBC_adt_folded_m460A`). -/
theorem toBC_fold (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC = .adt T (αs.map BC.LftVar.ofOpt) τs := by
  simp only [Value.toBC]
  congr 1
  induction αs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, ← ih]
      simp

/-- The view of a mutable borrow is a lifetime of its BC view. -/
theorem view_mem_toBC {ℓ : LoanId} {α₀ y : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    y ∈ (Value.mutBorrow ℓ α₀ (some y) τ_p_0 τ_p w).toBC.lifetimes := by
  simp [Value.toBC, BC.Ty.lifetimes]

/-- **(E1–E2) the views below a saturated value**: a mutable borrow at a pin path of a saturated
    value has its view among the lifetimes of the value's BC view or among the existentials of a
    fold on its path. -/
theorem sat_views : ∀ {P : PathElems} {v : Value} {ℓ : LoanId} {α₀ y : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}, Sat D v → v.PinAlong P →
    Read v P (.mutBorrow ℓ α₀ (some y) τ_p_0 τ_p w) →
    y ∈ v.toBC.lifetimes ∨ ∃ (Q : PathElems) (k : Nat) (R : PathElems) (T : String) (n : Nat)
      (hdr : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool),
      P = Q ++ .field k :: R ∧ Read v Q (.adt T n false hdr τs vs ηs ζ φ) ∧ y ∈ ηs
  | [], _, _, _, _, _, _, _, _, _, hr => by
      cases Read.det hr (.base rfl rfl)
      exact .inl view_mem_toBC
  | e :: P, v, ℓ, α₀, y, τ_p_0, τ_p, w, hsat, hpa, hr => by
      obtain ⟨d, hpd, hP⟩ := Value.pinAlong_cons.mp hpa
      obtain ⟨d', hd', hrd⟩ := Read.cons_iff.mp hr
      rw [Value.pinChildAt_childAt hpd] at hd'
      cases hd'
      have hlift : (∃ (Q : PathElems) (k : Nat) (R : PathElems) (T : String) (n : Nat)
          (hdr : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
          (ζ : Option Lifetime) (φ : Bool),
          P = Q ++ .field k :: R ∧ Read d Q (.adt T n false hdr τs vs ηs ζ φ) ∧ y ∈ ηs) →
          ∃ (Q : PathElems) (k : Nat) (R : PathElems) (T : String) (n : Nat)
          (hdr : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
          (ζ : Option Lifetime) (φ : Bool),
          e :: P = Q ++ .field k :: R ∧ Read v Q (.adt T n false hdr τs vs ηs ζ φ) ∧ y ∈ ηs := by
        rintro ⟨Q, k, R, T, n, hdr, τs, vs, ηs, ζ, φ, rfl, hrQ, hy⟩
        exact ⟨e :: Q, k, R, T, n, hdr, τs, vs, ηs, ζ, φ, rfl,
          Read.cons_iff.mpr ⟨d, Value.pinChildAt_childAt hpd, hrQ⟩, hy⟩
      rcases sat_views (hsat.child hpd) hP hrd with hy | hf
      · cases hvc : v.visibleChildAt e with
        | some d₂ =>
            have h₂ := Value.visibleChildAt_pinChildAt hvc
            rw [hpd] at h₂
            cases h₂
            refine .inl (Read.toBC_lifetimes_subset (Read.cons_iff.mpr
              ⟨d, Value.pinChildAt_childAt hpd, .base rfl rfl⟩)
              (Value.visibleAlong_cons.mpr ⟨d, hvc, Value.visibleAlong_nil _⟩) hy)
        | none =>
            obtain ⟨κ, hcomp, hto⟩ := hsat.exact hpd hvc
            rw [hto] at hy
            rcases hcomp with ⟨hs, -⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, rfl, rfl, -, hk', rfl⟩
            · exact .inl (Value.actStored_lifetimes_m473A hs hy)
            · rcases Finset.mem_union.mp (FoldExLink.fieldTypesExists_lifetimes_subset (T := T)
                (List.getElem?_eq_getElem hk') hy) with h | h
              · exact .inl (by rw [toBC_fold]; exact h)
              · exact .inr ⟨[], k, P, T, n, some (αs, θ), τs, vs, ηs, ζ, φ, rfl, .base rfl rfl,
                  List.mem_toFinset.mp h⟩
      · exact .inr (hlift hf)

/-- **(E3) the hidden views below a saturated content of a visible container**: below the
    container `X` at a VISIBLE position `Q` of a named root (whose BC view names no hidden
    lifetime, `hidden_wf`), a mutable borrow at a pin path of the saturated, exact content of `X`'s
    opaque child `e` has a hidden view only when a fold on its path hides it. -/
theorem ec_views {Ω : Env} {root X c : Value} {Q P : PathElems} {e : PathElem} {κ : BC.Ty}
    (hnh : Ω.hidden.toFinset ∩ root.toBC.lifetimes = ∅) (hrX : Read root Q X)
    (hvQ : root.VisibleAlong Q) (hpc : X.pinChildAt e = some c) (hcomp : Comp D X e κ)
    (hto : c.toBC = κ) (hsat : Sat D c) (hpa : c.PinAlong P) {ℓ : LoanId} {α₀ y : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : Read c P (.mutBorrow ℓ α₀ (some y) τ_p_0 τ_p w))
    (hy : y ∈ Ω.hidden) :
    ∃ (Q' : PathElems) (k : Nat) (R : PathElems) (T : String) (n : Nat)
      (hdr : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool),
      Q ++ e :: P = Q' ++ .field k :: R ∧ Read root Q' (.adt T n false hdr τs vs ηs ζ φ) ∧ y ∈ ηs := by
  have hnot : y ∉ root.toBC.lifetimes := fun hm => by
    have : y ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hm⟩
    rw [hnh] at this
    simp at this
  have hXl : X.toBC.lifetimes ⊆ root.toBC.lifetimes := Read.toBC_lifetimes_subset hrX hvQ
  have hrc : Read X [e] c := Read.cons_iff.mpr ⟨c, Value.pinChildAt_childAt hpc, .base rfl rfl⟩
  rcases sat_views hsat hpa hr with hm | ⟨Q₁, k, R, T, n, hdr, τs, vs, ηs, ζ, φ, rfl, hrQ, hη⟩
  · rw [hto] at hm
    rcases hcomp with ⟨hs, -⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, rfl, rfl, -, hk', rfl⟩
    · exact absurd (hXl (Value.actStored_lifetimes_m473A hs hm)) hnot
    · rcases Finset.mem_union.mp (FoldExLink.fieldTypesExists_lifetimes_subset (T := T)
        (List.getElem?_eq_getElem hk') hm) with h | h
      · exact absurd (hXl (by rw [toBC_fold]; exact h)) hnot
      · exact ⟨Q, k, P, T, n, some (αs, θ), τs, vs, ηs, ζ, φ, rfl, hrX, List.mem_toFinset.mp h⟩
  · exact ⟨Q ++ e :: Q₁, k, R, T, n, hdr, τs, vs, ηs, ζ, φ, by simp,
      by simpa using hrX.append (hrc.append hrQ), hη⟩

/-- **(E3–E4) a subject below a saturated content passes (R)**: in the walk context, a mutable
    borrow at a pin path of the saturated, exact content of a VISIBLE container's opaque child, with
    `α₀` hidden and unprotected, outside the folds hiding `α₀`'s chain, and a dead-good BC view, is
    typed at its promise (its view is not `α₀` nor in its chain — a fold on its path would hide it —
    so (HF) makes it dead). -/
theorem ec_R {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root X c : Value} {Q P : PathElems} {e : PathElem} {κ : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hrX : Read root Q X)
    (hvQ : root.VisibleAlong Q) (hpc : X.pinChildAt e = some c) (hcomp : Comp D X e κ)
    (hto : c.toBC = κ) (hsat : Sat D c) (hpa : c.PinAlong P) {ℓ : LoanId} {α₀ : Lifetime}
    {r : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read c P (.mutBorrow ℓ α₀ r τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ e :: P⟩ α₀)
    (hle : BC.LftLe (Env.hctx Γ Ω) r (some α₀))
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω)
      (Value.mutBorrow ℓ α₀ r τ_p_0 τ_p w).toBC) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine image_full hhw hα hle (fun y hry => ?_) hg
  subst hry
  have hhid : y = α₀ ∨ y ∈ Env.chain Ω α₀ → y ∈ Ω.hidden := by
    rintro (rfl | hc)
    · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1
    · unfold Env.chain at hc
      exact List.mem_toFinset.mp (Finset.mem_filter.mp hc).1
  have hifhc : ¬ (y = α₀ ∨ y ∈ Env.chain Ω α₀) := fun hyc => by
    obtain ⟨Q', k, R, T, n, hdr, τs, vs, ηs, ζ, φ, hpath, hrQ, hη⟩ :=
      ec_views (hhw.2.2.1 x root hmem) hrX hvQ hpc hcomp hto hsat hpa hr (hhid hyc)
    refine hch ⟨⟨i, Q'⟩, .field k, R, T, n, hdr, τs, vs, ηs, ζ, φ, rfl, hpath, .base hl hrQ, ?_⟩
    rcases hyc with rfl | hc
    · exact .inl hη
    · exact .inr ⟨y, hη, hc⟩
  exact ⟨fun h => hifhc (.inl h), fun h => hifhc (.inr h)⟩

/-! ### The pre-wrap FKS at the end of RC-W (round m615A) -/

/-- The two forms of the pre-wrap FKS from the full form. -/
theorem forms_of_full {Δ : TyVarCtx} {Θ : BC.LftCtx} {α : Option Lifetime} {α₀ : Lifetime}
    {w : Value} {τ : BC.Ty} (h : HasType D Δ Θ ∅ w τ) :
    (α = none → HasType D Δ Θ ∅ w τ) ∧ (α ≠ none → HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ) := by
  refine ⟨fun _ => h, fun _ => ?_⟩
  unfold HasType at h ⊢
  exact BC.Subtype.mono (BC.Ctx.Le.kill_self Θ (some α₀)) h

/-- The two forms of the pre-wrap FKS from the form killed at the view. -/
theorem forms_of_killView {Δ : TyVarCtx} {Θ : BC.LftCtx} {α : Option Lifetime} {α₀ : Lifetime}
    {w : Value} {τ : BC.Ty} (hle : BC.LftLe Θ α (some α₀)) (h : HasType D Δ (Θ.killOpt α) ∅ w τ) :
    (α = none → HasType D Δ Θ ∅ w τ) ∧ (α ≠ none → HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ) := by
  refine ⟨fun hα => ?_, fun _ => ?_⟩
  · subst hα
    exact h
  · unfold HasType at h ⊢
    exact BC.Subtype.mono (BC.Ctx.Le.kill_le hle) h

/-- A pin path extended by a pin path. -/
theorem pinAlong_append : ∀ {P S : PathElems} {v w : Value}, v.PinAlong P → Read v P w →
    w.PinAlong S → v.PinAlong (P ++ S)
  | [], _, _, _, _, hr, hS => by
      cases Read.det hr (.base rfl rfl)
      exact hS
  | _ :: _, _, _, _, hpa, hr, hS => by
      obtain ⟨c, hc, hP⟩ := Value.pinAlong_cons.mp hpa
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      rw [Value.pinChildAt_childAt hc] at hc₁
      cases hc₁
      exact Value.pinAlong_cons.mpr ⟨c, hc, pinAlong_append hP hr₁ hS⟩

/-- A path that is not a pin path leaves the pin children at a first node. -/
theorem not_pinAlong_split : ∀ {P : PathElems} {v m : Value}, ¬ v.PinAlong P → Read v P m →
    ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u d : Value), P = P₁ ++ e :: P₂ ∧
      v.PinAlong P₁ ∧ Read v P₁ u ∧ u.childAt e = some d ∧ u.pinChildAt e = none ∧ Read d P₂ m
  | [], _, _, hn, _ => absurd trivial hn
  | e :: P, v, m, hn, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      cases hpc : v.pinChildAt e with
      | none => exact ⟨[], e, P, v, c, rfl, trivial, .base rfl rfl, hc, hpc, hrc⟩
      | some c' =>
          have hcc : c' = c := by
            have := Value.pinChildAt_childAt hpc
            rw [hc] at this
            exact (Option.some.inj this).symm
          subst hcc
          have hn' : ¬ c'.PinAlong P := fun h => hn (Value.pinAlong_cons.mpr ⟨c', hpc, h⟩)
          obtain ⟨P₁, e₁, P₂, u, d, rfl, hp₁, hr₁, hud, hnp, hrd⟩ := not_pinAlong_split hn' hrc
          exact ⟨e :: P₁, e₁, P₂, u, d, rfl, Value.pinAlong_cons.mpr ⟨c', hpc, hp₁⟩,
            Read.cons_iff.mpr ⟨c', hc, hr₁⟩, hud, hnp, hrd⟩

/-- **The non-pin children**: a forget blocker or a reserved loan without a current, a variable
    payload, the content of a pinned or of a cyclic mutable borrow. -/
theorem nonPin_cases {u d : Value} {e : PathElem} (hc : u.childAt e = some d)
    (hn : u.pinChildAt e = none) :
    (u.IsForgetBlocker ∨ ∃ r, u.resLoanFlag = some (r, false)) ∨ (∃ name, u = .var name d) ∨
      (∃ ℓ α₀ β τ_p_0 τ_p τ_c, u = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c d ∧ e = .deref) ∨
      (∃ ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c,
        u = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c d ∧ e = .cycle) := by
  cases u with
  | var name v =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inl ⟨name, rfl⟩)
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inl ⟨ℓ, α₀, β, τ_p_0, τ_p, τ_c, rfl, rfl⟩))
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inr ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, rfl, rfl⟩))
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan | cyclicResLoan => exact .inl (.inl trivial)
  | bot o τ =>
      cases o with
      | none => simp [Value.childAt] at hc
      | some v => exact .inl (.inl trivial)
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.childAt] at hc
      | some v => exact .inl (.inl trivial)
  | resLoan res ℓ =>
      cases res with
      | false => exact .inl (.inr ⟨ℓ, rfl⟩)
      | true =>
          cases e with
          | loan => simp [Value.pinChildAt] at hn
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | tuple | variants | adt =>
      cases e with
      | field i =>
          simp only [Value.pinChildAt] at hn
          simp [Value.childAt, hn] at hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow | box =>
      cases e with
      | deref => simp [Value.pinChildAt] at hn
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan | shrLoan | activatedResBorrow | activatedResLoan =>
      cases e with
      | loan => simp [Value.pinChildAt] at hn
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse =>
      cases e with
      | ifThenElse => simp [Value.pinChildAt] at hn
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      simp [Value.childAt] at hc

/-- The child of a forget blocker (or of a reserved loan without a current) is its content (a
    copy of the private `Value.forgetContext_child`). -/
theorem forgetContext_child {u c : Value} {e : PathElem} (hc : u.childAt e = some c)
    (hb : u.IsForgetBlocker ∨ ∃ r, u.resLoanFlag = some (r, false)) :
    (∃ α₀ α τ_f τs, u = .virtualMutLoan α₀ α c τ_f τs) ∨
      (∃ ℓ α₀ α τ_p vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) ∨
      (∃ τ, u = .bot (some c) τ) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)) ∨
      (∃ α τ₀ τ, u = .deadShrBorrow α τ₀ τ (some c)) := by
  cases u with
  | virtualMutLoan α₀ α v τ_f τs =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl ⟨_, _, _, _, rfl⟩
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases res with
      | true => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | false =>
          cases e with
          | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))
  | bot o τ =>
      cases o with
      | none => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | some v =>
          cases e with
          | deref | loan | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
      cases o with
      | none => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))
          | deref | loan | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb
      | some v =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩))))
          | deref | loan | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | _ => simp [Value.IsForgetBlocker, Value.resLoanFlag] at hb

/-- A hidden unprotected lifetime is not frozen in `Γ^Ω`. -/
theorem not_frozen {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {α₀ : Lifetime}
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) : α₀ ∉ (Env.hctx Γ Ω).frozen := by
  rw [Env.hctx_frozen]
  intro hf
  rcases Finset.mem_union.mp hf with hf | hf
  · have hm : α₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hα).1,
        BC.LftCtx.live_sub_lifetimes _ α₀ (Γ.frozenLive hf)⟩
    rw [hhw.2.1] at hm
    exact Finset.notMem_empty α₀ hm
  · exact (Finset.mem_sdiff.mp hα).2 (Env.frz_subset_prot Γ Ω hf)

/-- **(FB) a mutable borrow below a forget blocker** (or a reserved loan without a current) of a
    binding of a walk state is typed in the context killed at its view (the content of the blocker
    is forgettable by its local well-formedness; `Forgettable.killStep_or_pinnedAnchored`; the
    variable-payload escape is frozen, the pinned anchored escape G-7 is refuted by
    `Env.PmbAnchorsHidden`, m616C C2). -/
theorem fb_killView_any {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {pos : Nat} {b : BC.Binder} {v' : Value}
    (hget : Ω.bindings[pos]? = some (b, v')) {Q : PathElems} {e : PathElem} {R : PathElems}
    {u c : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hu : Read v' Q u) (huc : u.childAt e = some c)
    (hb : u.IsForgetBlocker ∨ ∃ r, u.resLoanFlag = some (r, false))
    (hR : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      ∃ a, α = some a ∧ a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w' τ_p := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (b, v') ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup pos = some v' := by simp [Env.lookup, hget]
  have hwfv : v'.WellFormed D Δ (Env.hctx Γ Ω) ∅ false := hwf.bindingsWf _ hmem
  have hlv : ∀ η ∈ v'.hidden, η ∈ (Env.hctx Γ Ω).live := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl)).hidden_subset η hη))
  have hcv : v'.AnchorsContained (Env.hctx Γ Ω) := hinv.anchorsContained b v' hmem
  have hacl : v'.AnchorClosed (Env.hctx Γ Ω) := Env.anchorClosed_of_mem hmem
  have hval : v'.AllValidLifetimes (Env.hctx Γ Ω) :=
    hwf.allLive_read_hctx (EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl))
  have hforget : ∀ {Qc : PathElems} {c : Value}, Read v' Qc c →
      (∃ Α inside, Forgettable D Δ (Env.hctx Γ Ω) Α inside c) →
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w' τ_p := by
    intro Qc c hQ hf hR'
    rcases Forgettable.killStep_or_pinnedAnchored hD hwfv hlv hacl hcv hQ (.inl hf) hR' with
      hk | ⟨Q', e', R', y, d, -, hy, hyd, hdR, ⟨name, rfl⟩ | hpin⟩
    · exact hk
    · obtain ⟨Α'', hwfy⟩ := hwfv.read hy hD
      obtain ⟨τ, -, -, -, hfz, -⟩ := hwfy
      have hfz' := Value.Frozen.read hfz hdR
      rcases hα with hα | ⟨a, rfl, ha⟩
      · exact absurd hfz'.1 (not_frozen hinv.hiddenWf hα)
      · exact absurd hfz'.2.1 (not_frozen hinv.hiddenWf ha)
    · exact absurd hpin ((Env.pmbAnchorsHidden_iff.mp hpmb b v' hmem).not_pinnedAnchoredAt hval)
  obtain ⟨Α', hwfu⟩ := hwfv.read hu hD
  have hQc : Read v' (Q ++ [e]) c := hu.append (Read.cons_iff.mpr ⟨c, huc, .base rfl rfl⟩)
  rcases forgetContext_child huc hb with ⟨_, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact hforget hQc ⟨_, _, hwfu.2.2.2.2.1⟩ hR
  · exact hforget hQc ⟨_, _, (hwfu.2.2.2.2.2.2.2.1 rfl).2.2⟩ hR
  · exact hforget hQc ⟨_, _, hwfu.2.2.2.2.1⟩ hR
  · exact hforget hQc ⟨_, _, hwfu.1⟩ hR
  · obtain ⟨-, -, -, -, -, -, -, hfc, -⟩ := hwfu
    exact hforget hQc ⟨_, _, hfc⟩ hR
  · obtain ⟨-, -, -, -, hfc, -⟩ := hwfu
    exact hforget hQc ⟨_, _, hfc⟩ hR

theorem fb_killView {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {pos : Nat} {b : BC.Binder} {v' : Value}
    (hget : Ω.bindings[pos]? = some (b, v')) {Q : PathElems} {e : PathElem} {R : PathElems}
    {u c : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hu : Read v' Q u) (huc : u.childAt e = some c)
    (hb : u.IsForgetBlocker ∨ ∃ r, u.resLoanFlag = some (r, false))
    (hR : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w' τ_p :=
  fb_killView_any hinv hpmb hget hu huc hb hR (.inl hα)

/-- A mutable borrow below a variable payload of a binding has a frozen initial lifetime. -/
theorem var_frozen {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    {pos : Nat} {b : BC.Binder} {v' : Value} (hget : Ω.bindings[pos]? = some (b, v'))
    {Q R : PathElems} {name : String} {d : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value} (hu : Read v' Q (.var name d))
    (hR : Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) : α₀ ∈ (Env.hctx Γ Ω).frozen := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (b, v') ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨Α'', hwfy⟩ := (hwf.bindingsWf _ hmem).read hu hD
  obtain ⟨τ, -, -, -, hfz, -⟩ := hwfy
  exact (Value.Frozen.read hfz hR).1

theorem var_frozen_view {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    {pos : Nat} {b : BC.Binder} {v' : Value} (hget : Ω.bindings[pos]? = some (b, v'))
    {Q R : PathElems} {name : String} {d : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w' : Value} (hu : Read v' Q (.var name d))
    (hR : Read d R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')) : a ∈ (Env.hctx Γ Ω).frozen := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (b, v') ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨Α'', hwfy⟩ := (hwf.bindingsWf _ hmem).read hu hD
  obtain ⟨τ, -, -, -, hfz, -⟩ := hwfy
  exact (Value.Frozen.read hfz hR).2.1

/-- A component survives replacing the content, which keeps the node's BC view. -/
theorem Comp.set_self {F c c' : Value} {e : PathElem} {κ : BC.Ty} (hpc : F.pinChildAt e = some c)
    (h : Comp D F e κ) :
    Comp D (F.setChildTuD e c') e κ ∧ (F.setChildTuD e c').pinChildAt e = some c' ∧
      (F.setChildTuD e c').visibleChildAt e = none ∧ (F.setChildTuD e c').toBC = F.toBC ∧
      ∀ ℓ α₀ α τ_p_0 τ_p w, F.setChildTuD e c' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
  rcases h with ⟨hs, rfl⟩ | ⟨T, n, αs, θ, τs, vs, ηs, ζ, φ, k, T_d, rfl, rfl, hT, hk', rfl⟩
  · cases F with
    | activatedResBorrow α τ_p β τ_f u =>
        refine ⟨.inl ⟨hs, rfl⟩, rfl, rfl, by simp [Value.setChildTuD, Value.toBC],
          fun _ _ _ _ _ _ h => by simp [Value.setChildTuD] at h⟩
    | activatedResLoan α τ_p τ_c β τ_f u =>
        refine ⟨.inl ⟨hs, rfl⟩, rfl, rfl, by simp [Value.setChildTuD, Value.toBC],
          fun _ _ _ _ _ _ h => by simp [Value.setChildTuD] at h⟩
    | _ => simp [Value.actStored] at hs
  · have hk : k < vs.length := by
      simp only [Value.pinChildAt] at hpc
      exact (List.getElem?_eq_some_iff.mp hpc).1
    refine ⟨.inr ⟨T, n, αs, θ, τs, vs.set k c', ηs, ζ, φ, k, T_d, rfl, rfl, hT, hk', rfl⟩,
      by simp [Value.setChildTuD, Value.pinChildAt, hk], by simp [Value.setChildTuD, Value.visibleChildAt],
      Value.toBC_adtFolded_m605B, fun _ _ _ _ _ _ h => by simp [Value.setChildTuD] at h⟩

/-- **(R) at the end of RC-W** (round m615A): after the run at the container `X` (at a VISIBLE
    position `Q`, opaque child `e`, a dead-good node at a prefix of `Q`), every subject at a pin
    path of the realized content (`α₀` hidden-unprotected, off the folds hiding its chain) passes
    (R): E1–E4 (`M614I.ec_R`) with the cover pushed down the pin path
    (`Value.deadGood_pinAlong_m256A`). -/
theorem subj_end {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    {i : Nat} {x : String} {root out X c c' n : Value}
    {Q Q₀ R₀ S₁ : PathElems} {e : PathElem} {κ : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrX : Read root Q X) (hvQ : root.VisibleAlong Q) (hpc : X.pinChildAt e = some c)
    (hcomp : Comp D X e κ) (hpaQ : root.PinAlong (Q ++ [e]))
    (hwc : Write root (Q ++ [e]) c' out) (hto' : c'.toBC = κ) (hsat : Sat D c')
    (h0 : Carry0 D Δ Γ Ω (Ω.update i out))
    (hQ₀ : Q = Q₀ ++ R₀) (hrn : Read root Q₀ n)
    (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hpin : c'.PinAlong S₁) (hdS : Read c' S₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hα' : α₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ (Ω.update i out))
    (hex : ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, Q ++ e :: S₁⟩ α₀) :
    HasType D Δ (Env.hctx Γ (Ω.update i out)) ∅ w' τ_p := by
  obtain ⟨-, hinv', -, hh, ha, -, -, -, -, -⟩ := h0
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hwf' : Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
    simpa only [Env.consAnonList_nil] using hinv'.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := bindings_update_self hget
  have hl' : (Ω.update i out).lookup i = some out := by simp [Env.lookup, hget']
  have hmem' : (BC.Binder.named x, out) ∈ (Ω.update i out).bindings := List.mem_of_getElem? hget'
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) fun q => by rw [ha]
  have hcX : X.childAt e = some c := Value.pinChildAt_childAt hpc
  obtain ⟨hcomp', hpc', -, htoX, -⟩ := Comp.set_self (c' := c') hpc hcomp
  have hwQ : Write root Q (X.setChildTuD e c') out := lift_child hrX hcX hwc
  have hcc' : (X.setChildTuD e c').childAt e = some c' := Value.pinChildAt_childAt hpc'
  have hrM : Read out (Q ++ e :: S₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') :=
    hwQ.readback.append (Read.cons_iff.mpr ⟨c', hcc', hdS⟩)
  have hwfOut := hwf'.bindingsWf _ hmem'
  obtain ⟨Α₁, hwfM⟩ := hwfOut.read hrM hD
  have hle : BC.LftLe (Env.hctx Γ Ω) α (some α₀) := by
    rw [← hK]
    exact hwfM.1
  have hpaOut : out.PinAlong (Q ++ e :: S₁) := by
    have := pinAlong_append (Write.pinAlong hwc hpaQ) hwc.readback hpin
    simpa using this
  subst hQ₀
  obtain ⟨v₁, n', hr₁, hw₁, hw₀⟩ := Write.split hwQ
  have hv₁ := Read.det hr₁ hrn
  subst v₁
  obtain ⟨n₀, hrn₀, hrX₀⟩ := Read.split hrX
  have hn₀ := Read.det hrn₀ hrn
  subst n₀
  have hton : n'.toBC = n.toBC := Write.toBC_congr hw₁ hrX₀ htoX
  have hrn' : Read out Q₀ n' := hw₀.readback
  have hrM' : Read out (Q₀ ++ (R₀ ++ e :: S₁)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    simpa using hrM
  have hrMn : Read n' (R₀ ++ e :: S₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') := by
    obtain ⟨m, hm, hmr⟩ := Read.split hrM'
    cases Read.det hm hrn'
    exact hmr
  have hpaOut' : out.PinAlong (Q₀ ++ (R₀ ++ e :: S₁)) := by simpa using hpaOut
  have hpaN : n'.PinAlong (R₀ ++ e :: S₁) := Value.PinAlong.append_left hpaOut' hrn'
  obtain ⟨Α₂, hwfn⟩ := hwfOut.read hrn' hD
  have hbot : PathElem.bot ∉ Q₀ := (Value.PinAlong.prefix hpaOut').bot_not_mem
  have hahn : n'.AnchorsHidden :=
    Read.anchorsHidden hrn' hbot (hinv'.hiddenWf.2.2.2 _ _ hmem')
  have hhln : n'.HiddenLive (Env.hctx Γ (Ω.update i out)) := fun η hη =>
    (Env.hctx_live_mem_iff Γ (Ω.update i out) η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q₀⟩) hl' hrn').hidden_subset η hη))
  have hdg' : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ (Ω.update i out)) n'.toBC := by
    rw [hK, hton]
    exact hdg
  have hg := Value.deadGood_pinAlong_m256A hD hpaN hrMn hwfn hahn hhln hdg'
  have hvQ' : out.VisibleAlong (Q₀ ++ R₀) :=
    (Write.visibleAlong_iff hwQ _ (fun e S h => by
      have := congrArg List.length h
      simp at this)).mpr hvQ
  have hR := ec_R hinv'.hiddenWf hget' hwQ.readback hvQ' hpc' hcomp' hto' hsat hpin hdS hα'
    hex (by rw [hK]; exact hle) hg
  exact hR

/-- **The pre-wrap FKS at the end of RC-W** (round m615A): after the run at the container `X`
    (at a VISIBLE position `Q` of the current-frame binding `i`, its opaque child `e`), every mutable
    borrow of the state has its pre-wrap FKS forms: outside the container's content, as before (the
    content's BC view is kept above); inside it, at a pin path by (R) (E1–E4 and the cover's dead-good
    node pushed down the pin path); below a forget blocker or a reserved loan without a current by its
    `Forgettable` premise (`M614I.fb_killView`); below a variable payload vacuously (frozen); below a
    pinned or a cyclic mutable borrow as before (its content is the source's, exactly:
    `Subtype.pmbExactOrigins`, `Subtype.cyclicLinks`; borrow uniqueness pins the source borrow, which
    the positional origin keeps, never re-derived: its source path is not weakly pinnable). -/
theorem fks_end {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) {i : Nat} {x : String} {root out X c c' n : Value}
    {Q Q₀ R₀ : PathElems} {e : PathElem} {κ : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hrX : Read root Q X) (hvQ : root.VisibleAlong Q) (hpc : X.pinChildAt e = some c)
    (hcomp : Comp D X e κ) (hpaQ : root.PinAlong (Q ++ [e]))
    (hwc : Write root (Q ++ [e]) c' out) (hto' : c'.toBC = κ) (hsat : Sat D c')
    (h0 : Carry0 D Δ Γ Ω (Ω.update i out)) (hmc : MbChain root out)
    (hpmb' : Env.PmbAnchorsHidden Γ (Ω.update i out))
    (hQ₀ : Q = Q₀ ++ R₀) (hrn : Read root Q₀ n)
    (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC) :
    Env.FrozenKillStepsPreWrap D Δ Γ (Ω.update i out) := by
  obtain ⟨hReorg, hinv', htoBC, hh, ha, hvar, hpre, hof, hpm, hφ⟩ := h0
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hwf' : Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
    simpa only [Env.consAnonList_nil] using hinv'.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := bindings_update_self hget
  have hl' : (Ω.update i out).lookup i = some out := by simp [Env.lookup, hget']
  have hmem' : (BC.Binder.named x, out) ∈ (Ω.update i out).bindings := List.mem_of_getElem? hget'
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) fun q => by rw [ha]
  have hcX : X.childAt e = some c := Value.pinChildAt_childAt hpc
  obtain ⟨hcomp', hpc', -, htoX, hnmb⟩ := Comp.set_self (c' := c') hpc hcomp
  have hwQ : Write root Q (X.setChildTuD e c') out := lift_child hrX hcX hwc
  have hwE : EnvWrite Ω ⟨i, Q⟩ (X.setChildTuD e c') (Ω.update i out) := .base hl hwQ rfl
  have hwE2 : EnvWrite Ω ⟨i, Q ++ [e]⟩ c' (Ω.update i out) := .base hl hwc rfl
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hwE hh ha
  /- a borrow off the write -/
  have hdisj : ∀ {p : Path} {nv : Value}, EnvWrite Ω p nv (Ω.update i out) →
      ∀ {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
        {w' : Value}, Path.Disjoint p q → EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      ¬ (Ω.update i out).VisiblePath q →
      (α₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ (Ω.update i out) ∨
        ((Ω.update i out).OutsideCurFrame q ∧ α₀ ∉ Γ.frozen ∪ (Ω.update i out).hidden.toFinset)) →
      ¬ (Ω.update i out).InsideFoldedHidingChain q α₀ →
      (α = none → HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w' τ_p) := by
    intro p nv hw q ℓ α₀ α τ_p_0 τ_p w' hd hrE hnv hc hex
    have hq : ∀ (e : PathElem) (S : PathElems), q ≠ p ++ (e :: S) :=
      fun e S hq => hd.1 (by subst hq; exact ⟨rfl, List.prefix_append _ _⟩)
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    exact hfks q ℓ α₀ α τ_p_0 τ_p w' ⟨hrE, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
  rintro q ℓ α₀ α τ_p_0 τ_p w' ⟨hx, hnv, hc, hex⟩
  rw [hK]
  rcases EnvWrite.read_cases hwE hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
  · exact hdisj hwE hd hrE hnv hc hex
  · cases S with
    | nil => exact absurd (Read.det hS (.base rfl rfl)).symm (hnmb _ _ _ _ _ _)
    | cons e₁ S₁ =>
    obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hS
    by_cases he : e₁ = e
    · subst e₁
      rw [Value.childAt_setChildTuD_self hcX] at hd
      cases hd
      have hα' : α₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ (Ω.update i out) := by
        rcases hc with h | ⟨hout, -⟩
        · exact h
        · exfalso
          unfold Env.OutsideCurFrame at hout
          rw [hlen] at hout
          exact absurd hcur (Nat.not_lt.mpr hout)
      have hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω := by rwa [hh, hP'] at hα'
      have hcc' : (X.setChildTuD e c').childAt e = some c' := Value.pinChildAt_childAt hpc'
      have hrM : Read out (Q ++ e :: S₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') :=
        hwQ.readback.append (Read.cons_iff.mpr ⟨c', hcc', hdS⟩)
      have hwfOut := hwf'.bindingsWf _ hmem'
      obtain ⟨Α₁, hwfM⟩ := hwfOut.read hrM hD
      have hle : BC.LftLe (Env.hctx Γ Ω) α (some α₀) := by
        rw [← hK]
        exact hwfM.1
      /- a fold of the target on the borrow's path hiding a lifetime of its chain makes it exempt -/
      have hifhc : ∀ a, (a = α₀ ∨ a ∈ Env.chain Ω α₀) →
          out.InsideFoldedHidingAlong (Q ++ e :: S₁) a → False := by
        rintro a ha ⟨Qa, ea, Sa, Ta, na, αa, τsa, υa, ηa, ζa, φa, hPa, hra, hηa⟩
        refine hex ⟨⟨i, Qa⟩, ea, Sa, Ta, na, αa, τsa, υa, ηa, ζa, φa, rfl, hPa, .base hl' hra, ?_⟩
        rcases ha with rfl | ha
        · exact .inl hηa
        · exact .inr ⟨a, hηa, by rw [← hch α₀]; exact ha⟩
      /- below a forget blocker of the target -/
      have hfb : out.ForgetBlockedAlong (Q ++ e :: S₁) →
          (α = none → HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p) ∧
            (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w' τ_p) := by
        rintro ⟨Qf, ef, Rf, uf, hPf, huf, hbf⟩
        rw [hPf] at hrM
        obtain ⟨uf', huf', hrest⟩ := Read.split hrM
        cases Read.det huf' huf
        obtain ⟨cf, hcf, hRf⟩ := Read.cons_iff.mp hrest
        have h := fb_killView hinv' hpmb' hget' huf hcf (.inl hbf) hRf hα'
        rw [hK] at h
        exact forms_of_killView hle h
      /- below a pinned or a cyclic mutable borrow: the source's borrow, kept -/
      have hfrozen : ∀ Ps : PathElems, Read root Ps (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
          ¬ root.PinW (fun η => η = α₀ ∨ η ∈ Env.chain Ω α₀) Ps → ¬ Ω.VisiblePath ⟨i, Ps⟩ →
          (α = none → HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p) ∧
            (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w' τ_p) := by
        intro Ps hPs hnpw hinvis
        rcases (hmc.1 (fun η => η = α₀ ∨ η ∈ Env.chain Ω α₀)).1 (Q ++ e :: S₁)
            ⟨ℓ, α₀, α, τ_p_0, τ_p, w'.toBC⟩ w' hrM rfl with
          ⟨P, w, hr, hw, hH, -, -⟩ | ⟨P, α', τ', w₀, hr, hpw, -⟩ | hF | ⟨a, ha, hhid⟩
        · have hP : (⟨i, P⟩ : Path) = ⟨i, Ps⟩ :=
            (hwf.borrowUnique (EnvRead.base hl hPs) (EnvRead.base hl hr) rfl rfl)
          have hPP : P = Ps := congrArg Path.projs hP
          subst hPP
          have hex₀ : ¬ Ω.InsideFoldedHidingChain ⟨i, P⟩ α₀ := by
            intro hi
            obtain ⟨b, v, hb, Qf, ef, Sf, T, nn, αs, τs, υs, ηs, ζ, φ, hPf, hrf, hη⟩ :=
              Env.insideFoldedHidingChain_iff_value.mp hi
            have hb' : Ω.bindings[i]? = some (b, v) := hb
            rw [hget] at hb'
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
            rcases hη with hη | ⟨η, hη, hηc⟩
            · exact hifhc α₀ (.inl rfl) (hH α₀ ⟨Qf, ef, Sf, T, nn, αs, τs, υs, ηs, ζ, φ, hPf, hrf, hη⟩)
            · exact hifhc η (.inr hηc) (hH η ⟨Qf, ef, Sf, T, nn, αs, τs, υs, ηs, ζ, φ, hPf, hrf, hη⟩)
          obtain ⟨hl₀, hkl⟩ := hfks ⟨i, P⟩ ℓ α₀ α τ_p_0 τ_p w ⟨EnvRead.base hl hr, hinvis, .inl hα, hex₀⟩
          have hw' : w.toBC = w'.toBC := hw
          refine ⟨fun h0 => ?_, fun h0 => ?_⟩
          · have ht := hl₀ h0
            unfold HasType at ht ⊢
            rw [← hw']
            exact ht
          · have ht := hkl h0
            unfold HasType at ht ⊢
            rw [← hw']
            exact ht
        · have hP : (⟨i, P⟩ : Path) = ⟨i, Ps⟩ :=
            (hwf.borrowUnique (EnvRead.base hl hPs) (EnvRead.base hl hr) rfl rfl)
          have hPP : P = Ps := congrArg Path.projs hP
          subst hPP
          exact absurd hpw hnpw
        · exact hfb hF
        · exact (hifhc a ha hhid).elim
      by_cases hpin : c'.PinAlong S₁
      · have hR := subj_end hinv hget hrX hvQ hpc hcomp hpaQ hwc hto' hsat
          ⟨hReorg, hinv', htoBC, hh, ha, hvar, hpre, hof, hpm, hφ⟩ hQ₀ hrn hdg hpin hdS hα' hex
        rw [hK] at hR
        exact forms_of_full hR
      · obtain ⟨P₁, e₂, P₂, u, d, rfl, -, hu, hud, hnp, hdP⟩ := not_pinAlong_split hpin hdS
        have hu' : Read out (Q ++ e :: P₁) u :=
          hwQ.readback.append (Read.cons_iff.mpr ⟨c', hcc', hu⟩)
        rcases nonPin_cases hud hnp with hb | ⟨name, rfl⟩ |
            ⟨ℓp, αp, βp, a1, a2, a3, rfl, rfl⟩ | ⟨ℓc, Αc, αc, a1, a2, a3, a4, rfl, rfl⟩
        · have h := fb_killView hinv' hpmb' hget' hu' hud hb hdP hα'
          rw [hK] at h
          exact forms_of_killView hle h
        · exact absurd (var_frozen hinv' hget' hu' hdP) (not_frozen hinv'.hiddenWf hα')
        · obtain ⟨Q₀', β₀, β'_c, σ_p, σ_c, w_c, hr₀, -, rfl⟩ := hmc.2.1.read hu'
          refine hfrozen (Q₀' ++ .deref :: P₂)
            (hr₀.append (Read.cons_iff.mpr ⟨w_c, rfl, hdP⟩)) (fun hpw => ?_) ?_
          · exact hpw Q₀' .deref P₂ _ rfl hr₀
              (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])
          · rintro ⟨x', v', hv', hvis⟩
            have hv'' : Ω.bindings[i]? = some (.named x', v') := hv'
            rw [hget] at hv''
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv'')
            exact RC608.not_visible_of_opaque hr₀ rfl hvis
        · obtain ⟨Q₀', β, σ_p_0, σ_p, σ_c_0, σ_c, hr₀⟩ := hmc.2.2.1 hu'
          refine hfrozen (Q₀' ++ .cycle :: P₂)
            (hr₀.append (Read.cons_iff.mpr ⟨d, rfl, hdP⟩)) (fun hpw => ?_) ?_
          · exact hpw Q₀' .cycle P₂ _ rfl hr₀
              (by simp [Value.PinBlocksW, Value.PinBlocks, Value.resLoanId])
          · rintro ⟨x', v', hv', hvis⟩
            have hv'' : Ω.bindings[i]? = some (.named x', v') := hv'
            rw [hget] at hv''
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv'')
            exact RC608.not_visible_of_opaque hr₀ rfl hvis
    · rcases EnvWrite.read_cases hwE2 hx with ⟨hd2, hrE2⟩ | ⟨S', hS', -⟩ | ⟨S', hπ', hne', -⟩
      · exact hdisj hwE2 hd2 hrE2 hnv hc hex
      · exfalso
        have h1 : Q ++ e₁ :: S₁ = (Q ++ [e]) ++ S' := congrArg Path.projs hS'
        simp only [List.append_assoc, List.singleton_append] at h1
        exact he (List.cons.inj (List.append_cancel_left h1)).1
      · exfalso
        have h1 : (Q ++ [e]).length = (Q ++ e₁ :: S₁ ++ S').length :=
          congrArg (fun π : Path => π.projs.length) hπ'
        rw [List.length_append, List.length_append, List.length_append, List.length_cons,
          List.length_cons, List.length_nil] at h1
        have := List.length_pos_iff.mpr hne'
        omega
  · obtain ⟨w, rfl, hto''⟩ := Env.contentAbove_toBC (EnvRead.base hl hrX) htoX hπ hne hold hwo
    have hq := Path.not_below_of_prefix_pwc hπ
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hwE q hq).mpr hv)
    have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hwE q hq).mpr hb) hi)
    obtain ⟨hl₀, hkl⟩ :=
      hfks q ℓ α₀ α τ_p_0 τ_p w ⟨hold, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have ht := hl₀ h0
      unfold HasType at ht ⊢
      rw [hto'']
      exact ht
    · have ht := hkl h0
      unfold HasType at ht ⊢
      rw [hto'']
      exact ht

/-! ### RC-W: one walk step (round m615A) -/

/-- **The container of an opaque pin child at a pin path of a walk-state binding**: the activated
    node's content, or a field of a headed UNANCHORED fold (`Read.adt_anchor_none`, well-formedness). -/
theorem cont_of_opaque {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    {i : Nat} {x : String} {root X c : Value} {Q : PathElems} {e : PathElem}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hrX : Read root Q X)
    (hpa : root.PinAlong Q) (hpc : X.pinChildAt e = some c) (hnv : X.visibleChildAt e = none) :
    ∃ κ, RC608.Cont D root Q e c κ ∧ Comp D X e κ := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  rcases RC608.opaque_cases hpc hnv (fun T n τs vs V he => by
      subst he
      exact ((hwf.bindingsWf _ (List.mem_of_getElem? hget)).read_at hrX
        hwf.declsWf).variants_lt_length_ksb) with ⟨τ, hs, rfl, hc⟩ |
    ⟨T, n, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl, hkd⟩
  · exact ⟨τ, .inl ⟨X, hrX, hs, rfl, hc⟩, .inl ⟨hs, rfl⟩⟩
  · have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hζ : ζ = none := Read.adt_anchor_none hinv.hiddenWf (p := (.named x, root)) hmem hrX
      hpa.bot_not_mem
    subst hζ
    have hwfF := Value.WellFormed.read_at_spine hrX (hwf.bindingsWf _ hmem)
      (Value.PinAlong.foldedSpine _ hpa)
    obtain ⟨T_d, hT, hcons, -, -, -, -, -, hflen, -, -, -, -⟩ := hwfF
    obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hdr = some (αs, θ) := by
      cases hdr with
      | none => exact absurd (hcons.mpr rfl) (by simp)
      | some h => exact ⟨h.1, h.2, rfl⟩
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hflen
    obtain ⟨hkv, -⟩ := List.getElem?_eq_some_iff.mp hkd
    have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hflen ▸ hkv
    exact ⟨_, .inr ⟨T, n, αs, θ, τs, vs, ηs, φ, k, T_d, hrX, rfl, hkd, hT, hk', rfl⟩,
      .inr ⟨T, n, αs, θ, τs, vs, ηs, none, φ, k, T_d, rfl, rfl, hT, hk', rfl⟩⟩

/-- **RC-W, one walk step** (round m615A): at a walk state (`SimInvariantCore`, the pre-wrap FKS,
    `Env.PmbAnchorsHidden`), at the opaque child `e` of a node `X` at a VISIBLE position `Q` of a
    current-frame binding along a pin path, under a dead-good node at a prefix of `Q` (the trigger
    cover's G_vis), the run of RC-W (`M614I.run_all`) gives a state reached by a LEGAL walk move
    (`Env.PostWalkCarry`: the FKS-free carry of the composite and the pre-wrap FKS at its end,
    `M614I.fks_end`), keeping `Env.PmbAnchorsHidden`, whose new content of `X` at `e` is EXACT and
    SATURATED. -/
theorem rcw_step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (hpmb : Env.PmbAnchorsHidden Γ Ω) {i : Nat}
    {x : String} {root X c : Value} {Q : PathElems} {e : PathElem}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hrX : Read root Q X) (hvQ : root.VisibleAlong Q) (hpc : X.pinChildAt e = some c)
    (hnv : X.visibleChildAt e = none) (hpaQ : root.PinAlong (Q ++ [e])) {Q₀ R₀ : PathElems}
    {n : Value} (hQ₀ : Q = Q₀ ++ R₀) (hrn : Read root Q₀ n)
    (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC) :
    ∃ out c' κ, Write root (Q ++ [e]) c' out ∧ Comp D X e κ ∧ c'.toBC = κ ∧ Sat D c' ∧
      Env.PostWalkCarry D Δ Γ Ω (Ω.update i out) ∧ Env.PmbAnchorsHidden Γ (Ω.update i out) ∧
      Carry0 D Δ Γ Ω (Ω.update i out) ∧ MbChain root out := by
  obtain ⟨κ, hcont, hcomp⟩ := cont_of_opaque hinv hget hrX (Value.PinAlong.prefix hpaQ) hpc hnv
  obtain ⟨c', out, hw, hto, hsat, h0, hmc⟩ :=
    run_all (D := D) Δ Γ _ _ (c := c) (κ := κ) rfl rfl hinv hcur hget hpaQ hcont
  have hpmb' : Env.PmbAnchorsHidden Γ (Ω.update i out) := h0.2.2.2.2.2.2.2.2.1 hpmb
  exact ⟨out, c', κ, hw, hcomp, hto, hsat,
    h0.toCarry (fks_end hinv hfks hget hcur hrX hvQ hpc hcomp hpaQ hw hto hsat h0 hmc hpmb' hQ₀ hrn
      hdg), hpmb', h0, hmc⟩

/-- **RC-W at a covered failing subject of the trigger cover** (round m615A): at a walk state, a
    current-frame subject of the trigger cover (`Env.TrigSubj_m466B`: pin path, pinnable for its
    chain, `α₀` hidden-unprotected) that fails (R), off the folds hiding its chain, covered by a
    dead-good node at a VISIBLE prefix of its path (G_vis of `Env.TrigCovAt_m466B`), lies below a
    first opaque node `X` at a visible position (it is not BC-visible: its view would be hidden yet
    named by the root's BC view, `M614I.trig_view_hidden`, `hidden_wf`); RC-W runs there
    (`M614I.rcw_step`), and every pin-path subject of `X`'s new content passes (R)
    (`M614I.subj_end`). -/
theorem rcw_at_trigger {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ a τ_p_0 τ_p w)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    {Q₀ R₀ : PathElems} {n : Value} (hW : π.projs = Q₀ ++ R₀) (hvQ₀ : root.VisibleAlong Q₀)
    (hrn : Read root Q₀ n) (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC) :
    ∃ (Q : PathElems) (e : PathElem) (P : PathElems) (X c : Value), π.projs = Q ++ e :: P ∧
      Read root Q X ∧ X.pinChildAt e = some c ∧ X.visibleChildAt e = none ∧ Read c P
        (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root.VisibleAlong Q ∧ root.PinAlong (Q ++ [e]) ∧
      (∃ R₀', Q = Q₀ ++ R₀') ∧
      ∃ out c' κ, Write root (Q ++ [e]) c' out ∧ Comp D X e κ ∧ c'.toBC = κ ∧ Sat D c' ∧
        Env.PostWalkCarry D Δ Γ Ω (Ω.update π.pos out) ∧
        Env.PmbAnchorsHidden Γ (Ω.update π.pos out) ∧ Carry0 D Δ Γ Ω (Ω.update π.pos out) ∧
        MbChain root out ∧
        ∀ (S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_p_0 σ_p : BC.Ty)
          (u : Value), c'.PinAlong S → Read c' S (.mutBorrow ℓ' β₀ β σ_p_0 σ_p u) →
          β₀ ∈ (Ω.update π.pos out).hidden.toFinset \ Env.prot Γ (Ω.update π.pos out) →
          ¬ (Ω.update π.pos out).InsideFoldedHidingChain ⟨π.pos, Q ++ e :: S⟩ β₀ →
          HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ_p := by
  obtain ⟨hcurN, hget, hr, hpa, -, hαh, hαp⟩ := hs
  have hcur : π.pos < Ω.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcurN
    omega
  have hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω :=
    Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hαh, hαp⟩
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  /- the subject's BC view is dead-good (the cover pushed down its pin path) -/
  have hpaW : root.PinAlong (Q₀ ++ R₀) := hW ▸ hpa
  have hrW : Read root (Q₀ ++ R₀) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := hW ▸ hr
  have hgM : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω)
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC := by
    obtain ⟨m, hm, hmr⟩ := Read.split hrW
    cases Read.det hm hrn
    obtain ⟨Α₂, hwfn⟩ := (hwf.bindingsWf _ hmem).read hrn hD
    exact Value.deadGood_pinAlong_m256A hD (Value.PinAlong.append_left hpaW hrn) hmr hwfn
      (Read.anchorsHidden hrn (Value.PinAlong.prefix hpaW).bot_not_mem
        (hinv.hiddenWf.2.2.2 _ _ hmem))
      (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
        (.inr ((EnvRead.base (π := ⟨π.pos, Q₀⟩) hl hrn).hidden_subset η hη))) hdg
  obtain ⟨Α₁, hwfM⟩ := (hwf.bindingsWf _ hmem).read hr hD
  have hvh := trig_view_hidden hinv.hiddenWf hα hwfM.1 hgM hnt
  have ha_hid : a ∈ Ω.hidden := by
    rcases hvh with rfl | hc
    · exact hαh
    · unfold Env.chain at hc
      exact List.mem_toFinset.mp (Finset.mem_filter.mp hc).1
  rcases RC608.frontier hr hpa with hvis | ⟨P₁, e, P₂, F, d, hP, hv₁, hrF, hpF, hnF, hrd, -⟩
  · /- BC-visible: its view is named by the root's BC view, which names no hidden lifetime -/
    exfalso
    have hm := Read.toBC_lifetimes_subset hr hvis (view_mem_toBC (ℓ := ℓ) (α₀ := α₀) (y := a)
      (τ_p_0 := τ_p_0) (τ_p := τ_p) (w := w))
    have : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha_hid, hm⟩
    rw [hinv.hiddenWf.2.2.1 x root hmem] at this
    simp at this
  · /- the G_vis node lies at a prefix of the first opaque node -/
    have hpre : ∃ R₀', P₁ = Q₀ ++ R₀' := by
      rcases List.append_eq_append_iff.mp (hW.symm.trans hP) with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
      · exact ⟨a', h1⟩
      · cases c' with
        | nil => exact ⟨[], by simpa using h1.symm⟩
        | cons e' c'' =>
            exfalso
            simp only [List.cons_append, List.cons.injEq] at h2
            obtain ⟨he, -⟩ := h2
            rw [h1, ← he] at hvQ₀
            have hvis' := (Read.visibleAlong_append hrF (e :: c'')).mp hvQ₀
            obtain ⟨d', hd', -⟩ := Value.visibleAlong_cons.mp hvis'.2
            rw [hnF] at hd'
            cases hd'
    obtain ⟨R₀', hR₀'⟩ := hpre
    have hpaQ : root.PinAlong (P₁ ++ [e]) := by
      rw [hP] at hpa
      exact Value.PinAlong.prefix (B := P₂) (by simpa using hpa)
    obtain ⟨out, c', κ, hw, hcomp, hto, hsat, hcarry, hpmb', h0, hmc⟩ :=
      rcw_step hinv hfks hpmb hget hcur hrF hv₁ hpF hnF hpaQ hR₀' hrn hdg
    refine ⟨P₁, e, P₂, F, d, hP, hrF, hpF, hnF, hrd, hv₁, hpaQ, ⟨R₀', hR₀'⟩, out, c', κ, hw, hcomp,
      hto, hsat, hcarry, hpmb', h0, hmc, fun S ℓ' β₀ β σ_p_0 σ_p u hpin hrS hβ hex => ?_⟩
    exact subj_end hinv hget hrF hv₁ hpF hcomp hpaQ hw hto hsat h0 hR₀' hrn hdg hpin hrS hβ hex

/-! ### The measure `B`: the failing subjects of the trigger cover (round m615A; m616C C1) -/

/-- Proof-only (round m615A): **the failing subjects** — the paths of the `Env.TrigSubj_m466B`
    subjects (current frame, pin path, pinnable for the chain, `α₀` hidden-unprotected) that fail
    (R). The walk measure of RC-W is its cardinality. -/
def FailSet (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Set Path :=
  {π | ∃ (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ a τ_p_0 τ_p w ∧ ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p}

/-- A path pinnable for `α₀`'s chain is off the folds hiding the chain. -/
theorem not_ifhc_of_pinnable {Ω : Env} {π : Path} {x : String} {root : Value} {α₀ : Lifetime}
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hpin : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs) :
    ¬ Ω.InsideFoldedHidingChain π α₀ := by
  rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
  obtain ⟨b, v, hb, hrv⟩ := EnvRead.iff_bindings.mp hr
  rw [hpos, hget] at hb
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  refine hpin π_f.projs e S _ hprojs hrv ?_
  rcases hη with hη | ⟨η, hη, hc⟩
  · exact ⟨α₀, by simpa [Value.ownHidden, Value.foldInfo] using hη, .inl rfl⟩
  · exact ⟨η, by simpa [Value.ownHidden, Value.foldInfo] using hη, .inr hc⟩

/-- **RC-W does not create a failing subject, and leaves none in the realized content**
    (round m615A): every failing subject of the target is a failing subject of the source at the
    same path, outside the realized content of `X`. So the failing subject the step was taken at
    (inside that content) is not one of the target, and the measure drops (`B ↓`). -/
theorem failSet_rcw {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root out X c c' : Value} {Q : PathElems} {e : PathElem} {κ : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hrX : Read root Q X)
    (hpc : X.pinChildAt e = some c) (hcomp : Comp D X e κ)
    (hwc : Write root (Q ++ [e]) c' out) (h0 : Carry0 D Δ Γ Ω (Ω.update i out))
    (hpass : ∀ (S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
      (σ_p_0 σ_p : BC.Ty) (u : Value), c'.PinAlong S → Read c' S (.mutBorrow ℓ' β₀ β σ_p_0 σ_p u) →
      β₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ (Ω.update i out) →
      ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, Q ++ e :: S⟩ β₀ →
      HasType D Δ (Env.hctx Γ (Ω.update i out)) ∅ u σ_p) :
    ∀ π ∈ FailSet D Δ Γ (Ω.update i out), π ∈ FailSet D Δ Γ Ω ∧
      ¬ (π.pos = i ∧ ∃ S, π.projs = Q ++ e :: S) := by
  obtain ⟨-, -, -, hh, ha, -, -, -, -, -⟩ := h0
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) fun q => by rw [ha]
  have hP' : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by rw [ha]
  have hch : ∀ a, Env.chain (Ω.update i out) a = Env.chain Ω a :=
    fun a => Env.chain_congr_perm (fun x => by rw [hh]) (fun q => by rw [ha]) a
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := bindings_update_self hget
  have hcX : X.childAt e = some c := Value.pinChildAt_childAt hpc
  obtain ⟨-, -, -, htoX, hnmb⟩ := Comp.set_self (c' := c') hpc hcomp
  have hwQ : Write root Q (X.setChildTuD e c') out := lift_child hrX hcX hwc
  have hrc : Read root (Q ++ [e]) c := hrX.append (Read.cons_iff.mpr ⟨c, hcX, .base rfl rfl⟩)
  rintro π ⟨x', root', ℓ, α₀, a, τ_p_0, τ_p, w, ⟨hcurN, hb', hr', hpa', hpin', hαh, hαp⟩, hnt⟩
  rw [hK] at hnt
  have hαh₀ : α₀ ∈ Ω.hidden := by rwa [hh] at hαh
  have hαp₀ : α₀ ∉ Env.prot Γ Ω := by rwa [hP'] at hαp
  have hcur₀ : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcurN ⊢
    rwa [hlen] at hcurN
  by_cases hpos : π.pos = i
  · obtain ⟨pos, P⟩ := π
    simp only at hpos
    subst pos
    rw [hget'] at hb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    simp only at hr' hpa' hpin' ⊢
    by_cases hbelow : ∃ S, P = Q ++ e :: S
    · exfalso
      obtain ⟨S, rfl⟩ := hbelow
      have hP2 : Q ++ e :: S = (Q ++ [e]) ++ S := by simp
      rw [hP2] at hr' hpa' hpin'
      obtain ⟨m, hm, hmS⟩ := Read.split hr'
      cases Read.det hm hwc.readback
      refine hnt ?_
      rw [← hK]
      refine hpass S ℓ α₀ (some a) τ_p_0 τ_p w (Value.PinAlong.append_left hpa' hwc.readback) hmS
        (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hαh, hαp⟩) ?_
      refine not_ifhc_of_pinnable (π := ⟨i, Q ++ e :: S⟩) hget' ?_
      rw [hP2]
      exact hpin'
    · have hU : ∀ T, P ≠ (Q ++ [e]) ++ T := fun T hT => hbelow ⟨T, by simpa using hT⟩
      have hpa₀ : root.PinAlong P := Write.pinAlong_back hwc hpa' hU
      have hpin₀ : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P := by
        refine Write.pinnable_nonext_back_m463B hwc hrc hU ?_
        simpa only [hch] using hpin'
      have hE : EnvRead (Ω.update i out) ⟨i, P⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
        .base (by simp [Env.lookup, hget']) hr'
      have hwE2 : EnvWrite Ω ⟨i, Q ++ [e]⟩ c' (Ω.update i out) := .base hl hwc rfl
      have hwE : EnvWrite Ω ⟨i, Q⟩ (X.setChildTuD e c') (Ω.update i out) := .base hl hwQ rfl
      refine ⟨?_, fun h => hbelow h.2⟩
      rcases EnvWrite.read_cases hwE2 hE with ⟨-, hrE⟩ | ⟨S, hS, -⟩ | ⟨S, hπ, hne, -⟩
      · obtain ⟨b₁, v₁, hb₁, hr₁⟩ := EnvRead.iff_bindings.mp hrE
        rw [hget] at hb₁
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
        exact ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w, ⟨hcur₀, hget, hr₁, hpa₀, hpin₀, hαh₀, hαp₀⟩, hnt⟩
      · exact absurd ⟨S, by simpa using congrArg Path.projs hS⟩ hbelow
      · rcases EnvWrite.read_cases hwE hE with ⟨-, hrE⟩ | ⟨S', hS', hrS'⟩ | ⟨S', hπ', hne', old, hold, hwo⟩
        · obtain ⟨b₁, v₁, hb₁, hr₁⟩ := EnvRead.iff_bindings.mp hrE
          rw [hget] at hb₁
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
          exact ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w, ⟨hcur₀, hget, hr₁, hpa₀, hpin₀, hαh₀, hαp₀⟩, hnt⟩
        · exfalso
          have h1 : (Q ++ [e]).length = (P ++ S).length := congrArg (fun π : Path => π.projs.length) hπ
          have h2 : P = Q ++ S' := congrArg Path.projs hS'
          have hSl := List.length_pos_iff.mpr hne
          cases S' with
          | nil =>
              simp only [List.append_nil] at h2
              subst h2
              exact hnmb _ _ _ _ _ _ (Read.det hrS' (.base rfl rfl)).symm
          | cons e' S'' =>
              subst h2
              rw [List.length_append, List.length_append, List.length_append, List.length_cons,
                List.length_cons, List.length_nil] at h1
              omega
        · obtain ⟨w₀, rfl, hto''⟩ := Env.contentAbove_toBC (EnvRead.base hl hrX) htoX hπ' hne' hold hwo
          obtain ⟨b₁, v₁, hb₁, hr₁⟩ := EnvRead.iff_bindings.mp hold
          rw [hget] at hb₁
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
          refine ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w₀, ⟨hcur₀, hget, hr₁, hpa₀, hpin₀, hαh₀, hαp₀⟩,
            fun ht => hnt ?_⟩
          unfold HasType at ht ⊢
          rw [hto'']
          exact ht
  · have hb₀ : Ω.bindings[π.pos]? = some (.named x', root') := by
      rw [← hb']
      rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne (Ne.symm hpos)]
    refine ⟨⟨x', root', ℓ, α₀, a, τ_p_0, τ_p, w, ⟨hcur₀, hb₀, hr', hpa', ?_, hαh₀, hαp₀⟩, hnt⟩,
      fun ⟨h, _⟩ => hpos h⟩
    simpa only [hch] using hpin'

/-- The number of fields of a node (its `field` children). -/
def fieldsLen : Value → Nat
  | .tuple vs => vs.length
  | .adt _ _ _ _ _ vs _ _ _ => vs.length
  | .variants _ _ _ vs _ => vs.length
  | _ => 0

theorem field_lt {v c : Value} {i : Nat} (h : v.childAt (.field i) = some c) : i < fieldsLen v := by
  cases v with
  | tuple vs =>
      simp only [Value.childAt] at h
      exact (List.getElem?_eq_some_iff.mp h).1
  | adt T n cons hdr τs vs ηs ζ φ =>
      simp only [Value.childAt] at h
      exact (List.getElem?_eq_some_iff.mp h).1
  | variants T n τs vs V =>
      simp only [Value.childAt] at h
      exact (List.getElem?_eq_some_iff.mp h).1
  | _ => simp [Value.childAt] at h

/-- **The readable paths of a value are finitely many.** -/
theorem readPaths_finite : ∀ (s : Nat) (v : Value), sizeOf v = s → {P | ∃ u, Read v P u}.Finite := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ihs =>
  intro v hs
  have hE : {e : PathElem | ∃ c, v.childAt e = some c}.Finite := by
    refine Set.Finite.subset ((Set.toFinite ({.var, .deref, .loan, .cycle, .bot, .ifThenElse} :
      Set PathElem)).union ((Set.finite_lt_nat (fieldsLen v)).image PathElem.field)) ?_
    rintro e ⟨c, hc⟩
    cases e with
    | field i => exact .inr ⟨i, field_lt hc, rfl⟩
    | var | deref | loan | cycle | bot | ifThenElse => exact .inl (by simp)
  have hF : ∀ e, ((List.cons e) '' {P | ∃ c u, v.childAt e = some c ∧ Read c P u}).Finite := by
    intro e
    refine Set.Finite.image _ ?_
    cases hce : v.childAt e with
    | none =>
        refine Set.Finite.subset Set.finite_empty ?_
        rintro P ⟨c, u, hc, -⟩
        cases hc
    | some c₀ =>
        refine Set.Finite.subset (ihs (sizeOf c₀) (hs ▸ Value.sizeOf_childAt hce) c₀ rfl) ?_
        rintro P ⟨c, u, hc, hr⟩
        cases hc
        exact ⟨u, hr⟩
  refine Set.Finite.subset ((Set.finite_singleton ([] : PathElems)).union
    (Set.Finite.biUnion hE fun e _ => hF e)) ?_
  rintro P ⟨u, hr⟩
  cases P with
  | nil => exact .inl rfl
  | cons e P =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact .inr (Set.mem_biUnion (x := e) ⟨c, hc⟩ ⟨P, ⟨c, u, hc, hrc⟩, rfl⟩)

/-- **The failing subjects are finitely many.** -/
theorem failSet_finite {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω : Env) : (FailSet D Δ Γ Ω).Finite := by
  have hfin : ∀ pos ∈ {p : Nat | p < Ω.bindings.length},
      ((fun P => (⟨pos, P⟩ : Path)) '' {P | ∃ b root u, Ω.bindings[pos]? = some (b, root) ∧
        Read root P u}).Finite := by
    intro pos _
    refine Set.Finite.image _ ?_
    cases hb : Ω.bindings[pos]? with
    | none =>
        refine Set.Finite.subset Set.finite_empty ?_
        rintro P ⟨b, root, u, h, -⟩
        cases h
    | some p =>
        refine Set.Finite.subset (readPaths_finite (sizeOf p.2) p.2 rfl) ?_
        rintro P ⟨b, root, u, h, hr⟩
        cases h
        exact ⟨u, hr⟩
  refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_lt_nat _) hfin) ?_
  rintro ⟨pos, P⟩ ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w, ⟨-, hb, hr, -⟩, -⟩
  refine Set.mem_biUnion (x := pos) (List.getElem?_eq_some_iff.mp hb).1 ⟨P, ⟨_, root, _, hb, hr⟩, rfl⟩

/-- Proof-only (round m615A): **the measure `B` of RC-W**: the number of failing subjects of the
    trigger cover (m614I's `B`, m616C C1). Round m625A: the cardinality of the finite set's
    `Finset` (`Set.Finite.toFinset`) rather than `Set.ncard`, whose module (`Mathlib.Data.Set.Card`)
    changes `decreasing_tactic` in the modules of the post-walk's caller's cone. -/
noncomputable def B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Nat :=
  (failSet_finite (D := D) (Δ := Δ) (Γ := Γ) Ω).toFinset.card

/-- **Fewer failing subjects, smaller `B`** (round m625A). -/
theorem B_lt_m625A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : FailSet D Δ Γ Ω' ⊂ FailSet D Δ Γ Ω) : B D Δ Γ Ω' < B D Δ Γ Ω :=
  Finset.card_lt_card ((Set.Finite.toFinset_ssubset_toFinset).mpr h)

/-- **RC-W lowers `B`** (round m615A): at a covered failing subject (`M614I.rcw_at_trigger`), the
    target of RC-W, a legal walk move, has strictly fewer failing subjects — it creates none and
    leaves none in the realized content, where the step's subject was (`M614I.failSet_rcw`). -/
theorem rcw_B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ a τ_p_0 τ_p w)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    {Q₀ R₀ : PathElems} {n : Value} (hW : π.projs = Q₀ ++ R₀) (hvQ₀ : root.VisibleAlong Q₀)
    (hrn : Read root Q₀ n) (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC) :
    ∃ out, Env.PostWalkCarry D Δ Γ Ω (Ω.update π.pos out) ∧
      Env.PmbAnchorsHidden Γ (Ω.update π.pos out) ∧
      B D Δ Γ (Ω.update π.pos out) < B D Δ Γ Ω := by
  obtain ⟨Q, e, P, X, c, hP, hrX, hpc, -, -, -, -, -, out, c', κ, hw, hcomp, -, -, hcarry, hpmb', h0,
    -, hpass⟩ := rcw_at_trigger hinv hfks hpmb hs hnt hW hvQ₀ hrn hdg
  have hget : Ω.bindings[π.pos]? = some (.named x, root) := hs.2.1
  have hsub := failSet_rcw hget hrX hpc hcomp hw h0 hpass
  have hπ : π ∈ FailSet D Δ Γ Ω := ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w, hs, hnt⟩
  refine ⟨out, hcarry, hpmb', B_lt_m625A ?_⟩
  refine ⟨fun π' hπ' => (hsub π' hπ').1, fun hsup => ?_⟩
  exact (hsub π (hsup hπ)).2 ⟨rfl, P, hP⟩

end M614I
end BorrowCheck.LLBCA

end
