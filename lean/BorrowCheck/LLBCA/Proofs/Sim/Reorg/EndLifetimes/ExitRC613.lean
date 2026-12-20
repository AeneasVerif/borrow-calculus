module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitHideNorm599
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkCover437
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRCGen608

/-!
# RC-X: the retarget cascade at the End exit (round m613B)

`reports/bc3-wB-m613.md`; design `reports/bc3-wI-m610.md` as corrected by the attacker
`reports/bc3-wC-m611.md` (C1–C5). At the exit the states are `Env.SimInvariantPending`: every
pending violator is an FKS v2 subject, so a realization of a container's content owes FKS v2 at
every mutable borrow it re-derives or re-exposes (m611C's crates GPX / GPX2 / GPX3). Following
C1 / C2 / C3 the exit's RC outcome is stated on the COMPOSITE of an RC run inside one top
container: one current-frame write `c ↦ c'` of the content of a content container `K` read at a
pin path `Q` (an activated reserved node, a fold; any run of realizations below `K` and any steering
of the transport's rule choice is such a write, the inner containers keeping the top content's BC
view), the container re-checking (`Subtype K K'`, same BC view), with the END gates of the run:

* J-LEAF (C2): `Env.FksAt` at the final state at EVERY mutable borrow of `c'` — re-derived,
  re-exposed or kept, normalized (its IMAGE full form) or forget-blocked;
* the F‴ₕ and cover facts of `c'` (round m617B: the anchor-free-content, φ-fold and
  `rb_hidden_eq` facts are no longer gates — they follow from the content's LLBCα subtyping,
  field `subC`);
* (CF) at the written position (it lies on a violator's path at the walk).

**FKS v2 across the write** (`Env.FrozenKillStepsHeld2.rcWrite_m613B`) is then a theorem: a
mutable borrow of the target not at or below the written position is the source's at the same
position — the same value, or a borrow crossed above the container whose content changed only
inside the container, which keeps its BC view — at a kept position (`Env.posKept_of_write`); the
ones at or below are J-LEAF's. Likewise F‴ₕ (`Env.FksViewHidUnprot_m112D.rcWrite_m613B`).

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m613B): **the composite RC write at the exit** (`reports/bc3-wB-m613.md`).
    In the current-frame named binding `i` (value `root`), the content `c` of the content container
    `K` read at `Q` (child `e`, the path `Q ++ [e]` a pin path) is replaced by `c'`; the container
    `K'` re-checks against `K` at its index for the loan set `Ω.loanSet`, is well formed there, keeps
    its BC view and is a content container. The new content's lifetimes are valid, its anchors and
    reserved loans are kept (`Value.ACKept`, `Value.ResKept`), its variables are the old content's
    (`RC608.VarO`); (CF) holds at `Q ++ [e]`; the new content is an LLBCα subtype of the old one
    (`subC`, round m617B). The END gates: J-LEAF (`jleaf`: `Env.FksAt` at the target at every
    mutable borrow of `c'`), F‴ₕ of `c'` (`fvh`), the walk's cover at `c'`'s subjects (`cov`) (round
    m628A: the former gate `adr`, read only by the deleted `Env.exitLiveCascade`, is gone). Round
    m617B: m613B's gates on the pinned contents' anchors, the φ-folds and `rb_hidden_eq` are no
    longer gates — they follow from `subC` (`Value.PmbAnchorsHidden.subtype`, `Subtype.phiOk`,
    `Value.RbEqOn.subtype`). -/
structure Env.ExitRCWrite_m613B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (x : String) (root out : Value) (Q : PathElems) (e : PathElem)
    (K K' c c' : Value) : Prop where
  get : Ω.bindings[i]? = some (.named x, root)
  cur : i < Ω.curFrame.bindings.length
  pin : root.PinAlong (Q ++ [e])
  readK : Read root Q K
  ct : K.IsContentContainer
  child : K.childAt e = some c
  writeC : Write K [e] c' K'
  writeK : Write root Q K' out
  subK : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet K K'
  wfK : K'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
  toBC : K'.toBC = K.toBC
  ct' : K'.IsContentContainer
  valid : c'.AllValidLifetimes (Env.hctx Γ Ω)
  ack : c.ACKept c'
  res : c.ResKept c'
  varO : RC608.VarO c c'
  cf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ [e]⟩
  jleaf : ∀ (U : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
    (σ_0 σ : BC.Ty) (u : Value), Read c' U (.mutBorrow ℓ β₀ β σ_0 σ u) →
    Env.FksAt D Δ Γ (Ω.update i out) ⟨i, (Q ++ [e]) ++ U⟩ β₀ β σ u
  fvh : ∀ (U : PathElems) (ℓ : LoanId) (β₀ a : Lifetime) (σ_0 σ : BC.Ty) (u : Value),
    Read c' U (.mutBorrow ℓ β₀ (some a) σ_0 σ u) → a ≠ β₀ →
    ((β₀ ∈ Ω.hidden.toFinset ∧ β₀ ∉ Env.prot Γ Ω ∧
        ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, (Q ++ [e]) ++ U⟩ β₀) ∨
      (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧
        ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, (Q ++ [e]) ++ U⟩ a)) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ u σ
  pin2V : ∀ (U : PathElems) (ℓ : LoanId) (β₀ b : Lifetime) (σ_0 σ : BC.Ty) (u : Value),
    Read c' U (.mutBorrow ℓ β₀ (some b) σ_0 σ u) →
    out.PinnableAlong (fun η => η = b ∨ η ∈ Ω.chain b) ((Q ++ [e]) ++ U) →
    b ∈ Ω.hidden → b ∈ Env.prot Γ Ω
  /-- Round m617B: the new content is an LLBCα subtype of the old one (at some index and loan
      set); the former END gates `pmb` / `phi` / `rb` follow from it (`Env.ExitRCWrite_m613B.rb`,
      `Env.ExitRCWrite_m613B.exitKit`). -/
  subC : ∃ (Α : BC.LftSet) (Λ : Finset LoanId), Subtype D Δ (Env.hctx Γ Ω) Α Λ c c'
  cov : ∀ (U : PathElems) (ℓ : LoanId) (β₀ α : Lifetime) (σ_0 σ : BC.Ty) (u : Value),
    Read c' U (.mutBorrow ℓ β₀ (some α) σ_0 σ u) → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω →
    α ∈ Ω.hidden → α ∉ Env.prot Γ Ω →
    Env.CovAt_m437A D Δ (Env.hctx Γ Ω) out ((Q ++ [e]) ++ U)

namespace Env.ExitRCWrite_m613B

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String} {root out : Value}
  {Q : PathElems} {e : PathElem} {K K' c c' : Value}

theorem readC (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    Read K [e] c :=
  Read.cons_iff.mpr ⟨c, h.child, .base rfl rfl⟩

theorem readAll (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    Read root (Q ++ [e]) c :=
  h.readK.append h.readC

theorem writeAll (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    Write root (Q ++ [e]) c' out :=
  Write.append h.readK h.writeC h.writeK

theorem lookup (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    Ω.lookup i = some root := by
  simp [Env.lookup, h.get]

/-- The written position is not visible (below a content container). -/
theorem not_visible (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (U : PathElems) : ¬ root.VisibleAlong ((Q ++ [e]) ++ U) := fun hvis => by
  have h₁ := ((Read.visibleAlong_append h.readAll U).mp hvis).1
  have hu := ((Read.visibleAlong_append h.readK _).mp h₁).2
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
  rw [h.ct.visibleChildAt_none] at hd
  cases hd

theorem envWrite (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    EnvWrite Ω ⟨i, Q ++ [e]⟩ c' (Ω.update i out) :=
  .base h.lookup h.writeAll rfl

theorem envRead (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    EnvRead Ω ⟨i, Q ++ [e]⟩ c :=
  .base h.lookup h.readAll

/-- **A mutable borrow read after an RC write** (round m613B): at or below the written position it
    is a borrow of the new content; elsewhere it is the source's borrow at the same position with
    the same signature, whose content keeps its BC view — the same value, a borrow in another child
    of a fold container, or a borrow crossed above the container (the container keeps its BC view,
    `Write.toBC_congr`). -/
theorem mb_back (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') {q : Path}
    {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {u : Value}
    (hx : EnvRead (Ω.update i out) q (.mutBorrow ℓ' β₀ β σ_0 σ u)) :
    (∃ U, q = ⟨i, (Q ++ [e]) ++ U⟩ ∧ Read c' U (.mutBorrow ℓ' β₀ β σ_0 σ u)) ∨
    ((∀ (e' : PathElem) (S : PathElems), q ≠ (⟨i, Q ++ [e]⟩ : Path) ++ (e' :: S)) ∧
      ∃ u₀, EnvRead Ω q (.mutBorrow ℓ' β₀ β σ_0 σ u₀) ∧ u.toBC = u₀.toBC) := by
  obtain ⟨p, S⟩ := q
  have hl := h.lookup
  cases hx with
  | base hl' hr' =>
  by_cases hp : p = i
  · subst hp
    rw [Env.lookup_update_self hl] at hl'
    obtain rfl := Option.some.inj hl'
    change Read out S _ at hr'
    by_cases hW : ∃ U, S = (Q ++ [e]) ++ U
    · obtain ⟨U, rfl⟩ := hW
      obtain ⟨m, hm, hmU⟩ := hr'.split
      obtain rfl := Read.det hm h.writeAll.readback
      exact .inl ⟨U, rfl, hmU⟩
    push Not at hW
    have hne : ∀ (e' : PathElem) (S' : PathElems),
        (⟨p, S⟩ : Path) ≠ (⟨p, Q ++ [e]⟩ : Path) ++ (e' :: S') := by
      intro e' S' hq
      have := congrArg Path.projs hq
      exact hW (e' :: S') this
    by_cases hQ : ∃ U, S = Q ++ U
    · obtain ⟨U, rfl⟩ := hQ
      obtain ⟨m, hm, hmU⟩ := hr'.split
      obtain rfl := Read.det hm h.writeK.readback
      have hU : ∀ T, U ≠ [e] ++ T := fun T hT => hW T (by rw [hT, List.append_assoc])
      obtain ⟨r₀, hr₀, hrel⟩ := h.writeC.read_back_nonext h.readC hU hmU
      rcases hrel with rfl | ⟨T, hT, hwT, -⟩
      · exact .inr ⟨hne, u, .base hl (h.readK.append hr₀), rfl⟩
      · exfalso
        cases U with
        | nil =>
            cases Read.det (.base rfl rfl) hmU
            have := h.ct'.visibleChildAt_none .deref
            simp [Value.visibleChildAt] at this
        | cons e₁ U' =>
            cases U' with
            | nil =>
                simp only [List.singleton_append, List.cons.injEq] at hT
                obtain ⟨rfl, -⟩ := hT
                exact hU [] rfl
            | cons e₂ U'' => simp at hT
    · push Not at hQ
      have hS : ∀ T, S ≠ Q ++ T := fun T hT => hQ T hT
      obtain ⟨r₀, hr₀, hrel⟩ := h.writeK.read_back_nonext h.readK hS hr'
      rcases hrel with rfl | ⟨T, hT, hwT, hrT⟩
      · exact .inr ⟨hne, u, .base hl hr₀, rfl⟩
      · cases T with
        | nil => exact (hS [] (by rw [hT]; simp)).elim
        | cons e₁ T' =>
            obtain ⟨u₀, rfl, hwu, rfl⟩ := Write.cons_inv_mutBorrow hwT
            obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hrT
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            exact .inr ⟨hne, u₀, .base hl hr₀, hwu.toBC_congr hdT h.toBC⟩
  · rw [Env.lookup_update_ne (Ne.symm hp)] at hl'
    refine .inr ⟨fun e' S' hq => hp (congrArg Path.pos hq), u, .base hl' hr', rfl⟩

end Env.ExitRCWrite_m613B

private theorem Env.fksHasType_of_toBC_m613B {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v v₀ : Value} {τ : BC.Ty} (he : v.toBC = v₀.toBC) (ht : HasType D Δ Γ₀ ∅ v₀ τ) :
    HasType D Δ Γ₀ ∅ v τ := by
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-- **`frozen_kill_steps` v2 across an RC write** (round m613B; m611C's C1 / C2): the borrows at or
    below the written position by J-LEAF (`Env.ExitRCWrite_m613B.jleaf`); every other borrow is the
    source's at a kept position with the same BC view of its content (`mb_back`,
    `Env.posKept_of_write`). No form of L7.2 is read. -/
theorem Env.FrozenKillStepsHeld2.rcWrite_m613B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {e : PathElem} {K K' c c' : Value}
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω)
    (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors) :
    Env.FrozenKillStepsHeld2 D Δ Γ 0 (Ω.update i out) := by
  have hw := h.envWrite
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hhid hanc
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) fun q => by rw [hanc]
  have hM := hf.main
  have hO := hf.outer
  have hcurI : ¬ (Ω.update i out).OutsideCurFrame ⟨i, Q ++ [e]⟩ := by
    unfold Env.OutsideCurFrame
    rw [hlen]
    exact Nat.not_le.mpr h.cur
  refine .of_parts (fun q ℓ' β₀ β τ0 τp u hx hnv hc hhc => ?_)
    (fun q ℓ' β₀ b' τ0 τp u ⟨hx, hnv, ho, hh', hb', hfz⟩ => ?_)
  · rcases h.mb_back hx with ⟨U, rfl, hU⟩ | ⟨hq, u₀, hx₀, he⟩
    · exact (h.jleaf U ℓ' β₀ β τ0 τp u hU).1 hnv hc hhc
    · obtain ⟨hpi, hph, hpn, hpr⟩ := Env.posKept_of_write hw q hq
      have hc₀ : Env.FksSubject Γ Ω q β₀ := Env.wrapAt_subject hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain q β₀ := fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch β₀) ▸ hη) hph hi)
      obtain ⟨h₁, h₂⟩ := hM q ℓ' β₀ β τ0 τp u₀ hx₀ (hpi hnv) hc₀ hhc₀
      rw [hK]
      refine ⟨fun hlp => Env.fksHasType_of_toBC_m613B he (h₁ (hlp.imp_right fun hl' => ?_)),
        fun hβ => Env.fksHasType_of_toBC_m613B he (h₂ hβ)⟩
      rcases hl' with hl' | hl' | ⟨hh'', hl' | hl'⟩
      · exact .inl (hpn β₀ hl')
      · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨by rwa [hhid] at hh'', .inl (hpr hl')⟩)
      · exact absurd hl' Env.not_revealablePathHeld_zero
  · rcases h.mb_back hx with ⟨U, rfl, -⟩ | ⟨hq, u₀, hx₀, he⟩
    · exact absurd ho hcurI
    · obtain ⟨hpi, -, -, -⟩ := Env.posKept_of_write hw q hq
      have hout : Ω.OutsideCurFrame q := by
        unfold Env.OutsideCurFrame at ho ⊢
        rwa [hlen] at ho
      have hO₀ := hO q ℓ' β₀ b' τ0 τp u₀
        ⟨hx₀, hpi hnv, hout, by rwa [hhid] at hh', by rwa [hhid] at hb', hfz⟩
      rw [hK]
      exact Env.fksHasType_of_toBC_m613B he hO₀

/-- **F‴ₕ across an RC write** (round m613B; the F‴ₕ variant of the J-LEAF gate): the borrows at or
    below the written position by the gate `fvh`; every other borrow is the source's at a kept
    position with the same BC view of its content. -/
theorem Env.FksViewHidUnprot_m112D.rcWrite_m613B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {e : PathElem} {K K' c c' : Value}
    (hf : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
  have hw := h.envWrite
  obtain ⟨-, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hhid hanc
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) fun q => by rw [hanc]
  intro q ℓ' β₀ a τ0 τp u hx hnv hne hcase
  rw [hK]
  rcases h.mb_back hx with ⟨U, rfl, hU⟩ | ⟨hq, u₀, hx₀, he⟩
  · refine h.fvh U ℓ' β₀ a τ0 τp u hU hne ?_
    rcases hcase with ⟨hh, hp, hhc⟩ | ⟨hh, hp, hhc⟩
    · exact .inl ⟨by rwa [hhid] at hh, by rwa [hP'] at hp, hhc⟩
    · exact .inr ⟨by rwa [hhid] at hh, by rwa [hP'] at hp, hhc⟩
  · obtain ⟨hpi, hph, -, -⟩ := Env.posKept_of_write hw q hq
    refine Env.fksHasType_of_toBC_m613B he (hf q ℓ' β₀ a τ0 τp u₀ hx₀ (hpi hnv) hne ?_)
    rcases hcase with ⟨hh, hp, hhc⟩ | ⟨hh, hp, hhc⟩
    · exact .inl ⟨by rwa [hhid] at hh, by rwa [hP'] at hp, fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch β₀) ▸ hη) hph hi)⟩
    · exact .inr ⟨by rwa [hhid] at hh, by rwa [hP'] at hp, fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch a) ▸ hη) hph hi)⟩

namespace Env.ExitRCWrite_m613B

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String} {root out : Value}
  {Q : PathElems} {e : PathElem} {K K' c c' : Value}

/-- **An RC write is a `Reorg-Subtype`** keeping the structural invariants and the BC view (round
    m613B; the binding's subtyping lifted from the container's by
    `Subtype.congr_of_toBC_eq_at_m109C`, as `Env.ExitHideNormStep_m599B.reorg`). -/
theorem reorg (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.WellFormedAndLive D Δ Γ (Ω.update i out) ∧
      (Ω.update i out).BorrowDepAcyclic ∧ (Ω.update i out).ClosedCycles ∧
      (Ω.update i out).toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings ∧
      (Ω.update i out).hidden = Ω.hidden ∧ (Ω.update i out).anchors = Ω.anchors := by
  have hrAll := h.readAll
  have hwAll := h.writeAll
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? h.get
  have hl := h.lookup
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hW : root.FoldedSpineAlong (Q ++ [e]) := Value.PinAlong.foldedSpine _ h.pin
  have hQ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix (B := [e]) h.pin)
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ h.readK h.writeK h.toBC hwfRoot.to_allowDead
      hrootRead.loanSet_subset h.subK
  have hwfOut := h.writeK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) h.wfK
  have halOut := halRoot.write hwAll h.valid
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf h.get rfl hs halOut hwfOut hmbOut hsbOut
    (hwAll.acKept hrAll hW.bot_not_mem h.ack)
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw h.get hb.hidden_eq
    (h.writeK.toBC_congr h.readK h.toBC)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (h.writeK.toBC_congr h.readK h.toBC),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **The variable payloads across an RC write**: those in the new content are the old content's
    (`RC608.VarO`), the others are kept, and no payload lies above the written position (no `var`
    on a pin path). -/
theorem var_back (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    {ρ : Path} {name : String} {v : Value} (hx : EnvRead (Ω.update i out) ρ (.var name v)) :
    ∃ ρ', EnvRead Ω ρ' (.var name v) := by
  rcases h.envWrite.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u', -, hwu⟩
  · exact ⟨_, hx₀⟩
  · obtain ⟨Q', hQ'⟩ := h.varO S name v hn
    exact ⟨_, EnvRead.append h.envRead hQ'⟩
  · exfalso
    cases S with
    | nil => exact hSne rfl
    | cons e' S =>
        have he := Write.var_head hwu
        subst he
        apply h.pin.var_not_mem
        have hp := congrArg Path.projs hS
        simp only [Path.append_projs] at hp
        rw [hp]
        simp

/-- **`rb_hidden_eq` of the new content** (round m617B; m613B's gate `rb`): by the content's
    subtyping (`Value.RbEqOn.subtype`). -/
theorem rb (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') (H : List Lifetime)
    (hc : c.RbEqOn H) : c'.RbEqOn H := by
  obtain ⟨Α, Λ, hs⟩ := h.subC
  exact hc.subtype hs

/-- **The End-exit kit across an RC write**: the pinned contents of the new content have dead
    anchors and its φ-folds hide a lifetime — both from the old content's (read in the source's
    kit) by the content's subtyping (round m617B: `Value.PmbAnchorsHidden.subtype`,
    `Subtype.phiOk`; m613B's gates `pmb` / `phi`); the old content's dead anchors are kept
    (`Value.ACKept`). -/
theorem exitKit (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c')
    (hk : Env.ExitKit D Δ Γ Ω) (hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω) :
    Env.ExitKit D Δ Γ (Ω.update i out) := by
  obtain ⟨Α, Λ, hs⟩ := h.subC
  have hpmb : Value.PmbAnchorsHidden (Env.hctx Γ Ω) c' :=
    Value.PmbAnchorsHidden.subtype hs
      (((Env.pmbAnchorsHidden_iff.mp hk.pmbAnchorsHidden) _ root
        (List.mem_of_getElem? h.get)).read h.readAll)
  have hphi₀ : c.PhiFoldExists := fun P T n cons hdr τs vs ηs ζ hr =>
    hk.phiFoldExists (EnvRead.append h.envRead hr)
  have hphi : c'.PhiFoldExists := (hs.phiOk hphi₀.phiOk).phiFoldExists
  exact ⟨hk.pmbAnchorsHidden.envWrite h.envWrite h.envRead (by rw [hK]) hpmb
      (fun _ hd => (h.ack hd).1),
    Env.PhiFoldExists.envWrite_reads hk.phiFoldExists h.envWrite fun hr => hphi _ _ _ _ _ _ _ _ _ hr⟩

/-- **The facts of an RC write at the exit** (round m613B; the twin of
    `Env.ExitHideNormStep_m599B.facts`): the Reorg-Subtype, the FKS-free core
    (`Env.RetargetFacts.updateCur`), FKS v2 by J-LEAF (`Env.FrozenKillStepsHeld2.rcWrite_m613B`),
    the pin premises (`Env.EndPinPremises.containerWrite`), the variable payloads, the End-exit
    kit, the outer frames untouched. -/
theorem facts (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitRCWrite_m613B D Δ Γ Ω i x root out Q e K K' c c') :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariantPending D Δ Γ (Ω.update i out) ∧
      Env.EndPinPremises D Δ Γ (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames (Ω.update i out).outFrames ∧
      (Ω.update i out).hidden = Ω.hidden ∧ (Ω.update i out).anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead (Ω.update i out) ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ (Ω.update i out)) ∧
      (∀ L Φ : Nat → Finset Lifetime,
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ (Ω.update i out)) ∧
      ∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ (Ω.update i out) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  have hl := h.lookup
  have hto' : out.toBC = root.toBC := h.writeK.toBC_congr h.readK h.toBC
  have hres : root.ResKept out := Write.resKept_of_kept h.writeAll h.readAll h.res
  have hcore := (Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered h.get h.cur hb hh hto'
    hres).simInvariantCore hinv.toCore
  have hout : (Ω.update i out).outFrames = Ω.outFrames :=
    Env.outFrames_update_of_lt Ω i out h.cur
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hh]) fun q => by rw [ha]
  have hres₁ := hinv.frozenKillSteps2.real.rcWrite_m613B h hh ha
  refine ⟨hr, hcore.toPending hres₁.1.v1 (.ofReal hres₁),
    hpre.containerWrite h.get h.readK h.writeK h.toBC (fun e' => h.ct'.visibleChildAt_none e') hh ha,
    Env.toBC_update_of_toBC hl hto', Call.FrameTransport.of_outFrames_eq hout, hh, ha,
    fun hx => h.var_back hx, fun hk => h.exitKit hk hK,
    fun L Φ => Call.Env.KillCarry.of_outFrames_eq hout (fun a h' => by rwa [hh] at h')
      (fun p hp => by rwa [ha])
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rwa [hh]))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rwa [hh] at h')⟩)),
    fun L Φ hP3 => hP3.update_cur_m453B h.get h.cur⟩

end Env.ExitRCWrite_m613B

/-! ## SOLO at the end: a sufficient condition for J-LEAF, F‴ₕ and the cover gates -/

/-- Proof-only (round m613B): **SOLO at the end of the run** — m610I's SOLO read literally on the
    NEW content (sound by `reports/bc3-wC-m611.md` cp. 3): every mutable borrow of `c'` whose
    initial lifetime is hidden and unprotected is normalized (view `none`) with its full form in
    `Γ^Ω` (for the normalized subject: its IMAGE full form, m610I's E3). A forget-blocked or
    re-exposed kept borrow with a live view is NOT covered here (J-LEAF covers it when its kill /
    full forms hold at the end). -/
def Value.RcSolo_m613B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (c' : Value) :
    Prop :=
  ∀ (U : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_0 σ : BC.Ty) (u : Value),
    Read c' U (.mutBorrow ℓ β₀ β σ_0 σ u) → β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω →
    β = none ∧ HasType D Δ (Env.hctx Γ Ω) ∅ u σ

namespace Value.RcSolo_m613B

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {c' : Value}

/-- **SOLO gives J-LEAF** at a current-frame write keeping the hidden lifetimes and anchor pairs. -/
theorem jleaf (h : Value.RcSolo_m613B D Δ Γ Ω c') {i : Nat} {out : Value} {W : PathElems}
    (hcur : i < Ω.curFrame.bindings.length) (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : (Ω.update i out).anchors = Ω.anchors) (U : PathElems) (ℓ : LoanId) (β₀ : Lifetime)
    (β : Option Lifetime) (σ_0 σ : BC.Ty) (u : Value)
    (hr : Read c' U (.mutBorrow ℓ β₀ β σ_0 σ u)) :
    Env.FksAt D Δ Γ (Ω.update i out) ⟨i, W ++ U⟩ β₀ β σ u := by
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) fun q => by rw [hanc]
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by
    rw [hanc]
  have hncur : ¬ (Ω.update i out).OutsideCurFrame ⟨i, W ++ U⟩ := by
    unfold Env.OutsideCurFrame
    rw [Env.curFrame_bindings_length_update]
    exact Nat.not_le.mpr hcur
  refine ⟨fun _ hsub _ => ?_, fun _ _ _ hout => absurd hout hncur⟩
  rcases hsub with hhu | ⟨hout, -⟩
  · rw [hhid, hP] at hhu
    obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
    obtain ⟨rfl, hfull⟩ := h U ℓ β₀ β σ_0 σ u hr (List.mem_toFinset.mp hβ₀h) hβ₀p
    rw [hK]
    exact ⟨fun _ => hfull, fun hne => absurd rfl hne⟩
  · exact absurd hout hncur

/-- **SOLO gives the F‴ₕ gate** (no borrow of `c'` with a hidden unprotected initial lifetime keeps a
    view). -/
theorem fvh (h : Value.RcSolo_m613B D Δ Γ Ω c') {P : Prop} (U : PathElems) (ℓ : LoanId)
    (β₀ a : Lifetime) (σ_0 σ : BC.Ty) (u : Value)
    (hr : Read c' U (.mutBorrow ℓ β₀ (some a) σ_0 σ u)) (hh : β₀ ∈ Ω.hidden.toFinset)
    (hp : β₀ ∉ Env.prot Γ Ω) : P :=
  absurd (h U ℓ β₀ (some a) σ_0 σ u hr (List.mem_toFinset.mp hh) hp).1 (by simp)

/-- **SOLO gives the cover gate** (vacuously: no subject in `c'`). -/
theorem cov (h : Value.RcSolo_m613B D Δ Γ Ω c') {P : Prop} (U : PathElems) (ℓ : LoanId)
    (β₀ α : Lifetime) (σ_0 σ : BC.Ty) (u : Value)
    (hr : Read c' U (.mutBorrow ℓ β₀ (some α) σ_0 σ u)) (hh : β₀ ∈ Ω.hidden)
    (hp : β₀ ∉ Env.prot Γ Ω) : P :=
  absurd (h U ℓ β₀ (some α) σ_0 σ u hr hh hp).1 (by simp)

end Value.RcSolo_m613B

end BorrowCheck.LLBCA

end
