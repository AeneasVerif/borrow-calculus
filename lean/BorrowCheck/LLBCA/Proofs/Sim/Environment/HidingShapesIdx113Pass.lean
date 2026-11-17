module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx113Bot

@[expose] public section

/-! # The realization pass with the index gap as its only fold hypotheses (round m113C)

Proof-only. `reports/bc3-wC-m113.md`. Round m111C's pass `Env.callRealize_m111C` asks
`Env.FoldOpen_m111C` = `hideNt` (round m81D's `Env.HideNt_m81D`: fields typed at **every** index),
`botStruct` (the `⊥` mode at a folded structure), `act`. Round m113C proves the **covering case**
of both fold hypotheses (the derivation's / the mode's index covers the node's value index:
`Env.hideNtAt_cover_m113C`, `Env.botStructCover_m113C`, by the retarget-monotonicity of BC
subtyping), leaving

* `Env.FoldOpen_m113C` = `hideNt` (`Env.HideNtUncov_m113C`), `botStruct`
  (`Env.BotStructUncov_m113C`), `act` (unchanged);
* `Env.callRealize_m113C`: the pass over these. `Env.FoldOpen_m111C.toM113C_m113C`: the new
  hypotheses are implied by the old ones. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- Proof-only (round m113C): **the open parts of the realization pass at a state** (round
    m111C's `Env.FoldOpen_m111C` with both fold hypotheses restricted to the uncovered case).
    Each is an explicit hypothesis of `Env.callRealize_m113C`:
    * `hideNt` — `Env.HideNtUncov_m113C`: at a nested folded structure on a descent state whose
      derivation index does not cover the node's value index, its fields typed there or a
      step. Verdict: TRUE-argued (hide → innermost-first unfold → type-level hide, plan items
      H2 / H3 of `reports/bc3-wC-m109.md`); the covering case is proved;
    * `botStruct` — `Env.BotStructUncov_m113C` at kind `b`: the `⊥` mode at a folded structure
      whose mode index does not cover its value index. Verdict: TRUE-argued (same index gap);
      the covering case is proved (in-place unfold, route (3b) of m109);
    * `act` — unchanged from round m111C (Subtype-ReservedLoan-Activate at a non-empty filtered
      index). Verdict: TRUE-argued at crates R3 / O1ACT / R-ACT; not proved (rounds A1, A2b). -/
structure Env.FoldOpen_m113C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  hideNt : Env.HideNtUncov_m113C D Δ Γ Ω
  botStruct : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
    (a : Lifetime) (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P →
    ¬ F.root.InArlArbContent P → u.LandNode_m62D a →
    Env.BotStructUncov_m113C b D Δ Γ Ω i F P u
  act : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a →
    Env.ActOpen_m102D b (Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω) D Δ Γ Ω i F P a u

/-- **The consumers' form from the open parts** (proved): the covering cases. -/
theorem Env.FoldOpen_m113C.toAt_m113C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.FoldOpen_m113C D Δ Γ Ω) :
    Env.FoldOpenAt_m113C D Δ Γ Ω :=
  ⟨h.hideNt.toAt_m113C hs,
    fun b i F P a u ha hspP harl hun =>
      (h.botStruct b i F P a u ha hspP harl hun).toOpen_m113C hs,
    h.act⟩

/-- **Round m111C's open parts give round m113C's** (proved): the new hypotheses are weaker. -/
theorem Env.FoldOpen_m111C.toM113C_m113C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FoldOpen_m111C D Δ Γ Ω) : Env.FoldOpen_m113C D Δ Γ Ω :=
  ⟨h.hideNt.toUncov_m113C,
    fun b i F P a u ha hspP harl hun =>
      (h.botStruct b i F P a u ha hspP harl hun).toUncov_m113C,
    h.act⟩

/-- **The realization pass before a call, with the covering cases of the fold hypotheses
    proved** (proved, round m113C, from the named open parts below; round m111C's
    `Env.callRealize_m111C` over `Env.FoldOpen_m113C`, through `Env.callRealizeAt_m113C`).

    Hypotheses, asked only at the EC states of the run related to the start and satisfying `I`:
    * `hkeep` — `Env.RealStepKeeps_m76D` (round m119D: a theorem,
      `Env.realStepKeeps_m76D_m119D`). Verdict before round m119D: open — proved for every
      class up to
      `fks_view_all` of the target (`Env.RealStepClass_m75D.keepsEC_m77B`); that conjunct is
      FALSE at BC-reachable states (rounds m88B, m93B) and is being replaced (F′ / F″, rounds
      m99B–m112D); the materialization step adds rider R1 of round m109C (TRUE-argued);
    * `hI`, `h₀` — the side invariant (trivial at `I := fun _ => True`);
    * `hO` — `Env.FoldOpen_m113C` (verdicts in its docstring): `hideNt` uncovered case
      (TRUE-argued), `botStruct` uncovered case of both kinds (TRUE-argued), `act` of both kinds
      (TRUE-argued on the crates, not proved).
    No longer asked: round m81D's `HideNt` at indices other than the derivation's, and either
    fold hypothesis when the derivation's index covers the node's value index. -/
theorem Env.callRealize_m113C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpen_m113C D Δ Γ Ω) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ :=
  Env.callRealizeAt_m113C I hkeep hI h₀
    (fun Ω hinv hi hrel => (hO Ω hinv hi hrel).toAt_m113C hinv.realState_m68D)

end BorrowCheck.LLBCA

end
