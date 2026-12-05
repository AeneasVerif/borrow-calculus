module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrderA375
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesDescent

@[expose] public section

/-! # The guarded row interface (round m392B)

Proof-only. The fold-site pipeline (rounds m73D – m126D) asks the subject's path to lie out of
activated content (`¬ InArlArbContent`) only to build `Env.WrapSiteOpen_m72D` for its wrap rows
(round m72D's order needs no wrapper above a wrapped node). Round m392B generalizes the pipeline by
a guard `κ` (`harl : κ → ¬ InArlArbContent`); its order is any `lt` with

* `Env.RowLtK_m392B κ lt`: round m89A's interface `Env.RowLt_m89A`, every decrease of round
  m92C's order `Env.lt6_m97D` a decrease of `lt` (`of6`), order-neutral header retargets kept
  neutral (`neutral`), and — when `κ` fails — the EC wrap and the `⊥` wrap lowering `lt` at a V1
  wrap site (`Env.WrapSiteA_m392B`: the wrapped node is no virtual loan and no `⊥(some _)`; an
  activated reserved loan above is allowed).

Instances: `Env.rowLtK6_m392B` (`κ = True`, round m92C's order: the old pipeline) here; V1's 7-key
at any `κ` in `HidingShapesRowLtKA392.lean`. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **A decrease of a smaller order is a decrease of a larger one.** -/
theorem Env.RealDecL_m89A.mono_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt lt' : Env → Env → Prop}
    (h : ∀ {Ω Ω' : Env}, lt Ω' Ω → lt' Ω' Ω) {Ω : Env} (hd : Env.RealDecL_m89A D Δ Γ lt Ω) :
    Env.RealDecL_m89A D Δ Γ lt' Ω := by
  obtain ⟨Ω', hst, hl⟩ := hd
  exact ⟨Ω', hst, h hl⟩

/-- **A folded-field rewrite keeping the node's 7th count keeps the environment's.** -/
theorem Env.FoldFieldRewrite.openNodesA_eq_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (he : u.openNodesA_m363I = N.openNodesA_m363I) :
    Env.openNodesA_m375B Ω' = Env.openNodesA_m375B Ω := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have e := hwAll.openNodesA_eq_m375B hrAll he
  have s := Env.openNodesA_update_m375B (out := out) hget
  omega

/-- Proof-only (round m392B): **the guarded `⊥` wrap of an order**: when `κ` fails, a located `⊥`
    wrap at a V1 wrap site lowers `lt`. -/
def Env.BotLtA_m392B (κ : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) : Prop :=
  ¬ κ → ∀ {Ω Ω' : Env} {j : Nat} {π : PathElems},
    Env.BotWrapAt_m79C D Δ Γ Ω Ω' j π → Env.WrapSiteA_m392B Ω j π → lt Ω' Ω

/-- At `κ = True` the hypothesis is vacuous. -/
theorem Env.BotLtA_m392B.ofTrue {Δ : TyVarCtx} {Γ : BC.LftCtx} {lt : Env → Env → Prop} :
    Env.BotLtA_m392B True D Δ Γ lt :=
  fun h => (h trivial).elim

/-- A node that is no wrapper of round m79C's count is no wrapper of V1's 7th count. -/
theorem Value.notWrapA_of_notWrapP_m392B {V : Value} (h : ¬ V.IsWrapP_m79C) :
    (∀ α₀ α v τ τs, V ≠ .virtualMutLoan α₀ α v τ τs) ∧ ∀ w A, V ≠ .bot (some w) A :=
  ⟨fun α₀ α v τ τs he => h (by subst he; trivial), fun w A he => h (by subst he; trivial)⟩

/-- Proof-only (round m392B): **the guarded row interface of an order `lt`** (see the module
    docstring). -/
structure Env.RowLtK_m392B (κ : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) : Prop where
  rowLt : Env.RowLt_m89A D Δ Γ lt
  of6 : ∀ {Ω Ω' : Env}, Env.lt6_m97D Ω' Ω → lt Ω' Ω
  neutral : ∀ {Ω Ω₁ : Env}, Env.RealState_m68D D Δ Γ Ω →
    Env.NeutralJ_m92C Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω Ω₁ →
    Env.openNodesA_m375B Ω₁ = Env.openNodesA_m375B Ω →
    Env.RealDecL_m89A D Δ Γ lt Ω₁ → Env.RealDecL_m89A D Δ Γ lt Ω
  wrapA : ¬ κ → ∀ {Ω Ω' : Env} {j : Nat} {π : PathElems},
    Env.FoldWrapVAtEC_m72D (fun _ => True) D Δ Γ Ω Ω' j π → Env.WrapSiteA_m392B Ω j π → lt Ω' Ω
  botA : Env.BotLtA_m392B κ D Δ Γ lt

/-- **Round m92C's order at `κ = True`** (the old pipeline). -/
theorem Env.rowLtK6_m392B {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    Env.RowLtK_m392B True D Δ Γ Env.lt6_m97D where
  rowLt := Env.lt6_m97D.rowLt
  of6 h := h
  neutral hs hne _ h := Env.RealDecL_m89A.afterNeutralJ_m97D hs (.single hne) h
  wrapA h := (h trivial).elim
  botA := Env.BotLtA_m392B.ofTrue

/-- **The guarded EC wrap goal of an order** (proved): a located EC wrap is one REAL step. -/
theorem Env.RowLtK_m392B.goalA {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {lt : Env → Env → Prop} (hlt : Env.RowLtK_m392B κ D Δ Γ lt) (Ω : Env) :
    Env.WrapGoalA_m392B κ D Δ Γ Ω (Env.RealDecL_m89A D Δ Γ lt Ω) :=
  fun hκ Ω' j π hat hF hop => ⟨Ω', .single (.wrapEC ⟨j, π, hat⟩ hF), hlt.wrapA hκ hat hop⟩

end BorrowCheck.LLBCA

end
