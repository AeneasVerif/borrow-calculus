module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActFold392
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx111At

@[expose] public section

/-! # A site kit: one in-site pipeline for fold fields and activated content (round m394B)

Proof-only. Rounds m379B–m394B built the in-site machinery of V1 (the hooks, the `⊥` row, the
Dead-Right mode, nested folds, nested activated nodes, the reservation mode) at the activated sites
`Env.actDSite_m379B` only. Its site-specific inputs are two: the facts of a node read in the
site's value, and the REAL step turning a node change in the site's value, re-checked against the
site's target, into a step of the binding. This file packages them (`Env.SiteKit_m394B`), so that
the machinery runs at any site of round m379B (investigator m363I's site sum, V1-R4):

* `Env.SiteKit_m394B`: `node` (well-formedness at the node's index `alphaAt S.ΑV S.fld P`,
  validity, hidden lifetimes live, anchors dead and hidden, the root's folded spine) and `step`
  (a node change with its LLBCα leaf at that index, its riders and the site's re-check is a REAL
  step of the binding);
* **`Env.actKit_m394B`** (an activated site: class `toBCRewrite`, `Env.actContentRewrite_m363I`)
  and **`Env.foldKit_m394B`** (a fold field: class `rewriteAt`, `Env.FoldFieldRewriteAt_m109C`);
* the rows `Env.SiteKit_m394B.rowA` (node-level decrease), `.rowW` (root-level decrease), `.rowN`
  (order-neutral);
* `Env.FoldDropIH_m394B`: the fold half of the joint induction (fold drops with a rest shorter
  than `m`, at every real state). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The kit -/

/-- Proof-only (round m394B): **the site-specific inputs of the in-site machinery** at a site `S`
    of the current-frame named binding `i`. Round m493B: the step asks the new node to keep R10.3
    (its class step carries its R10.3 data: at a fold site the re-check at `S.ΑK = F.ΑD`, `∅`
    under R10.3; at an activated site the activated node's view is kept). -/
structure Env.SiteKit_m394B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) : Prop where
  node : ∀ {P : PathElems} {M : Value}, S.fld.LoanSpineAlong false P → Read S.fld P M →
    M.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld P) ∧
    M.AllValidLifetimes (Env.hctx Γ Ω) ∧ M.HiddenLive (Env.hctx Γ Ω) ∧
    M.AnchorsDead (Env.hctx Γ Ω) ∧ M.AnchorsHidden ∧ S.root.FoldedSpineAlong (S.Q ++ P)
  step : ∀ {P : PathElems} {N₀ u₀ : Value}, S.fld.LoanSpineAlong false P → Read S.fld P N₀ →
    Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld P) Ω.loanSet N₀ u₀ →
    u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld P) →
    u₀.AllValidLifetimes (Env.hctx Γ Ω) →
    (∀ {Γa : BC.LftCtx},
      (N₀.AnchorsDead Γa → u₀.AnchorsDead Γa) ∧ (N₀.AnchorsContained Γa → u₀.AnchorsContained Γa)) →
    N₀.ResKept u₀ → Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N₀ u₀ →
    (∀ c', Write S.fld P u₀ c' → BC.Subtype D Δ.toBC (Env.hctx Γ Ω) S.ΑK c'.toBC S.τk) →
    (N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) →
    ∃ out, Write S.root (S.Q ++ P) u₀ out ∧ Env.RealStepClass_m75D D Δ Γ Ω (Ω.update i out)

/-! ## The two instances -/

/-- **The kit of an activated site** (proved): round m379B's `Env.actContentNode_m379B` and the
    content rewrite of round m363I (class `toBCRewrite`). -/
theorem Env.actKit_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt) :
    Env.SiteKit_m394B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd) := by
  have hQ : ∀ P : PathElems, (Q₀ ++ [PathElem.loan]) ++ P = Q₀ ++ .loan :: P := fun P => by simp
  refine ⟨fun {P M} hP hrM => ?_,
    fun {P N₀ u₀} hP hrN hleaf hxwf hxal hanc hkept hmb hre hu₀ => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, -, h7, -⟩ := Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hP hrM
    refine ⟨h1, h2, h3, h4, h5, ?_⟩
    show root.FoldedSpineAlong ((Q₀ ++ [PathElem.loan]) ++ P)
    rw [hQ P]
    exact h7
  · obtain ⟨c', hwP⟩ := read_write_exists hrN u₀
    show ∃ out, Write root ((Q₀ ++ [PathElem.loan]) ++ P) u₀ out ∧
      Env.RealStepClass_m75D D Δ Γ Ω (Ω.update i out)
    rw [hQ P]
    have hre' := hre c' hwP
    rcases hNd with ⟨α, τp, τc, β, τf, rfl, rfl⟩ | ⟨α, τp, β, τf, rfl, rfl⟩
    · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewrite_m363I hs.1 hcur hget hQ₀ hrNd hP hrN hwP
        hleaf hxwf hxal (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre')
      exact ⟨out, Write.append hrNd (.activatedResLoan rfl rfl rfl hwP) hwA,
        .toBCRewrite hstep hanc hkept hmb fun _ =>
          Env.viewKeptFF_arl_m493B hget hrNd hwA hP hrN hwP hu₀⟩
    · obtain ⟨out, hwA, hstep⟩ := Env.actContentRewriteB_m375B hs.1 hcur hget hQ₀ hrNd hP hrN hwP
        hleaf hxwf hxal (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hre')
      exact ⟨out, Write.append hrNd (.activatedResBorrow rfl rfl rfl hwP) hwA,
        .toBCRewrite hstep hanc hkept hmb fun _ =>
          Env.viewKeptFF_arb_m493B hget hrNd hwA hP hrN hwP hu₀⟩

/-- **The kit of a fold site** (proved): round m81D's `Env.spineNode_wf_m81D` with the binding's
    anchors, and round m109C's fold-field rewrite (class `rewriteAt`). -/
theorem Env.foldKit_m394B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} (F : Env.FoldSite_m73D D Ω i) :
    Env.SiteKit_m394B D Δ Γ Ω i (F.toDSite_m379B hs) := by
  have hQ : ∀ P : PathElems, (F.Q₀ ++ [PathElem.field F.k]) ++ P = F.Q₀ ++ .field F.k :: P :=
    fun P => by simp
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  refine ⟨fun {P M} hP hrM => ?_,
    fun {P N₀ u₀} hP hrN hleaf hxwf hxal hanc hkept hmb hre hu₀ => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := Env.spineNode_wf_m81D hs F.hget F.hQ F.hrK F.hk hP hrM
    have hrAll : Read F.root (F.Q₀ ++ .field F.k :: P) M :=
      F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hrM)
    have hbot : PathElem.bot ∉ F.Q₀ ++ .field F.k :: P := by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨F.hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2⟩
    have hsK : (Value.adt F.T F.n false (some (F.αs, F.θ₀)) F.τs F.vs F.ηs none F.φ).FoldedSpineAlong
        (.field F.k :: P) :=
      show ∃ v, F.vs[F.k]? = some v ∧ v.FoldedSpineAlong P from
        ⟨_, List.getElem?_eq_getElem F.hk, Value.LoanSpineAlong.foldedSpine P hP⟩
    refine ⟨h1, h2, h3, Read.anchorsDead_of_binding hs.2.1 hmem hrAll hbot,
      Read.anchorsHidden hrAll hbot (hs.2.1.2.2.2 _ F.root hmem), ?_⟩
    show F.root.FoldedSpineAlong ((F.Q₀ ++ [PathElem.field F.k]) ++ P)
    rw [hQ P]
    exact (Value.FoldedSpineAlong.append_iff_tuD F.hrK).mpr ⟨F.hQ, hsK⟩
  · obtain ⟨f', hwP⟩ := read_write_exists hrN u₀
    obtain ⟨out, hwK⟩ := read_write_exists F.hrK
      (.adt F.T F.n false (some (F.αs, F.θ₀)) F.τs (F.vs.set F.k f') F.ηs none F.φ)
    have hFR : Env.FoldFieldRewriteAt_m109C D Δ Γ N₀ u₀ Ω (Ω.update i out) :=
      ⟨i, F.x, F.root, out, F.Q₀, F.T, F.n, F.αs, F.θ₀, F.τs, F.vs, F.ηs, F.φ, F.k, F.hk, P, f',
        F.hcur, F.hget, F.hQ, F.hrK, hwK, hP, hrN, hwP, hleaf, hxwf, hxal,
        fun T_d hT' hk' => by
          cases F.hT.unique hT'
          exact F.up_m490B (hre f' hwP),
        rfl⟩
    have hwAll : Write F.root (F.Q₀ ++ .field F.k :: P) u₀ out :=
      Write.append F.hrK (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl rfl hwP) hwK
    /- round m493B: the R10.3 data — the kit's re-check is at the derivation index `F.ΑD`, `∅`
       under R10.3 -/
    refine ⟨out, ?_, .rewriteAt hFR hanc hkept hmb fun hff =>
      Env.stepFF_of_write_m493B F.hk F.hget F.hrK hP hrN hwAll rfl hu₀
        fun f'' hwP'' T_d hT' _ => by
          cases F.hT.unique hT'
          exact F.ff0_m490B hff (hre f'' hwP'')⟩
    show Write F.root ((F.Q₀ ++ [PathElem.field F.k]) ++ P) u₀ out
    rw [hQ P]
    exact hwAll

/-! ## The rows -/

namespace Env.SiteKit_m394B

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}

/-- **The generic in-site row, node-level decrease** (round m379B's `Env.actRow_m379B` at any
    site of a kit). -/
theorem rowA (K : Env.SiteKit_m394B D Δ Γ Ω i S) {P : PathElems} {N₀ u₀ : Value}
    (hP : S.fld.LoanSpineAlong false P) (hrN : Read S.fld P N₀)
    (hleaf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld P) Ω.loanSet
      N₀ u₀)
    (hxwf : u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld P))
    (hxal : u₀.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx},
      (N₀.AnchorsDead Γa → u₀.AnchorsDead Γa) ∧ (N₀.AnchorsContained Γa → u₀.AnchorsContained Γa))
    (hkept : N₀.ResKept u₀) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N₀ u₀)
    (hre : ∀ c', Write S.fld P u₀ c' → BC.Subtype D Δ.toBC (Env.hctx Γ Ω) S.ΑK c'.toBC S.τk)
    (hlt : Value.ActLt_m379B u₀ N₀)
    (hu₀ : N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  obtain ⟨out, hwAll, hstep⟩ := K.step hP hrN hleaf hxwf hxal hanc hkept hmb hre hu₀
  exact ⟨Ω.update i out, .single hstep, Env.realLtA_update_lt_m375B S.hget
    (hwAll.sig7Lt_of_actLt_m379B (S.hrd.append hrN) (K.node hP hrN).2.2.2.2.2 hlt)⟩

/-- **The generic in-site row, root-level decrease** (round m382B's `Env.actRowW_m382B` at any
    site of a kit). -/
theorem rowW (K : Env.SiteKit_m394B D Δ Γ Ω i S) {P : PathElems} {N₀ u₀ : Value}
    (hP : S.fld.LoanSpineAlong false P) (hrN : Read S.fld P N₀)
    (hleaf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld P) Ω.loanSet
      N₀ u₀)
    (hxwf : u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld P))
    (hxal : u₀.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx},
      (N₀.AnchorsDead Γa → u₀.AnchorsDead Γa) ∧ (N₀.AnchorsContained Γa → u₀.AnchorsContained Γa))
    (hkept : N₀.ResKept u₀) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N₀ u₀)
    (hre : ∀ c', Write S.fld P u₀ c' → BC.Subtype D Δ.toBC (Env.hctx Γ Ω) S.ΑK c'.toBC S.τk)
    (hlt : ∀ {w w' : Value} {P' : PathElems}, Write w P' u₀ w' → Read w P' N₀ →
      w.FoldedSpineAlong P' → Value.sig7Lt_m375B w' w)
    (hu₀ : N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  obtain ⟨out, hwAll, hstep⟩ := K.step hP hrN hleaf hxwf hxal hanc hkept hmb hre hu₀
  exact ⟨Ω.update i out, .single hstep, Env.realLtA_update_lt_m375B S.hget
    (hlt hwAll (S.hrd.append hrN) (K.node hP hrN).2.2.2.2.2)⟩

/-- **The generic in-site row, order-neutral** (round m392B's `Env.actRowN_m392B` at any site of
    a kit): a node change keeping the node's 7-key components. -/
theorem rowN (K : Env.SiteKit_m394B D Δ Γ Ω i S) {P : PathElems} {N₀ u₀ : Value}
    (hP : S.fld.LoanSpineAlong false P) (hrN : Read S.fld P N₀)
    (hleaf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld P) Ω.loanSet
      N₀ u₀)
    (hxwf : u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld P))
    (hxal : u₀.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx},
      (N₀.AnchorsDead Γa → u₀.AnchorsDead Γa) ∧ (N₀.AnchorsContained Γa → u₀.AnchorsContained Γa))
    (hkept : N₀.ResKept u₀) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N₀ u₀)
    (hre : ∀ c', Write S.fld P u₀ c' → BC.Subtype D Δ.toBC (Env.hctx Γ Ω) S.ΑK c'.toBC S.τk)
    (hsig : u₀.sig7_m368I = N₀.sig7_m368I)
    (hu₀ : N₀.FFAR D Δ (Env.hctx Γ Ω) → u₀.FFAR D Δ (Env.hctx Γ Ω)) :
    ∃ out, Write S.root (S.Q ++ P) u₀ out ∧
      Env.NeutralA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω (Ω.update i out) := by
  obtain ⟨out, hwAll, hstep⟩ := K.step hP hrN hleaf hxwf hxal hanc hkept hmb hre hu₀
  exact ⟨out, hwAll, hstep, Env.keyA_update_m375B S.hget
    (hwAll.sig7_eq_m375B (S.hrd.append hrN) (K.node hP hrN).2.2.2.2.2 hsig)⟩

/-- **The node facts in the shape of round m379B's `Env.actContentNode_m379B`** (eight
    components: the site value's view well formed and the read from the root added). -/
theorem node8 (K : Env.SiteKit_m394B D Δ Γ Ω i S) {P : PathElems} {M : Value}
    (hP : S.fld.LoanSpineAlong false P) (hrM : Read S.fld P M) :
    M.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) S.ΑV S.fld P) ∧
      M.AllValidLifetimes (Env.hctx Γ Ω) ∧ M.HiddenLive (Env.hctx Γ Ω) ∧
      M.AnchorsDead (Env.hctx Γ Ω) ∧ M.AnchorsHidden ∧ S.fld.toBC.WellFormed D Δ.toBC ∧
      S.root.FoldedSpineAlong (S.Q ++ P) ∧ Read S.root (S.Q ++ P) M := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := K.node hP hrM
  exact ⟨h1, h2, h3, h4, h5, S.hfwf, h6, S.hrd.append hrM⟩

/-- The site's value is well formed at the site's index. -/
theorem fldWf (K : Env.SiteKit_m394B D Δ Γ Ω i S) :
    S.fld.WellFormed D Δ (Env.hctx Γ Ω) S.ΑV :=
  (K.node (P := []) trivial (.base rfl rfl)).1

end Env.SiteKit_m394B

/-! ## The fold half of the joint induction -/

/-- Proof-only (round m394B): **a fold drop at a named fold node `Q₀`, field `k`, rest `R'`
    below the field** (`Value.FoldDropA_m363I` with its fold, field and rest named). -/
def Value.FoldDropAtK_m394B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γw : BC.LftCtx) (v : Value)
    (Q₀ : PathElems) (k : Nat) (R' : PathElems) (u : Value) (a : Lifetime) : Prop :=
  ∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
    (hk : k < vs.length) (π' : List HStep_m61D) (T_d : BC.TypeDecl)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (Γk : BC.LftCtx)
    (Α' : BC.LftSet),
    Read v Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    SpineToA_m363I vs[k] R' π' u ∧ D.HasTypeDecl T T_d ∧
    BC.Ctx.Le Γ Γk ∧ BC.Ctx.Le Γw Γk ∧
    BC.Subtype D Δ.toBC Γ Α' vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
    Sees_m61D D Γk vs[k].toBC π' (some a) ∧
    ¬ Sees_m61D D Γk (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π' (some a) ∧
    HidAt_m61D D Γk (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π'

/-- A fold drop at a named fold is a fold drop. -/
theorem Value.FoldDropAtK_m394B.toA {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v u : Value}
    {Q₀ R' : PathElems} {k : Nat} {a : Lifetime}
    (h : Value.FoldDropAtK_m394B D Δ Γ Γw v Q₀ k R' u a) :
    Value.FoldDropA_m363I D Δ Γ Γw v (Q₀ ++ .field k :: R') u a := by
  obtain ⟨T, n, αs, θ₀, τs, vs, ηs, φ, hk, π', T_d, hk', Γk, Α', h1, h2, h3, h4, h5, h6, h7, h8,
    h9⟩ := h
  exact ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', rfl, h1, h2, h3, h4,
    h5, h6, h7, h8, h9⟩

/-- Proof-only (round m394B): **every fold drop whose rest below its fold field is shorter than
    `m` is covered**, at every real state (the fold half of the joint induction). -/
def Env.FoldDropIH_m394B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (m : Nat) : Prop :=
  ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
    ∀ (i : Nat) (x : String) (root : Value) (Q₀ : PathElems) (k : Nat) (R' : PathElems)
      (a : Lifetime) (u : Value),
      i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
      a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .field k :: R') → u.LandNode_m62D a →
      R'.length < m →
      Value.FoldDropAtK_m394B D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root Q₀ k R' u a →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω

/-- **A fold drop inside a value read at `Qw`, with a rest of length at most `m` below it, is
    covered by the fold half of the joint induction at `m`** (its rest below its fold field is
    strictly shorter). -/
theorem Env.FoldDropIH_m394B.at {Δ : TyVarCtx} {Γ : BC.LftCtx} {m : Nat}
    (ihF : Env.FoldDropIH_m394B D Δ Γ m) {Ω : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) {P Qw Rw : PathElems} {w : Value}
    {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P)
    (hun : u.LandNode_m62D a) (hrw : Read root Qw w) (hP : P = Qw ++ Rw) (hlen : Rw.length ≤ m)
    {Γw : BC.LftCtx} (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γw)
    (hfd : Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) Γw w Rw u a) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, h1, h2, h3, h4,
    h5, h6, h7, h8, h9⟩ := hfd.weak hle
  subst hR
  subst hP
  refine ihF Ω hs i x root (Qw ++ Q₀) k R' a u hcur hget ha (by simpa using hspP) hun ?_
    ⟨T, n, αs, θ₀, τs, vs, ηs, φ, hk, π', T_d, hk', Γk, Α', hrw.append h1, h2, h3, h4, h5, h6,
      h7, h8, h9⟩
  simp only [List.length_append, List.length_cons] at hlen
  omega

end BorrowCheck.LLBCA

end
