module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActChain481
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActBotRows382

/-!
# R4b of the fold pass's narrow residue: WRAP-BOX / the wrap of the stale activated node (round m589A)

`reports/bc3-wA-m589.md`. Class R4b of `Env.StaleALeft_m583` (`Reorg/FoldPassRun.lean`, produced in
`fold_pass_staleA_m583`, L3J): the innermost activated node `u` above the subject is STALE (a
stored-type lifetime `NormBad`), the lowest activated node `u'` above it is GOOD, `u` lies at the
`SLPathFP` path `R₁ ++ R₂` of `u'`'s content `c'`, and the tracked descent of `c' ≤ τ_s'` judges a
node `N` (at `R₁`) by Subtype-Bot / Dead-Right with no mutable borrow on `N`'s continuation
`R₂ ++ loan :: S` to the subject. The judged node is ABOVE an opaque node (`u`), the shape of m588A's
WRAP-K (`Env.foldWrapKCandW_m588A`) and m477A's activated WRAP-K (`Env.actWrapKCand_m477A`):

* a box on `N`'s segment `R₂`: WRAP-BOX (`Env.actWrapKCand_m477A`, second case), an activated (R)
  candidate of `u'`;
* no box, `u` an ACTIVATED RESERVED BORROW: the `⊥`-wrap of `u` itself — its BC view `resBorrow` is
  forgettable at every index once forgettable outside an indirection
  (`BC.Forgettable.resBorrow_anyIndex_m382B`) — by `Env.actWrapIdxCore_m477A`;
* left: `u` an ACTIVATED RESERVED LOAN below no box (its BC view `resLoan … β τ_f` is forgettable
  outside an indirection only through its future `τ_f` at the index, which is not index-free in
  general — the ARL class left open since m382B's `Env.ActDrArlOpen_m382B`).

`Env.r4bCandR_m589A` is the state-level analysis; `fold_pass_r4b_m589A` the pass step (by
`fold_pass_actCandR_m481A`: `rl =`, `mb ↓`, i.e. `Env.PassProgress`'s body). The wiring (next round,
`FoldPassRun.lean` is w2's this round) replaces the R4b exit of `fold_pass_staleA_m583` by
`fold_pass_r4b_m589A`, R4b's datum gaining "`u` is an ARL reached along a box-free path".
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **R4b's node judgement above an activated node, as an (R) candidate** (round m589A): the tracked
    descent of the stored typing of the activated node `u` (read at the folded spine `Q`, content
    `c`) judges the node `N` (at the `SLPathFP` prefix `R₁`, with its rebuild) by Subtype-Bot or a
    Dead-Right borrow rule, with no mutable borrow on `N`'s `SLPathFP` continuation along `R₂ ++ U`,
    and the node `X` at the end of `N`'s `SLPathFP` segment `R₂` is an activated node. Then WRAP-BOX
    at the first box of the segment, or the `⊥`-wrap of `X` when `X` is an activated reserved borrow
    (index-free), is an (R) candidate at a prefix of `(R₁ ++ R₂) ++ U`; otherwise `X` is an activated
    reserved loan and the segment crosses no box. -/
theorem Env.r4bCandR_m589A {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String} {root : Value} {Q R₁ R₂ U : PathElems}
    {u c N X : Value} {τ_s τ_X : BC.Ty} {P₁ P₂ : BC.PathElems} {t : BC.Ty} {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hs₁ : c.SLPathFP R₁ P₁) (hrN : Read c R₁ N) (hs₂ : N.SLPathFP R₂ P₂) (hrX : Read N R₂ X)
    (hX : X.actStored = some τ_X)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ' τ_s)
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ ++ U = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) :
    Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c ((R₁ ++ R₂) ++ U) ∨
      ((∃ (α : Option Lifetime) (τp τc : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (v : Value),
        X = .activatedResLoan α τp τc β τf v) ∧ BC.PathElem.deref ∉ P₂) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Γh := Env.hctx Γ Ω
  by_cases hd : BC.PathElem.deref ∈ P₂
  · /- a box on the segment: WRAP-BOX -/
    obtain ⟨Rm, R₃, C, c', hR₂, hcand⟩ := Env.actWrapKCand_m477A hwf hhw hget hQ hrK hs hc hs₁ hrN
      hs₂ hrX hj hsh hreb hno (.inr ⟨P₂, hs₂, hd⟩)
    exact .inl ⟨R₁ ++ Rm, R₃ ++ U, τ_s, C, C.toBC, c', by rw [hR₂]; simp, hs, hcand⟩
  cases X with
  | activatedResLoan α τp τc β τf v => exact .inr ⟨⟨α, τp, τc, β, τf, v, rfl⟩, hd⟩
  | activatedResBorrow α τp β τf v =>
      /- the `⊥`-wrap of the activated reserved borrow itself (index-free) -/
      have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
      have hwfc := Value.actStored_wellFormed hs hc hwfu
      have hfwf : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
      have hwN : N.toBC.WellFormed D Δ.toBC := (hs₁.read_toBC hrN).wellFormed hfwf
      obtain ⟨hfN, hJ⟩ : BC.Forgettable D Δ.toBC Γh Α' false N.toBC ∧
          ∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC Γh Α' false N' →
            BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC Γh Α' N' t := by
        rcases hj with ⟨A, rfl, hjb⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdead, hfB, hcomp⟩
        · obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD hwN hjb
          exact ⟨hfBC, fun N' _ hf' hc' => .bot rfl rfl hf' (hcA.trans hc') hwA⟩
        · exfalso
          rcases hsh with ⟨A, hA⟩ | ⟨β', τ'_p, τ'_c, hb | hb⟩
          · cases hA
          · cases hb
          · cases hb
        · exact ⟨hfB, fun N' _ hf' hc' =>
            BC.SubtypeTF.drLeaf_m410I (hcomp.wf_fwd hD hwN) hdead hcomp N' hf' hc'⟩
      obtain ⟨c', hcand⟩ := Env.actWrapIdxCore_m477A hwf hhw hget hQ hrK hs hc hs₁ hrN hs₂ hrX hd
        (fun hwC Α'' hf Α => by
          simp only [Value.toBC] at hwC hf ⊢
          exact BC.Forgettable.resBorrow_anyIndex_m382B hD hwC hf Α false)
        hfN hJ hreb
      exact .inl ⟨R₁ ++ R₂, U, τ_s, _, _, c', by simp, hs, hcand⟩
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => simp [Value.actStored] at hX

/-- **R4b is a pass step unless the stale node is an ARL below no box** (round m589A; the pass
    producer for class R4b of `Env.StaleALeft_m583`, to be called at the R4b exit of
    `fold_pass_staleA_m583` with the data it has there): the subject `M` (current frame) at
    `Q' ++ loan :: (R₁ ++ R₂ ++ loan :: S)`, the good activated node `u'` at `Q'` (content `c'`), the
    stale activated node `u` at the `SLPathFP` path `R₁ ++ R₂` of `c'` (`u`'s stored type `τ_s`), the
    descent of `c' ≤ τ_s'` judging `N` at `R₁` by Bot / Dead-Right with its rebuild, no mutable borrow
    on `N`'s continuation. Then WRAP-BOX or the wrap of `u` (an ARB) is a pass step with progress
    (`rl =`, `mb ↓`: `fold_pass_actCandR_m481A`), or `u` is an activated reserved loan reached from
    `N` along a box-free `SLPathFP` path. -/
theorem fold_pass_r4b_m589A {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q' R₁ R₂ S : PathElems} {u' c' N u : Value} {τ_s' τ_s : BC.Ty} {P₁ P₂ : BC.PathElems}
    {t : BC.Ty} {Β : BC.LftSet}
    (hπ : π_b.projs = Q' ++ .loan :: ((R₁ ++ R₂) ++ .loan :: S))
    (hQ' : root.FoldedSpineAlong Q') (hrK' : Read root Q' u') (hs' : u'.actStored = some τ_s')
    (hc' : u'.childAt .loan = some c') (hs₁ : c'.SLPathFP R₁ P₁) (hrN : Read c' R₁ N)
    (hs₂ : N.SLPathFP R₂ P₂) (hrX : Read N R₂ u) (hs : u.actStored = some τ_s)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ₀ Ω) Β N.toBC t)
    (hsh : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hrb : ∀ w' σ', BC.Ty.LoanReplaceFP c'.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Β w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q') σ' τ_s')
    (hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ ++ .loan :: S = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) :
    (∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount < Ω.openMbCount) ∨
      ((∃ (α : Option Lifetime) (τp τc : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (v : Value),
        u = .activatedResLoan α τp τc β τf v) ∧ BC.PathElem.deref ∉ P₂) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  rcases Env.r4bCandR_m589A (U := .loan :: S) hwf hhw hget hQ' hrK' hs' hc' hs₁ hrN hs₂ hrX hs hj
      hsh hrb hno with hcand | hleft
  · exact .inl (fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ hrK' hc' hcand)
  · exact .inr hleft

end BorrowCheck.LLBCA

end
