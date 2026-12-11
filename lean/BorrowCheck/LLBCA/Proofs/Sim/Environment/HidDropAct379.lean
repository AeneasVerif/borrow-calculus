module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DescentG379
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActRowsG379

@[expose] public section

/-! # V1-R4: the descent at an ACTIVATED drop (round m379B)

Proof-only. An activated drop (`Value.ActDropA_m363I`, `HidDropA363.lean`) is a site of the
descent over a sum of sites (`DescentG379.lean`): the content `c` of an activated reserved loan /
borrow `N` read at the folded-spine path `Q₀`, its re-check target `τt` (`mut_loan β τ_f` /
`&β mut (τ_f | τ_p)`) and the node's own index `ΑN = alphaAt ∅ root Q₀` (the index of `N`'s
well-formedness, where the content is checked).

* `Value.ActSite_m363I.facts_m379B`: the site's data from the node's well-formedness and validity
  (content well formed, its view typed at `τt`, `τt` well formed and valid);
* `Env.actDSite_m379B`: the site (`Q = Q₀ ++ [.loan]`, `fld = c`, `τk = τt`, `ΑK = ΑN`);
* **`Env.actSeed_m379B`**: an activated drop of a current-frame subject starts a descent at its
  site (`R = []`, the node's content against `τt` at `ΑN`; the rebuild is the identity; the walk
  facts are the drop's);
* **`Env.actDropDesc_m379B`**: hence, for any goal `G`, the hooks of the descent at the activated
  site and its four pre-dispatched cases give `G` at every activated drop. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The site's data -/

/-- **The data of an activated site**: from the node's well-formedness at `Α` and its validity,
    the content is well formed at `Α`, its view is typed at the re-check target `τt` at `Α`, and
    `τt` is well formed and valid; the node's folded spine enters its content. -/
theorem Value.ActSite_m363I.facts_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {N c : Value} {τt : BC.Ty} (h : Value.ActSite_m363I N c τt)
    (hwf : N.WellFormed D Δ Γ Α) (hal : N.AllValidLifetimes Γ) :
    c.WellFormed D Δ Γ Α ∧ c.AllValidLifetimes Γ ∧ BC.Subtype D Δ.toBC Γ Α c.toBC τt ∧
      τt.WellFormed D Δ.toBC ∧ τt.ValidLifetimes Γ ∧
      (∀ R, c.FoldedSpineAlong R → N.FoldedSpineAlong (.loan :: R)) ∧
      N.childAt .loan = some c := by
  rcases h with ⟨α, τp, τc, β, τf, rfl, rfl⟩ | ⟨α, τp, β, τf, rfl, rfl⟩
  · unfold Value.WellFormed at hwf
    obtain ⟨-, hhdr, hwfc, hty⟩ := hwf
    obtain ⟨-, hvβ, hvc, -, -, hvf⟩ := hal
    obtain ⟨-, -, -, -, hfw, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hhdr
    refine ⟨hwfc, hvc, ?_, ?_, ?_, fun R h => by simpa [Value.FoldedSpineAlong] using h,
      by simp [Value.childAt]⟩
    · have h1 : BC.Subtype D Δ.toBC Γ Α c.toBC (.mutLoan β τf) := hty
      rwa [BC.LftVar.monadLift_eq_ofOpt] at h1
    · rw [← BC.LftVar.monadLift_eq_ofOpt]
      exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, hβc⟩
    · exact BC.Ty.ValidLifetimes_mutLoan.mpr ⟨BC.LftValidV_ofOpt.mpr hvβ, hvf⟩
  · unfold Value.WellFormed at hwf
    obtain ⟨hhdr, hwfc, hty⟩ := hwf
    obtain ⟨-, hvβ, hvc, hvp, hvf⟩ := hal
    obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hhdr
    refine ⟨hwfc, hvc, ?_, ?_, ?_, fun R h => by simpa [Value.FoldedSpineAlong] using h,
      by simp [Value.childAt]⟩
    · have h1 : BC.Subtype D Δ.toBC Γ Α c.toBC (.mutBorrow β τf τp) := hty
      rwa [BC.LftVar.monadLift_eq_ofOpt] at h1
    · rw [← BC.LftVar.monadLift_eq_ofOpt]
      exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨BC.Compat.symm hpf, hwf', hwp, hβc⟩
    · exact BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨BC.LftValidV_ofOpt.mpr hvβ, hvf, hvp⟩

/-- The node of an activated drop, read at a folded-spine path of a current-frame named binding:
    its well-formedness at its own index and its validity. -/
theorem Env.actNode_wf_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root N : Value} {Q₀ : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrN : Read root Q₀ N) :
    N.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) ∧
      N.AllValidLifetimes (Env.hctx Γ Ω) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  exact ⟨Value.WellFormed.read_at_spine hrN (hs.1.bindingsWf _ hmem) hQ₀,
    (hs.1.allLive_read_hctx hrootRead).read hrN⟩

/-! ## The site and the seed -/

/-- Proof-only (round m379B): **the activated site** of a node `N` with content `c` and re-check
    target `τt`, read at the folded-spine path `Q₀` of a current-frame named binding: the content,
    its target, the node's own index. -/
noncomputable def Env.actDSite_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root N c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt) : Env.DSite_m379B D Δ Ω i where
  x := x
  root := root
  Q := Q₀ ++ [.loan]
  fld := c
  τk := τt
  ΑK := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀
  ΑV := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀
  hcur := hcur
  hget := hget
  hQ := by
    obtain ⟨hwf, hal⟩ := Env.actNode_wf_m379B hs hget hQ₀ hrN
    exact (Value.FoldedSpineAlong.append_iff_tuD hrN).mpr
      ⟨hQ₀, (hN.facts_m379B hwf hal).2.2.2.2.2.1 [] trivial⟩
  hrd := by
    obtain ⟨hwf, hal⟩ := Env.actNode_wf_m379B hs hget hQ₀ hrN
    exact hrN.append (Read.cons_iff.mpr ⟨c, (hN.facts_m379B hwf hal).2.2.2.2.2.2, .base rfl rfl⟩)
  hfwf := by
    obtain ⟨hwf, hal⟩ := Env.actNode_wf_m379B hs hget hQ₀ hrN
    have hwfc := (hN.facts_m379B hwf hal).1
    exact hwfc.toBC.toWF hwfc.toBC_closed

/-- **An activated drop starts a descent at its site** (the activated twin of round m73D's
    `Env.descSeed_m73D`): at a current-frame named binding, the drop's node read at `Q₀`, the
    descent state at the content itself (`R = []`), against the re-check target `τt` at the node's
    own index (the content typing of the node's well-formedness, trans-free; the rebuild is the
    identity), in the drop's walk context. -/
theorem Env.actSeed_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (hsp : root.FoldedSpineAlong P)
    (hdrop : Value.ActDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a) :
    ∃ (Q₀ : PathElems) (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
      (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt) (Rrest : PathElems)
      (π : List HStep_m61D) (Γw : BC.LftCtx),
      Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
        [] [] c Rrest π τt (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) Γw := by
  obtain ⟨Q₀, R', N, c, τt, π', Γk, Α', hR, hrN, hN, hsp', hΓ, -, -, hse, hns, -⟩ := hdrop
  have hD : D.WellFormed := hs.1.declsWf
  have hQ₀ : root.FoldedSpineAlong Q₀ := Value.FoldedSpineAlong.prefix_m73D (hR ▸ hsp)
  obtain ⟨hwf, hal⟩ := Env.actNode_wf_m379B hs hb hQ₀ hrN
  obtain ⟨hwfc, -, hty, htw, htv, -, -⟩ := hN.facts_m379B hwf hal
  have hcbc : c.toBC.WellFormed D Δ.toBC := hwfc.toBC.toWF hwfc.toBC_closed
  refine ⟨Q₀, N, c, τt, hQ₀, hrN, hN, R', π', Γk, .nil, .base rfl rfl,
    by simp [hR, Env.actDSite_m379B],
    hsp', hty.toTransFree hD hcbc, fun w σ' hrep hw => ?_, htw, htv, hΓ, hse, hns, trivial⟩
  rw [hrep.nil_inv_m73D]
  exact hw

/-- **The descent at an activated drop** (proved, for any goal `G`): at a real state, an activated
    drop of a current-frame subject on the folded spine gives `G`, given at its site the descent's
    hooks and its four pre-dispatched cases (a nested fold, a live reservation, a nested activated
    node — each with the descent's induction hypothesis). The hypotheses `hH`, `hfold`, `hres`,
    `hact` are asked at every activated site `S` of the binding with `S.Q` a prefix of the
    subject's path. -/
theorem Env.actDropDesc_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {G : Prop}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (hsp : root.FoldedSpineAlong P)
    (hun : u.LandNode_m62D a)
    (hdrop : Value.ActDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a)
    (hH : ∀ (Q₀ : PathElems) (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
      (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
      Env.DescHooksG_m379B false false G D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u ∧
      (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Env.DescIHLtG_m379B false false G D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
          Rrest →
        Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
          R R' M Rrest π t Αn Γw →
        (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (φ : Bool), M = .adt T n false hd τs vs ηs none φ) → G) ∧
      (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Env.DescIHLtG_m379B false false G D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
          Rrest →
        Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
          R R' M Rrest π t Αn Γw → M.HoldsLiveRes → G) ∧
      (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Env.DescIHLtG_m379B false false G D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
          Rrest →
        (∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B false false G D Δ Γ Ω i
          (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u Rrest t') →
        Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
          R R' M Rrest π t Αn Γw → M.IsActNode_m379B → G)) : G := by
  obtain ⟨Q₀, N, c, τt, hQ₀, hrN, hN, Rrest, π, Γw, hst⟩ := Env.actSeed_m379B hs hb hi hsp hdrop
  obtain ⟨hk, hfold, hres, hact⟩ := hH Q₀ N c τt hQ₀ hrN hN
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hrd : Read root P u := by
    obtain ⟨-, -, hP, hsp', -⟩ := hst
    rw [hP]
    exact (Env.actDSite_m379B hs hi hb hQ₀ hrN hN).hrd.append hsp'.read_m379B
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  exact Env.descendGI_m379B hs _ hk Rrest.length
    (fun R R' M Rr π' t Αn Γw' _ ih hst' hM => hfold R R' M Rr π' t Αn Γw' ih hst' hM)
    (fun R R' M Rr π' t Αn Γw' _ ih hst' hM => hres R R' M Rr π' t Αn Γw' ih hst' hM)
    (fun R R' M Rr π' t Αn Γw' _ ih ihT hst' hM => hact R R' M Rr π' t Αn Γw' ih ihT hst' hM)
    hun (fun hnr => Value.endNode_m73D hwfu hun hnr) _ Rrest rfl le_rfl _ τt rfl [] [] c π
    (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) Γw hst

/-! ## The rows at an activated site: DEAD-RIGHT-F and WRAP-V in the content -/

/-- **The node facts of a content node** of an activated site: its well-formedness at the content's
    index, validity, hidden lifetimes live, dead anchors, and the root's folded spine to it. -/
theorem Env.actContentNode_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root N c M : Value}
    {Q₀ R : PathElems} {τt : BC.Ty} (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀) (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt)
    (hP : c.LoanSpineAlong false R) (hread : Read c R M) :
    M.WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) c R) ∧
      M.AllValidLifetimes (Env.hctx Γ Ω) ∧ M.HiddenLive (Env.hctx Γ Ω) ∧
      M.AnchorsDead (Env.hctx Γ Ω) ∧ M.AnchorsHidden ∧ c.toBC.WellFormed D Δ.toBC ∧
      root.FoldedSpineAlong (Q₀ ++ .loan :: R) ∧ Read root (Q₀ ++ .loan :: R) M := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hwfN, halN⟩ := Env.actNode_wf_m379B hs hget hQ₀ hrN
  obtain ⟨hwfc, halc, -, -, -, hsN, hcN⟩ := hN.facts_m379B hwfN halN
  have hcR : c.FoldedSpineAlong R := Value.LoanSpineAlong.foldedSpine R hP
  have hrAll : Read root (Q₀ ++ .loan :: R) M := hrN.append (Read.cons_iff.mpr ⟨c, hcN, hread⟩)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .loan :: R⟩ M := .base hl hrAll
  have hbot : PathElem.bot ∉ Q₀ ++ .loan :: R := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2, hcR.var_bot_not_mem.2⟩
  exact ⟨Value.WellFormed.read_at_spine hread hwfc hcR, halc.read hread,
    fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη)),
    Read.anchorsDead_of_binding hs.2.1 hmem hrAll hbot,
    Read.anchorsHidden hrAll hbot (hs.2.1.2.2.2 _ root hmem), hwfc.toBC.toWF hwfc.toBC_closed,
    (Value.FoldedSpineAlong.append_iff_tuD hrN).mpr ⟨hQ₀, hsN R hcR⟩, hrAll⟩

/-- **DEAD-RIGHT-F in the content of an activated site** (proved): a mutable borrow `M` at a loan
    path of the content, related by Subtype-MutableBorrow-Dead-Right to a dead borrow type, with
    the content re-checked at the site's target for `M`'s view replaced by the target: the node
    change `M ↦ DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some M)` is a REAL step of class `toBCRewrite`
    lowering V1's 7-key (`openMbCount`). The node's forgettability is index-free (a mutable
    borrow), so the descent's index need not be LLBCα's. -/
theorem Env.actDrRow_m379B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root N c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt)
    {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Αn : BC.LftSet}
    (hpath : c.SLPathB_m82A b R R') (hread : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ σ', BC.Ty.LoanReplaceB_m82A b c.toBC R' (.mutBorrow α τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c) σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ' τt) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  obtain ⟨hnwf, halM, hHLM, hancM, -, hfwf, -, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrN hN hpath.loanSpine hread
  have hσQ := hpath.read_toBC hread
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
    rw [Value.toBC]
  rw [hCto] at hσQ
  have hwM := hσQ.wellFormed hfwf
  obtain ⟨hkf, hcf⟩ := BC.Forgettable.mutBorrow_inv hD hwM hfB
  have hfB' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R) false
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC := by
    rw [hCto]
    exact .mutBorrow rfl hkf hcf.change_alpha_inside
  have hforg := Forgettable.of_toBC hD hnwf halM rfl hfB' hHLM hancM
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hτw
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hτv
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R) := by
    unfold Value.WellFormed
    exact ⟨hpc, hβ, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  refine Env.actRow_m379B hs hcur hget hQ₀ hrN hN hpath.loanSpine hread
    (.mutBorrowDeadRight rfl hβ (.refl rfl) hforg hpc hcompT) hxwf
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halM⟩
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead],
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.dmbWrap_m119D.toK_m126D _)
    (fun c' hwP => ?_) (.inl (by simp [Value.openMbCount])) (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hpath.write_toBC hread hwP
  rw [hCto] at hrep
  exact (hreb _ (by simpa only [Value.toBC] using hrep)).toSubtype

/-- **WRAP-V in the content of an activated site** (proved): a node `N₀` at a loan path of the
    content, no `⊥` wrapper or virtual loan, related to `mut_loan ρ τ'` (`ρ` live) by
    Subtype-MutableLoan-RightForget (its two premises), with the content re-checked at the site's
    target for `N₀`'s view replaced by any subtype of the loan type: the node change
    `N₀ ↦ VML(ρ, ρ, N₀, toBC N₀, [])` is a REAL step of class `toBCRewrite` lowering V1's 7-key
    (`openMbCount` if `N₀` holds an open mutable borrow, else `openNodesA`). The inside
    forgettability is index-free, so the descent's index need not be LLBCα's. -/
theorem Env.actWrapRow_m379B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root N c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt)
    {R : PathElems} {R' : BC.PathElems} {N₀ : Value} {ρ : Lifetime} {τ' : BC.Ty}
    {Αn : BC.LftSet} (hpath : c.SLPathB_m82A b R R') (hread : Read c R N₀)
    (hnw : ¬ N₀.IsWrapA_m375B) (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn N₀.toBC τ')
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N₀.toBC)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b c.toBC R' N₀.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ' τt) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  obtain ⟨hnwf, halN, hHLN, hancN, hahN, -, -, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrN hN hpath.loanSpine hread
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfN.change_alpha_inside hHLN hancN
  have hNwf : N₀.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
  have hNal : N₀.toBC.ValidLifetimes Γh := toBC_allLive (hnwf.weak hD) halN rfl
  have hxwf : (Value.virtualMutLoan ρ ρ N₀ N₀.toBC []).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c R) := by
    unfold Value.WellFormed
    exact ⟨hnwf, .reflOld rfl, .reflOld rfl, trivial, hforg.change_alpha_inside, hNwf,
      fun _ h => by cases h⟩
  have hlt : Value.ActLt_m379B (.virtualMutLoan ρ ρ N₀ N₀.toBC []) N₀ := by
    by_cases h0 : N₀.openMbCount = 0
    · have hpos := Value.openNodesA_pos_m375B hnw
      refine .inr ⟨by simp [Value.openMbCount, h0], .inr ⟨by simp [Value.rlTrueCount],
        by simp [Value.openNodesP_m79C], by simp [Value.openNodes_m72D],
        .inr ⟨by simp [Value.foldedCnt_m81D], .inr ⟨by simp [Value.visShr_m81D], ?_⟩⟩⟩⟩
      simp only [Value.openNodesA_m363I]
      exact hpos
    · exact .inl (by simp only [Value.openMbCount]; omega)
  refine Env.actRow_m379B hs hcur hget hQ₀ hrN hN hpath.loanSpine hread
    (Subtype.virtualMutLoanRight (τ_seq := []) rfl rfl hρ (.refl rfl) hforg (.reflOld rfl)
      trivial) hxwf
    ⟨hρ, hρ, halN, hNal, fun _ h => by cases h⟩
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using ⟨hahN.anchorsDead, h⟩⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.vmlWrap_m119D.toK_m126D _)
    (fun c' hwP => ?_) hlt (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hpath.write_toBC hread hwP
  have hv : (Value.virtualMutLoan ρ ρ N₀ N₀.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ)) N₀.toBC := by
    simp [Value.toBC, latestFuture]
  rw [hv] at hrep
  exact (hreb _ _ hrep (BC.SubtypeTF.selfRecheck_fwv hkill hfN)).toSubtype

/-! ## The hooks at an activated site, and the cover of an activated drop -/

/-- A node of a `SpineToA` path that is no `⊥` node and, when it is the subject, no wrapper of
    round m72D's kind, is no wrapper of V1's 7th count. -/
theorem SpineToA_m363I.not_wrapA_m379B {N u : Value} {Rrest : PathElems} {π : List HStep_m61D}
    (hsp : SpineToA_m363I N Rrest π u) (hnb : ∀ (o : Option Value) (A : BC.Ty), N ≠ .bot o A)
    (hself : Rrest = [] → ¬ N.IsWrap_m72D) : ¬ N.IsWrapA_m375B := by
  intro hw
  cases N with
  | virtualMutLoan α₀ α v τf τs =>
      cases hsp with
      | nil => exact hself rfl trivial
  | bot o A => exact hnb o A rfl
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResLoan | box | adt
  | fnPtr | ifThenElse => exact hw.elim

/-- Proof-only (round m379B): **the in-content `⊥` row at an activated site** (the hook `bot` of the
    descent at the site, for the goal "a strict step of V1's order"): Subtype-Bot at a node of the
    content's path, against the descent's target `⊥ τ_b` at the descent's index. Open: its LLBCα
    leaf needs the node's forgettability at LLBCα's index (`inside = false` is NOT index-free —
    round m111C's `⊥` mode / round m362B's WRAP-MB at a fold site). -/
def Env.ActBotRow_m379B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (b : Bool := false) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D τ_b N.toBC → τ_b.WellFormed D Δ.toBC →
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω

/-- Proof-only (round m379B): **the Dead-Right mode meeting an activated node** at an activated
    site (the hook `hdrAct` of `Env.drOtherG_m379B`): an ARL / ARB below a conditional related to
    a dead borrow type by Dead-Right, of that type's shape, on the subject's spine path (round
    m382B: the path is passed). Open (a DMB wrap of the whole activated node is a candidate row:
    LLBCα Subtype-MutableBorrow-Dead-Right takes any forgettable node). -/
def Env.ActDrActRow_m379B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (u : Value) (b : Bool := false) : Prop :=
  ∀ (t : BC.Ty) (V : Value) (R : PathElems) (R' : BC.PathElems) (Α' : BC.LftSet)
    (Rrest : PathElems) (π : List HStep_m61D),
    V.IsActNode_m379B → SpineToA_m363I V Rrest π u → P = S.Q ++ (R ++ Rrest) →
    Env.DRModeG_m379B b D Δ Γ Ω i S t V R R' Α' →
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω

/-- **The hooks of the descent at an activated site** (proved, from the two open rows): `dr` is
    DEAD-RIGHT-F in the content (`Env.actDrRow_m379B`), `wrap` WRAP-V in the content
    (`Env.actWrapRow_m379B`), `vmlSelf` vacuous (`Env.vmlSelfG_m379B`), `drOther` the Dead-Right
    mode (`Env.drOtherG_m379B`) with `dr` and the open `Env.ActDrActRow_m379B`, `bot` the open
    `Env.ActBotRow_m379B`. -/
theorem Env.actHooks_m379B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root N c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt) {P : PathElems} {a : Lifetime}
    {u : Value} (ha : a ∈ Ω.hidden) (hspP : root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hbot : Env.ActBotRow_m379B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrN hN) P a u b)
    (hdrAct : Env.ActDrActRow_m379B D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrN hN) P u
      b) :
    Env.DescHooksG_m379B b false
      (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
      (Env.actDSite_m379B hs hcur hget hQ₀ hrN hN) P a u := by
  have hdr : Env.DRHookG_m379B b (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
      D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrN hN) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ hpath hread hβ hτw hτv hfB hcomp hreb =>
      Env.actDrRow_m379B hs hcur hget hQ₀ hrN hN hpath hread hβ hτw hτv hfB hcomp hreb
  refine ⟨hdr, fun R R' M Rrest π ρ τ' Αn hpath hread hnb _ hsp hself hρ hkill hf hreb => ?_,
    Env.vmlSelfG_m379B hs _ hspP hun, Env.drOtherG_m379B hs _ hdr ha hspP hun hdrAct,
    fun _ => hbot⟩
  exact Env.actWrapRow_m379B hs hcur hget hQ₀ hrN hN hpath hread (hsp.not_wrapA_m379B hnb hself)
    hρ hkill hf hreb

/-- **The cover of an activated drop** (proved, from the open shapes): at a real state, an
    activated drop of a hidden current-frame subject on the folded spine gives a strict step of V1's
    order, given at every activated site of the binding on the subject's path the two open rows
    of the hooks (`Env.ActBotRow_m379B`, `Env.ActDrActRow_m379B`) and the three pre-dispatched
    cases of the descent — a nested fold (G1a), a live reservation (D-RES / ACT-LIFT in content), a
    nested activated node (G1b) — each with the descent's induction hypothesis. -/
theorem Env.actDropStep_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (ha : a ∈ Ω.hidden) (hsp : root.FoldedSpineAlong P)
    (hun : u.LandNode_m62D a)
    (hdrop : Value.ActDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a)
    (hO : ∀ (Q₀ : PathElems) (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
      (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
      Env.ActBotRow_m379B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u ∧
      Env.ActDrActRow_m379B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P u ∧
      (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Env.DescIHLtG_m379B false false
          (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
          (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u Rrest →
        Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
          R R' M Rrest π t Αn Γw →
        (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (φ : Bool), M = .adt T n false hd τs vs ηs none φ) →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
      (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Env.DescIHLtG_m379B false false
          (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
          (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u Rrest →
        Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
          R R' M Rrest π t Αn Γw → M.HoldsLiveRes →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
      (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Env.DescIHLtG_m379B false false
          (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
          (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u Rrest →
        (∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B false false
          (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i
          (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u Rrest t') →
        Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u
          R R' M Rrest π t Αn Γw → M.IsActNode_m379B →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω :=
  Env.actDropDesc_m379B hs hb hi hsp hun hdrop fun Q₀ N c τt hQ₀ hrN hN =>
    have h := hO Q₀ N c τt hQ₀ hrN hN
    ⟨Env.actHooks_m379B hs hi hb hQ₀ hrN hN ha hsp hun h.1 h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ## The in-content `⊥` row by WRAP-MB (round m362B's move at an activated site) -/

/-- **WRAP-MB in the content of an activated site** (proved; round m362B's
    `Env.wrapViaMB_core_m362B` at an activated site): the descent types a content node `N` (at the
    `SLPathFP` prefix `R₁`, BC image `P₁`) `N ≤ ⊥A` at its index `Α'`, with its rebuild to the site's
    target; `C` is a mutable borrow below `N` along an `SLPathFP` segment `Rm` whose BC image `Pm`
    crosses no mutable borrow of `N`'s view. Then the node change `C ↦ ⊥(some C, toBC C)` at
    `R₁ ++ Rm` is a REAL step of class `toBCRewrite` lowering V1's 7-key (`openMbCount`): `C` is
    forgettable at its own LLBCα index (a mutable borrow: index-free), and the content re-checks by
    the rebuild at `N` fed `N.toBC[Pm ↦ ⊥ C.toBC]` (still forgettable at `Α'`). No forgettability of
    `N` at its LLBCα index is asked. -/
theorem Env.actBotRowMB_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt)
    {R₁ Rm : PathElems} {P₁ Pm : BC.PathElems} {N : Value} {A : BC.Ty} {Α' : BC.LftSet}
    {ℓc : LoanId} {αc₀ : Lifetime} {αc : Option Lifetime} {τc_0 τc : BC.Ty} {wc : Value}
    (hs₁ : c.SLPathFP R₁ P₁) (hrN : Read c R₁ N)
    (hsm : N.SLPathFP Rm Pm) (hrC : Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc))
    (hnmb : ∀ (R₁' R₂' : BC.PathElems) (a : Option BC.LftVar) (p c' : BC.Ty),
      Pm = R₁' ++ .deref :: R₂' → ¬ BC.Ty.LoanAtFP N.toBC R₁' (.mutBorrow a p c'))
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC (.bot A))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ' τt) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  set Γh := Env.hctx Γ Ω
  set C : Value := .mutBorrow ℓc αc₀ αc τc_0 τc wc
  have hCto : C.toBC = .mutBorrow αc τc wc.toBC := by simp only [C, Value.toBC]
  have hsC : c.SLPathFP (R₁ ++ Rm) (P₁ ++ Pm) := hs₁.append_m361I hrN hsm
  have hrCf : Read c (R₁ ++ Rm) C := hrN.append hrC
  obtain ⟨hnwf, halC, hHLC, hancC, -, hfwf, -, -⟩ :=
    Env.actContentNode_m379B hs hget hQ₀ hrNd hNd hsC.loanSpine hrCf
  have hLN := hs₁.read_toBC hrN
  have hwN : N.toBC.WellFormed D Δ.toBC := hLN.wellFormed hfwf
  have hLC := hsm.read_toBC hrC
  have hwC : C.toBC.WellFormed D Δ.toBC := hLC.wellFormed hwN
  obtain ⟨hfN, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hj
  obtain ⟨Α'', ins'', hfC⟩ := hLC.forgettable_m362B hD hwN hfN
  have hfC' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c (R₁ ++ Rm)) false C.toBC := by
    rw [hCto] at hfC hwC ⊢
    exact BC.Forgettable.mutBorrow_anyIndex_m361I hD hwC hfC _ _
  have hforg := Forgettable.of_toBC hD hnwf halC rfl hfC' hHLC hancC
  have hcompT : CompatType D C C.toBC := by
    unfold CompatType
    exact .refl
  have hxwf : (Value.bot (some C) C.toBC).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) c (R₁ ++ Rm)) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hwC⟩
  refine Env.actRow_m379B hs hcur hget hQ₀ hrNd hNd hsC.loanSpine hrCf
    (.bot rfl rfl (.refl rfl) hforg hcompT) hxwf (by simpa [Value.AllValidLifetimes] using halC)
    (fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead],
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (Value.MbFoldBack_m119D.botWrap_m119D.toK_m126D _)
    (fun c' hwP => ?_) (.inl (by simp [C, Value.openMbCount])) (fun hN => by simpa only [Value.FFAR] using hN)
  have hrep := hsC.write_toBC hrCf hwP
  have hbto : (Value.bot (some C) C.toBC).toBC = .bot C.toBC := by simp only [Value.toBC]
  rw [hbto] at hrep
  obtain ⟨N', hrN', hrf'⟩ := BC.Ty.LoanReplaceFP.split_m362B hLN hrep
  have hbw : (BC.Ty.bot C.toBC).WellFormed D Δ.toBC := BC.Ty.WellFormed.bot_iff.mpr hwC
  obtain ⟨-, hcN'⟩ := BC.Ty.LoanReplaceFP.wf_m348A hrN' hwN hbw (.symm (.bot rfl .refl))
  have hfN' : BC.Forgettable D Δ.toBC Γh Α' false N' :=
    BC.Forgettable.replace_m361I hD (fun _ _ => .bot rfl) hrN' hwN hnmb hfN
  have hsub : BC.SubtypeTF D Δ.toBC Γh Α' N' (.bot A) :=
    .bot rfl rfl hfN' (.trans hcA hcN') hAwf
  exact (hreb N' c'.toBC hrf' hsub).toSubtype

/-- **The in-content `⊥` row whenever a mutable borrow lies below the `⊥` node** (proved): the hook
    `bot` of the descent at an activated site, at a state whose node `N` has a mutable borrow `M`
    below it along an `SLPathFP` segment — the first such borrow is wrapped (WRAP-MB,
    `Env.actBotRowMB_m379B`). What remains of `Env.ActBotRow_m379B` is the case with no mutable
    borrow between the `⊥` node and the subject. -/
theorem Env.actBotRowOfMB_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root Nd c : Value}
    {Q₀ : PathElems} {τt : BC.Ty} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrNd : Read root Q₀ Nd) (hNd : Value.ActSite_m363I Nd c τt) {P : PathElems} {a : Lifetime}
    {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems}
    {π : List HStep_m61D} {τ_b : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B false false D Δ Γ Ω i (Env.actDSite_m379B hs hcur hget hQ₀ hrNd hNd)
      P a u R R' N Rrest π (.bot τ_b) Αn Γw)
    {R₂ : PathElems} {P₂ : BC.PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hs₂ : N.SLPathFP R₂ P₂)
    (hrM : Read N R₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  obtain ⟨hpath, hread, -, -, hsub, hreb, -⟩ := hst
  obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, -, hsm, hrC, hnmb⟩ := hs₂.firstMB_m362B hrM
  exact Env.actBotRowMB_m379B hs hcur hget hQ₀ hrNd hNd hpath hread hsm hrC hnmb hsub hreb

end BorrowCheck.LLBCA

end
