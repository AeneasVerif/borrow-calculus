module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SlrLeaf508
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassAct435
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.SubtypeAtLoanSet

/-!
# The fold pass in activated content: ACT-LIFT / SLR-DEMOTE at a live reservation (round m514B)

`reports/bc3-wB-m514.md`, item (1); crate RLS-F of `reports/bc3-wI-m510.md` (hunt 2). The
activation writes the BORROW's view into activated content, so a live `RL(true)` inside ARB / ARL
content may carry a latest future forgettable at no index: WRAP-V-RES (needs the future
forgettable) and DEMOTE / ActDEMOTE(-H) (need (D2) `v_c ≤ τ_p` at `∅`) are stuck there. The X2
crossing of the content's re-check at that reservation (`BC.SubtypeTF.resLoanLeft`'s data: the
core `v_c.toBC ≤ e` at the derivation's filtered index, `Compat`, the guard, the continuation
`mut_loan β τ_f* ≤ t`) is exactly the data of round m508I's state-independent ACT-LIFT / SLR-W
leaf `Value.slrLeaf_m508I` (INDEX-ELIM with its VGE value lift): the reservation is rewritten into
the non-dead members of the derivation index materialized as fresh visible shared loans around the
de-reserved reservation with a relaxed (VGE) content.

* `Env.PassActSlrCand_m514B`: the candidate (current frame, an activated node read along a folded
  spine, a live reservation at a loan spine of its content, X2's data at that reservation, the
  rebuild of the content's re-check from the node's).
* `fold_pass_actSlr_m514B`: the move is a step of the pass (`Env.FoldPassMove.cur`), lowering
  `rlTrueCount`, and it CARRIES R10.3 (`Env.FoldedFieldsAtEmpty`, no marker): the activated
  node's BC view is its stored type (every folded ancestor keeps its field typing) and the new
  content keeps R10.3 node by node (the VGE content: `Value.ActContentKept_m121D.ffar`).

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m514B): **the ACT-LIFT (activated SLR-DEMOTE) candidate of the fold pass**.
    In the current-frame binding `i`, the activated reserved node `u` read at the folded spine `Q`
    (content `c`, stored type `τ_s`) holds, at a loan spine `P` of its content, a live reservation
    `RL(true, ℓ, α₀, α, τ_p){v_c}{vis, β₀, β, τ_f, τs_l}`; X2's data at it — the core
    `v_c.toBC ≤ e` at the derivation's filtered index `filterLe α Αn` (ANY `Αn`), `Compat v_c e`,
    the guard `Forgettable ∅ false (&∅ mut (τ_p | e))`, the continuation
    `mut_loan β τ_f* ≤ t` at `Αn` — and the rebuild: any node whose view is below `t` at `Αn`,
    written at `P`, gives a content re-checking against `τ_s` at the node's index. -/
def Env.PassActSlrCand_m514B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root : Value) (Q : PathElems) (u c : Value) (τ_s : BC.Ty)
    (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
    (τs_l : List BC.Ty) (Αn : BC.LftSet) (e t : BC.Ty),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u ∧ u.actStored = some τ_s ∧
    u.childAt .loan = some c ∧ c.LoanSpineAlong false P ∧
    Read c P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC e ∧
    BC.Compat D v_c.toBC e ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t ∧
    ∀ n' c' : Value, Write c P n' c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn n'.toBC t →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s

/-- **ACT-LIFT in activated content is a step of the pass** (round m514B; current frame): the
    leaf `Value.slrLeaf_m508I` at the reservation (fresh wraps, VGE content); the Reorg-Subtype
    through the content (`Subtype.write_spine_at_m109C` at `Ω.loanSet`), Subtype-Activated* with
    the header kept and the rebuilt re-check (`Subtype.actSet`), the congruence to the binding
    (`Subtype.congr_of_toBC_eq_at_m109C`), the linkage from the binding's subtyping
    (`Subtype.linked`); `sim_inv` by `Env.RetargetFacts.updateCur` and
    `Env.RetargetFacts.simInvariantCur_m144A`, F‴ₕ by round m375B's node rewrite with the K-rider
    of the node (`Value.ActContentKept_m121D.node`); the write is below the activated node
    (invisible); the outer frames are kept. It lowers `rlTrueCount` and carries R10.3. -/
theorem fold_pass_actSlr_m514B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (hcand : Env.PassActSlrCand_m514B D Δ Γ₀ Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨i, x, root, Q, u, c, τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, Αn, e, t,
    hcur, hget, hQ, hrK, hs, hc, hP, hrc, hrel, hce, hfg, hcont, hreb⟩ := hcand
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes (Env.hctx Γ₀ Ω) := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hwfK : u.WellFormed D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK hwfRoot hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfK
  have hPs : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  have hNwf := Value.WellFormed.read_at_spine hrc hwfc hPs
  have hrAll : Read root (Q ++ .loan :: P) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    hrK.append (Read.cons_iff.mpr ⟨c, hc, hrc⟩)
  have hEN : EnvRead Ω ⟨i, Q ++ .loan :: P⟩ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    .base hl hrAll
  have hNal := halRoot.read hrAll
  have hNhl : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).HiddenLive
      (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.bot_not_mem, hPs.bot_not_mem⟩
  have hcAD : v_c.AnchorsDead (Env.hctx Γ₀ Ω) := by
    have h := Read.anchorsDead_of_binding (Γ' := Env.hctx Γ₀ Ω) hhw hmem hrAll hbot
    simpa [Value.AnchorsDead] using h
  /- the leaf: fresh wraps around the de-reserved reservation with a VGE content -/
  obtain ⟨L, v_c', -, -, hleaf, hwwf, hwal, hXw, -, -, hkeep⟩ :=
    Value.slrLeaf_m508I hD hNwf hNal hNhl hcAD hEN.loanSet_subset hrel hce hfg hcont
  obtain ⟨hkeptN, hancN, hrider, -, hrlN⟩ := Value.ActContentKept_m121D.node (ℓ := ℓ)
    (α₀ := α₀) (α := α) (β₀ := β₀) (β := β) (τ_p := τ_p) (τ_f := τ_f) (vis := vis) (τs := τs_l)
    L hkeep
  have hffN : ∀ Γ' : BC.LftCtx, (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).FFAR D Δ Γ' →
      (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)).FFAR D Δ Γ' :=
    fun Γ' hN => (Value.FFAR.shrWrap_m490B L).mpr (by
      simp only [Value.FFAR] at hN ⊢
      exact hkeep.ffar _ hN)
  have hnoPin : ∀ (H : Lifetime → Prop) (U : PathElems) (ℓ' : LoanId) (α₀' b' : Lifetime)
      (τ0 τp : BC.Ty) (w : Value),
      Read (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)) U
        (.mutBorrow ℓ' α₀' (some b') τ0 τp w) →
      ¬ (Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)).PinnableAlong
        H U := by
    have key : ∀ (Ls : List (LoanId × Option Lifetime)) (H : Lifetime → Prop) (U : PathElems)
        (ℓ' : LoanId) (α₀' b' : Lifetime) (τ0 τp : BC.Ty) (w : Value),
        Read (Value.shrWrap_m117C Ls (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)) U
          (.mutBorrow ℓ' α₀' (some b') τ0 τp w) →
        ¬ (Value.shrWrap_m117C Ls (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l)).PinnableAlong
          H U := by
      intro Ls
      induction Ls with
      | nil =>
          intro H U ℓ' α₀' b' τ0 τp w hrU hpal
          cases U with
          | nil => cases Read.det (.base rfl rfl) hrU
          | cons e U' =>
              exact hpal [] e U' (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l) rfl
                (.base rfl rfl) (by simp [Value.PinBlocks])
      | cons p L' ih =>
          intro H U ℓ' α₀' b' τ0 τp w hrU hpal
          cases U with
          | nil => cases Read.det (.base rfl rfl) hrU
          | cons e U' =>
              obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hrU
              cases e with
              | loan =>
                  simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact ih H U' ℓ' α₀' b' τ0 τp w hdU (Value.PinnableAlong.suffix_of_read
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩) hpal)
              | var | deref | cycle | bot | field _ | ifThenElse =>
                  simp [Value.shrWrap_m117C, Value.childAt] at hd
    exact key L
  generalize Value.shrWrap_m117C L (.resLoan false ℓ α₀ none τ_p v_c' vis β₀ β τ_f τs_l) = n'
    at hleaf hwwf hwal hXw hkeptN hancN hrider hrlN hffN hnoPin
  /- the writes -/
  obtain ⟨c', hwP⟩ := read_write_exists hrc n'
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hre := hreb n' c' hwP hXw
  obtain ⟨-, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  /- the Reorg-Subtype and the structural invariants -/
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hsubf : Subtype D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) Ω.loanSet
      c c' :=
    Subtype.write_spine_at_m109C hD P hP (fun h => by cases h) hwfc hrc hwP hrf.loanSet_subset
      hleaf
  have hwfc' : c'.WellFormed D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwfc (hwfc.subtype (hHL := hHLf) hD hsubf) hwwf
  have hwfK' := Value.WellFormed.actSet hs hwfK hwfc' hre
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ (Env.hctx Γ₀ Ω) ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset (Subtype.actSet hs hc hwfK hsubf hre)
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll hwal
  obtain ⟨hmbOut, hsbOut⟩ := hs'.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (hwAll.acKept hrAll hbot (Value.ACKept.of_anchors hancN))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hreorg : Reorg D Δ Γ₀ Ω Γ₀ (Ω.update i out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK hto
  have htoE : (Ω.update i out).toBC = Ω.toBC := Env.toBC_update_of_toBC hl hto'
  have hhid : (Ω.update i out).hidden = Ω.hidden := hb.hidden_eq
  have hancE : (Ω.update i out).anchors = Ω.anchors := hb.anchors_eq
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hkeptN
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  /- the write is below the activated node: invisible, on a folded spine -/
  obtain ⟨-, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hrc₀ : Read root (Q ++ [.loan]) c := hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hnvQ : ¬ root.VisibleAlong (Q ++ [.loan]) := fun hvis => by
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  have hnvAll : ¬ root.VisibleAlong (Q ++ .loan :: P) := by
    have h' := Value.not_visibleAlong_ext_m77B hrc₀ hnvQ P
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'
  have huP : u.FoldedSpineAlong (.loan :: P) := by
    cases u with
    | activatedResLoan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hPs
    | activatedResBorrow =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hPs
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, huP⟩
  /- F‴ₕ of the target -/
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hcur hget (fun a => by rw [hhid]) (fun p => by rw [hancE]) hsp
      (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll hnvAll R') hrAll hwAll
      hrider
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).writeOfSub_m216A hget hrAll hwAll hhid
        (fun p => by rw [hancE])
        fun U ℓ' α₀' b' τ0 τp w hmU hal _ _ =>
          absurd (Value.PinnableAlong.suffix_of_read hwAll.readback hal)
            (hnoPin _ U ℓ' α₀' b' τ0 τp w hmU))
  /- the visible dead pins: nothing below the activated node is visible -/
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  /- the caller-frame facts: the write is below the activated node -/
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvAll) hsp.var_bot_not_mem.1
      hrider.2
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  /- R10.3: the activated node keeps its BC view; the new content keeps R10.3 node by node -/
  have hFF : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω →
      Env.FoldedFieldsAtEmpty D Δ Γ₀ [] (Ω.update i out) := fun hff =>
    hff.actContentWrite_m487A hget hrK hwK hs hc
      (fun hcf => hcf.write_spine hP hwP (hffN _ (hcf.read hrc)))
      (Env.hctx_eq_of_hidden_anchors_m487A hhid hancE)
  /- the decrease -/
  have hrl : (Ω.update i out).rlTrueCount < Ω.rlTrueCount := by
    have h2 : (Ω.update i out).rlTrueCount +
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).rlTrueCount =
        Ω.rlTrueCount + n'.rlTrueCount :=
      EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll) (.base hl hwAll rfl)
    omega
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancE], hfr⟩
  exact ⟨_, ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancE], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancE])).toX hL,
    .single_move h0 (.cur hout), .inl hFF⟩, hrl⟩

end BorrowCheck.LLBCA

end
