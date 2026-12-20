module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassAct435
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNUnfold477
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassWAcc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFFNorm574

/-!
# The fold pass's activated chain walk (round m481A)

The pass twin of the End exit's activated chain walk (`Env.exitLiveWalk_actChainAt_m477A`,
`reports/bc3-wA-m477.md`), `reports/bc3-wA-m481.md` item (1). Three current-frame moves of the pass
inside the content of an activated reserved node (the outer frames are kept: `Env.FoldPassMove.cur`):

* `fold_pass_actWrapR_m481A` — the activated `⊥`-wrap at an (R) candidate
  (`Env.ActWrapCandR_m230I`: the content re-checks against the stored type) with NO kept-form
  clause (K) and no side clause: in the current frame the retarget data is
  `Env.RetargetFacts.updateCur`, `sim_inv` by `Env.RetargetFacts.simInvariantCur_m144A`, F‴ₕ by
  round m119D's transport with the `⊥`-wrap rider. One open mutable borrow fewer.
* `fold_pass_actNorm_m481A` — ActNORM of the pass's subject through the activated node
  (`Env.ActNormData_m433A`: the content with the subject NORMED re-checks); unlike the End exit,
  the pass needs neither the subject's full form nor a revealable path (in the current frame
  `Env.ActNormStep` asks neither; F‴ₕ by the NORM rider `Value.MbFoldBack_m119D.mutBorrowNone_m203A`).
  The subject is left dead, invisible and pinnable: the pass's progress.
* `fold_pass_actUnfold_m481A` — ActNUNFOLD (`Env.PassActUnfold_m481A`: the End exit's
  `Env.ActNestedUnfoldStep_m477A` without its (CF) and no-fake-loan clauses, which only the exit's
  carries read). Both counts kept.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The pass's activated `⊥`-wrap at an (R) candidate, current frame -/

/-- **The activated `⊥`-wrap at an (R) candidate is a step of the pass** (round m481A; current
    frame; the pass twin of `Env.exitLiveWalk_actCandR_cur_m230I`): the node `n` at the loan spine
    `P` of the content `c` of the activated node `u` read at the folded spine `Q` of the
    current-frame binding `i`, whose `⊥`-wrap re-checks the content against `u`'s stored type
    (`Env.ActWrapCandR_m230I`) and which holds a mutable borrow off a `⊥`, is wrapped. The step is
    an `Env.ActWrapStep` (Reorg-Subtype); `sim_inv` by `Env.RetargetFacts.updateCur` and
    `Env.RetargetFacts.simInvariantCur_m144A` (no (K): the outer frames are untouched), F‴ₕ by
    `Env.FksViewHidUnprot_m112D.rewrite_m119D` with the `⊥`-wrap rider. It lowers `openMbCount` and
    keeps `rlTrueCount`. -/
theorem fold_pass_actWrapR_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {u c c' : Value} {τ_s : BC.Ty} {P : PathElems} {n : Value} {τ_b : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hcand : Env.ActWrapCandR_m230I D Δ Γ₀ Ω root Q c τ_s P n τ_b c')
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount < Ω.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  obtain ⟨hP, hrc, hwP, hforg, hcomp, hτb, hre⟩ := hcand
  have hwfK : u.WellFormed D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hnwf := Value.WellFormed.read_at_spine hrc (Value.actStored_wellFormed hs hc hwfK)
    (Value.LoanSpineAlong.foldedSpine P hP)
  have hA : Env.ActWrapStep D Δ Γ₀ i Ω (Ω.update i out) :=
    ⟨x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc, hwP,
      hnwf, hforg, hcomp, hτb, hre, rfl⟩
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hancEq⟩ :=
    hA.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨hrAll, hwAll, hru, hwu, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.actStored_toBC hs c')
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact Write.resKept_wrap hwu hru
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  /- F‴ₕ: the `⊥`-wrap rider at the folded spine `Q ++ .loan :: P`, invisible below `u` -/
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  have hsK : u.FoldedSpineAlong (.loan :: P) := by
    cases u with
    | activatedResBorrow =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hPf
    | activatedResLoan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hPf
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hsK⟩
  have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hctK.visibleChildAt_none] at hd
    cases hd
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewrite_m119D hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hcur hget (fun a => by rw [hhid]) (fun p => by rw [hancEq]) hsp hnvR hrAll hwAll
      (Value.MbFoldBack_m119D.botWrap_m119D.toLe_m121D.toK_m126D _)
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).writeBlocker
        (EnvWrite.base (π := ⟨i, Q ++ .loan :: P⟩) hl hwAll rfl)
        (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
        (fun a => by rw [hhid]) (fun p => by rw [hancEq]))
  /- the visible dead pins and the caller-frame facts: nothing below `u` is visible -/
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  have hvar : PathElem.var ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hQ.var_not_mem, by simp, hPf.var_not_mem⟩
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvR) hvar
      (fun _ _ _ h => Read.bot_var h)
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, hvR⟩ := hmb
  have hb' : PathElem.bot ∉ Q ++ .loan :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.bot_not_mem', hPf.bot_not_mem'⟩
  have hvQ : root.NoVmlAlong (Q ++ .loan :: P) :=
    (Value.FoldedSpineAlong.noVml hQ).append hrK
      (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; simp [Value.actStored] at hs) hc
        (Value.FoldedSpineAlong.noVml hPf))
  have hrk : Env.RlKept Ω (Ω.update i out) :=
    ⟨⟨i, Q ++ .loan :: P⟩, n, _, .base hl hrAll, .base hl hwAll rfl, .inl ⟨τ_b, rfl⟩⟩
  exact ⟨Ω.update i out, ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr,
      fun _ _ _ hL _ _ _ =>
        (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
      .single_move h0 (.cur hout),
      .inl fun hff => hff.actContentWrite_m487A hget hrK hwK hs hc
        (fun hcf => hcf.write_spine hP hwP (by simpa only [Value.FFAR] using hcf.read hrc))
        (Env.hctx_congr (fun a => by rw [hhid]) fun q => by rw [hancEq])⟩, hrk.rl_eq_m435A,
    Env.openMbCount_update_lt hget (Write.openMbCount_wrap_lt hwAll hrAll hb' hvQ hR hbR hvR)⟩

/-- **An (R) candidate on the subject's path is a step of the pass** (round m481A; current frame):
    an (R) candidate (`Env.ActHasCandRAt_m230I`) at a prefix of the subject's path below the
    activated node `u` read at `Q` gives `fold_pass_actWrapR_m481A` (the wrapped node holds the
    subject, off a `⊥`). -/
theorem fold_pass_actCandR_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {Q P' : PathElems} {u c : Value} (hπ : π_b.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hc : u.childAt .loan = some c) (hcand : Env.ActHasCandRAt_m230I D Δ Γ₀ Ω root Q u c P') :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨P, S, τ_s, n, τ_b, c', hPS, hs, hcand⟩ := hcand
  have hproj : π_b.projs = (Q ++ .loan :: P) ++ S := by
    rw [hπ, hPS]
    simp
  have hpa' : root.PinAlong ((Q ++ .loan :: P) ++ S) := hproj ▸ hpa
  have hrr' : Read root ((Q ++ .loan :: P) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hproj ▸ hrr
  have hQ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix_of_append Q (by
      simpa only [List.append_assoc, List.cons_append] using hpa'))
  have hrn : Read root (Q ++ .loan :: P) n := hrK.append (Read.cons_iff.mpr ⟨c, hc, hcand.2.1⟩)
  have hbS : PathElem.bot ∉ S := fun hb => hpa'.bot_not_mem (List.mem_append_right _ hb)
  exact fold_pass_actWrapR_m481A hinv hdvp hcur hget hQ hrK hs hc hcand
    ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w, Read.down_m18 hrn hrr', hbS, (Value.PinAlong.noVml hpa').drop hrn⟩

/-! ### ActNORM of the pass's subject through an activated node, current frame -/

/-- **ActNORM of the subject is a step of the pass** (round m481A; current frame; the pass twin of
    `Env.exitLiveWalk_actNormAt_m433A`): the subject `M = MB(ℓ, α₀, α, …, w)` at the loan spine
    `P'` of the content `c` of the activated node `u` read at `Q`, the content with `M` NORMED
    re-checking against `u`'s stored type (`Env.ActNormData_m433A`). The write is a Reorg-Subtype
    (the proof of `Env.ActNormStep.reorg`, which reads neither its (CF) nor its outer clauses);
    `sim_inv` by `Env.RetargetFacts.updateCur` / `Env.RetargetFacts.simInvariantCur_m144A`, F‴ₕ by
    the NORM rider (`Value.MbFoldBack_m119D.mutBorrowNone_m203A`). No full form of `M` is asked:
    the pass's current-frame NORM re-checks the container only. Both counts are kept and `M` is
    left dead, invisible and pinnable. -/
theorem fold_pass_actNorm_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b)
    {Q P' : PathElems} {u c : Value} (hπ : π_b.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hc : u.childAt .loan = some c)
    (hdat : Env.ActNormData_m433A D Δ Γ₀ Ω root Q u c P' ℓ α₀ τ_p_0 τ_p w) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount = Ω.openMbCount ∧ EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
      ¬ Ω_n.VisiblePath π_b ∧ Ω_n.PinnablePath α₀ π_b := by
  obtain ⟨τ_s, c', hs, hP, hwP, hre⟩ := hdat
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpa' : root.PinAlong (Q ++ .loan :: P') := hπ ▸ hpa
  have hQ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix (B := .loan :: P') hpa')
  have hrc : Read c P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨y, hy, hyr⟩ := hr.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  obtain ⟨hrAll, hwAll, hru, hwu, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  set Γh := Env.hctx Γ₀ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK : u.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hcwf := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine P' hP)
  /- the Reorg-Subtype (the proof of `Env.ActNormStep.reorg`) -/
  have hrootRead : EnvRead Ω ⟨π_b.pos, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨π_b.pos, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨π_b.pos, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c c' := fun Λ' hΛ' =>
    Subtype.write_spine hD P' hP (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun _ _ =>
        .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) (.reflOld rfl) (.refl rfl)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK c P') := by
    obtain ⟨-, h2⟩ := hcwf
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h2⟩
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hnwf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    obtain ⟨h1, -, h3, h4, h5⟩ := halRoot.read hrAll
    exact ⟨h1, BC.LftValid_none, h3, h4, h5⟩)
  have hrcE : EnvRead Ω ⟨π_b.pos, Q ++ .loan :: P'⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl hrAll
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_norm (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_norm (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll ⟨id, id⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hreorg : Reorg D Δ Γ₀ Ω Γ₀ (Ω.update π_b.pos out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have htoE : (Ω.update π_b.pos out).toBC = Ω.toBC :=
    Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto)
  have hhid : (Ω.update π_b.pos out).hidden = Ω.hidden := hb.hidden_eq
  have hancEq : (Ω.update π_b.pos out).anchors = Ω.anchors := hb.anchors_eq
  /- the retarget data and `sim_inv` -/
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact hwu.resKept_of fun r' hr'' x hx => by
      obtain rfl := hr''.det hru
      simpa [Value.resFalseLoans] using hx
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  have hPf : c.FoldedSpineAlong P' := Value.LoanSpineAlong.foldedSpine P' hP
  have hsK : u.FoldedSpineAlong (.loan :: P') := by
    cases u with
    | activatedResBorrow =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hPf
    | activatedResLoan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hPf
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: P') :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hsK⟩
  have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P') := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hctK.visibleChildAt_none] at hd
    cases hd
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update π_b.pos out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewrite_m119D hp2 hp2V (Value.WellFormed.cons_hidden hD hwfRoot) hcur hget
      (fun a => by rw [hhid]) (fun p => by rw [hancEq]) hsp hnvR hrAll hwAll
      (Value.MbFoldBack_m119D.mutBorrowNone_m203A.toK_m126D _)
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update π_b.pos out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).sameChild_m216A hget hrAll hwAll
        (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid (fun p => by rw [hancEq]))
  /- the visible dead pins and the caller-frame facts: nothing below `u` is visible -/
  have hewQ : EnvWrite Ω ⟨π_b.pos, Q⟩ (u.actSet c') (Ω.update π_b.pos out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update π_b.pos out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvR) hsp.var_bot_not_mem.1
      (fun _ _ _ h => Read.mutBorrow_var h)
  have hout : (Ω.update π_b.pos out).outFrames = Ω.outFrames :=
    Env.outFrames_update_of_lt Ω π_b.pos out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update π_b.pos out) :=
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  /- the counts, and the subject left dead, invisible, pinnable -/
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨π_b.pos, Q ++ .loan :: P'⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  simp only [Value.rlTrueCount] at hrl
  have hmbW := hwAll.openMbCount_add hrAll hsp.var_bot_not_mem.2 hsp.noVml
  simp only [Value.openMbCount] at hmbW
  have hl' : (Ω.update π_b.pos out).lookup π_b.pos = some out := Env.lookup_update_self hl
  have hget' : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  refine ⟨Ω.update π_b.pos out, ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancEq], hfr,
      fun _ _ _ hL _ _ _ =>
        (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
      .single_move h0 (.cur hout),
      .inl fun hff => hff.actContentWrite_m487A hget hrK hwK hs hc
        (fun hcf => hcf.write_spine hP hwP (by simpa only [Value.FFAR] using hcf.read hrc))
        (Env.hctx_congr (fun a => by rw [hhid]) fun q => by rw [hancEq])⟩,
    by omega, Env.openMbCount_update_eq hget (by omega),
    ?_, ?_, ?_⟩
  · exact .base hl' (by rw [hπ]; exact hwAll.readback)
  · rintro ⟨x', v', hv', hvis⟩
    rw [hget'] at hv'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
    have hvis' : out.VisibleAlong (Q ++ .loan :: P') := hπ ▸ hvis
    have hu := ((Read.visibleAlong_append hwK.readback _).mp hvis').2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hctK'.visibleChildAt_none] at hd
    cases hd
  · obtain ⟨x', root', hget₀, hpal⟩ := hpin
    rw [hget] at hget₀
    cases hget₀
    refine ⟨x, out, hget', ?_⟩
    rw [Env.chain_congr hhid hancEq]
    rw [hπ] at hpal ⊢
    exact hwAll.pinnableAlong_leaf hpal

/-! ### ActNUNFOLD as a pass step, current frame -/

/-- Proof-only (round m481A): **ActNUNFOLD in the pass** — the End exit's
    `Env.ActNestedUnfoldStep_m477A` without its (CF) and no-fake-loan clauses (read only by the
    exit's carries): in the current-frame binding `i`, the activated node `u₀` read at `Q` along a
    folded spine holds, at a loan spine `S` of its content `c₀`, an unanchored existential-free
    fold, unfolded in place; `u₀`'s content re-checks against its stored type. -/
def Env.PassActUnfold_m481A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
    (S : PathElems) (T : String) (n : Nat) (h : AdtHeader) (τs : List BC.Ty) (vs : List Value)
    (φ : Bool) (T_d : BC.TypeDecl),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u₀ ∧ Write root Q (u₀.actSet c₀') out ∧
    u₀.actStored = some τ_s ∧ u₀.childAt .loan = some c₀ ∧
    u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c₀.LoanSpineAlong false S ∧
    Read c₀ S (.adt T n false (some h) τs vs [] none φ) ∧
    Write c₀ S (.adt T n true none τs vs [] none false) c₀' ∧
    D.HasTypeDecl T T_d ∧ T_d.ctorExists n = [] ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀'.toBC τ_s ∧
    i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out

/-- **The pass's ActNUNFOLD is a `Reorg-Subtype`** (the proof of
    `Env.ActNestedUnfoldStep_m477A.reorg`, which reads neither (CF) nor the no-fake-loan clause). -/
theorem Env.PassActUnfold_m481A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.PassActUnfold_m481A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, hQ, hrK, hwK,
    hs, hc, hwfK, hS, hrc, hwP, hT, hex, hre₀, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c₀ :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c₀, hc, .base rfl rfl⟩)
  have hHLf : c₀.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c₀.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hleafWf₀ := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine S hS)
  obtain ⟨αs, θ⟩ := hd
  have hleafWf := Value.WellFormed.unfoldNode hD hleafWf₀
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c₀ c₀' := fun Λ' hΛ' =>
    Subtype.write_spine hD S hS (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun _ _ => Subtype.nunfold_m464I hT hex
  have hwff' : c₀'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hwfK' : (u₀.actSet c₀').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre₀
  have hto : (u₀.actSet c₀').toBC = u₀.toBC := Value.actStored_toBC hs c₀'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre₀) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    obtain ⟨-, -, -, h4, h5⟩ := halRoot.read hrAll
    exact ⟨h4, h5⟩)
  have hrcE : EnvRead Ω ⟨i, Q ++ .loan :: S⟩ (.adt T n false (some (αs, θ)) τs vs [] none φ) :=
    .base hl hrAll
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_adt_any_m468A (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_adt_any_m468A (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll ⟨id, id⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **ActNUNFOLD is a step of the pass** (round m481A; current frame; the pass twin of the End
    exit's cascade kind 12): as `fold_pass_syncA_m435A`, the retarget data by
    `Env.RetargetFacts.updateCur`, F‴ₕ by `Env.FksViewHidUnprot_m112D.rewriteNV_m375B` with the
    nested-unfold rider `Value.MbFoldBack_m119D.unfold_m119D` (the fold hides nothing). It keeps
    `rlTrueCount` and `openMbCount`. -/
theorem fold_pass_actUnfold_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.PassActUnfold_m481A D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hancEq⟩ :=
    h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, hQ, hrK, hwK, hs, hc,
    -, hS, hrc, hwP, -, -, -, hcur, rfl⟩ := h
  obtain ⟨hrAll, hwAll, hru, hwu, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact hwu.resKept_of fun r' hr'' x hx => by
      obtain rfl := hr''.det hru
      simpa [Value.resFalseLoans] using hx
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  have hrc₀ : Read root (Q ++ [.loan]) c := hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hnvQ : ¬ root.VisibleAlong (Q ++ [.loan]) := fun hvis => by
    obtain ⟨e, he, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    rw [Value.actStored_visibleChildAt hs] at he
    cases he
  have hnvAll : ¬ root.VisibleAlong (Q ++ .loan :: S) := by
    have h' := Value.not_visibleAlong_ext_m77B hrc₀ hnvQ S
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'
  have hcS : c.FoldedSpineAlong S := Value.LoanSpineAlong.foldedSpine S hS
  have huS : u.FoldedSpineAlong (.loan :: S) := by
    cases u with
    | activatedResLoan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcS
    | activatedResBorrow =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcS
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: S) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, huS⟩
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hcur hget (fun a => by rw [hhid]) (fun p => by rw [hancEq]) hsp
      (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll hnvAll R') hrAll hwAll
      (Value.MbFoldBack_m119D.unfold_m119D.toK_m126D _)
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).sameChild_m216A hget hrAll hwAll
        (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (fun _ h => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h)
        (fun _ _ _ _ _ _ he => by cases he) hhid (fun p => by rw [hancEq]))
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvAll) hsp.var_bot_not_mem.1
      Value.MbFoldBack_m119D.unfold_m119D.2
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  simp only [Value.rlTrueCount] at hrl
  have hmbW := hwAll.openMbCount_add hrAll hsp.var_bot_not_mem.2 hsp.noVml
  have hmbE := Env.openMbCount_update_add_m282B hget out
  simp only [Value.openMbCount] at hmbW
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
    .single_move h0 (.cur hout),
    .inl fun hff => hff.actContentWrite_m487A hget hrK hwK hs hc
      (fun hcf => hcf.write_spine hS hwP (hcf.read hrc).unfoldNode_m487A)
      (Env.hctx_congr (fun a => by rw [hhid]) fun q => by rw [hancEq])⟩, by omega, by omega⟩

/-! ### ActNRAISE as a pass step (P-RELAX in activated content), current frame -/

/-- Proof-only (round m481A, item (2) of `reports/bc3-wA-m481.md`): **ActNRAISE in the pass** — a
    P-RELAX of a folded value directly in activated content: in the current-frame binding `i`, the
    activated node `u₀` read at `Q` along a folded spine holds, at a loan spine `S` of its content
    `c₀`, an unanchored fold `K` whose header `(αs, τs)` is rewritten to `(αs', τs')` by P-RELAX's
    header data (`Env.RelaxHeaderData`, at `K`'s LLBCα index), the new header's arguments valid;
    `u₀`'s content re-checks against its stored type. -/
def Env.PassActRelax_m481A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u₀ c₀ c₀' : Value) (τ_s : BC.Ty)
    (S : PathElems) (T : String) (n : Nat) (αs αs' : List (Option Lifetime)) (θ : BC.Ty)
    (τs τs' : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u₀ ∧ Write root Q (u₀.actSet c₀') out ∧
    u₀.actStored = some τ_s ∧ u₀.childAt .loan = some c₀ ∧
    u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c₀.LoanSpineAlong false S ∧
    Read c₀ S (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧
    Write c₀ S (.adt T n false (some (αs', θ)) τs' vs ηs none φ) c₀' ∧
    D.HasTypeDecl T T_d ∧
    Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀ S)
      T T_d n αs αs' τs τs' ηs ∧
    (∀ a ∈ αs', BC.LftValid (Env.hctx Γ Ω) a) ∧ (∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ Ω)) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c₀'.toBC τ_s ∧
    i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out

/-- **The pass's ActNRAISE is a `Reorg-Subtype`** (`Env.PassActUnfold_m481A.reorg` with the leaf of
    P-RELAX, `Subtype.relaxFoldedHeaderData`). -/
theorem Env.PassActRelax_m481A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.PassActRelax_m481A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget,
    hQ, hrK, hwK, hs, hc, hwfK, hS, hrc, hwP, hT, hdata, hαval, hτval, hre₀, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c₀ :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c₀, hc, .base rfl rfl⟩)
  have hHLf : c₀.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c₀.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hleafWf₀ := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine S hS)
  obtain ⟨hsubL, hleafWf⟩ := Subtype.relaxFoldedHeaderData hD hT hdata hleafWf₀
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c₀ c₀' := fun Λ' hΛ' =>
    Subtype.write_spine hD S hS (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hsubL Λ''
  have hwff' : c₀'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hwfK' : (u₀.actSet c₀').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre₀
  have hto : (u₀.actSet c₀').toBC = u₀.toBC := Value.actStored_toBC hs c₀'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre₀) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    obtain ⟨-, -, h3, h4, h5⟩ := halRoot.read hrAll
    exact ⟨hαval, hτval, h3, h4, h5⟩)
  have hrcE : EnvRead Ω ⟨i, Q ++ .loan :: S⟩ (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    .base hl hrAll
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_adt_any_m468A (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_adt_any_m468A (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll ⟨id, id⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **ActNRAISE is a step of the pass** (round m481A; current frame; as
    `fold_pass_actUnfold_m481A`, F‴ₕ with the nested header-retarget rider
    `Value.MbFoldBack_m119D.retarget_m119D`). It keeps `rlTrueCount` and `openMbCount`. -/
theorem fold_pass_actRelax_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.PassActRelax_m481A D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hancEq⟩ :=
    h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget, hQ,
    hrK, hwK, hs, hc, -, hS, hrc, hwP, -, -, -, -, -, hcur, rfl⟩ := h
  obtain ⟨hrAll, hwAll, hru, hwu, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact hwu.resKept_of fun r' hr'' x hx => by
      obtain rfl := hr''.det hru
      simpa [Value.resFalseLoans] using hx
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  have hrc₀ : Read root (Q ++ [.loan]) c := hrK.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hnvQ : ¬ root.VisibleAlong (Q ++ [.loan]) := fun hvis => by
    obtain ⟨e, he, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    rw [Value.actStored_visibleChildAt hs] at he
    cases he
  have hnvAll : ¬ root.VisibleAlong (Q ++ .loan :: S) := by
    have h' := Value.not_visibleAlong_ext_m77B hrc₀ hnvQ S
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'
  have hcS : c.FoldedSpineAlong S := Value.LoanSpineAlong.foldedSpine S hS
  have huS : u.FoldedSpineAlong (.loan :: S) := by
    cases u with
    | activatedResLoan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcS
    | activatedResBorrow =>
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact hcS
    | _ => simp [Value.actStored] at hs
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: S) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, huS⟩
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hcur hget (fun a => by rw [hhid]) (fun p => by rw [hancEq]) hsp
      (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll hnvAll R') hrAll hwAll
      (Value.MbFoldBack_m119D.retarget_m119D.toK_m126D _)
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).sameChild_m216A hget hrAll hwAll
        (fun e => by cases e with | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
        (fun _ h => h)
        (fun _ _ _ _ _ _ he => by cases he) hhid (fun p => by rw [hancEq]))
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (u.actSet c') (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvAll) hsp.var_bot_not_mem.1
      Value.MbFoldBack_m119D.retarget_m119D.2
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  simp only [Value.rlTrueCount] at hrl
  have hmbW := hwAll.openMbCount_add hrAll hsp.var_bot_not_mem.2 hsp.noVml
  have hmbE := Env.openMbCount_update_add_m282B hget out
  simp only [Value.openMbCount] at hmbW
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancEq], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
    .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩, by omega, by omega⟩

/-! ### The activated node judgement as pass candidates -/

/-- **A node judgement of the activated descent, as candidates** (round m481A; the state-level
    twin of `Env.exitLiveWalk_actNodeJAt_m473A`, no walk): the node `N` at the `SLPathFP` prefix `R₁`
    of the content `c` of the activated node `u` read at the folded spine `Q` (stored type `τ_s`),
    typed by a node judgement of the tracked descent of `c ≤ τ_s` with its rebuild, the path `P`
    reaching below `N` along `R₂`:
    * RightForget at a live region (a lifetime of `τ_s`): the WRAP-V candidate of `N`
      (`Env.ActWrapVAnyCand_m433A`);
    * Subtype-Bot / Dead-Right with a mutable borrow on `N`'s segment along `R₂`: the (R)
      candidate at the first one (`Env.actWrapViaMB_coreJ_m473A`; `Env.ActHasCandRAt_m230I`);
    otherwise the judgement is Bot / Dead-Right with no mutable borrow on `N`'s segment. -/
theorem Env.actNodeJCand_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {P Q R₁ R₂ : PathElems} {u c N : Value} {τ_s : BC.Ty}
    {P₁ : BC.PathElems} {t : BC.Ty} {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hπ : P = Q ++ .loan :: (R₁ ++ R₂))
    (hQ₀ : root.FoldedSpineAlong Q) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hs₁ : c.SLPathFP R₁ P₁) (hrN : Read c R₁ N)
    (hρs : ∀ (ρ : Option Lifetime) (τ' : BC.Ty), t = .mutLoan (BC.LftVar.ofOpt ρ) τ' →
      t.lifetimes ⊆ τ_s.lifetimes)
    (htw : ((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c) ∨
      ∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ') → t.WellFormed D Δ.toBC)
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t)
    (hrb : ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC P₁ N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ' τ_s) :
    Env.ActWrapVAnyCand_m433A D Δ Γ Ω root P ∨
      Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c (R₁ ++ R₂) ∨
      ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
        ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
          (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
          R₂ = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hcwf : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  /- the WRAP-MB route, given a mutable borrow on `N`'s segment and the node's leaf -/
  have hwrap : ∀ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
      (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
      R₂ = Rm ++ R₃ → N.SLPathFP Rm Pm → Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc) →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N.toBC →
      (∀ N', N'.WellFormed D Δ.toBC → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false N' →
        BC.Compat D N.toBC N' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N' t) →
      Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c (R₁ ++ R₂) := by
    intro Rm R₃ Pm ℓc αc₀ αc τc_0 τc wc hR₂ hsm hrC hfN hJ
    obtain ⟨Rm', R₄, Pm', ℓd, αd₀, αd, τd_0, τd, wd, rfl, hsm', hrD, hnmb⟩ :=
      hsm.firstMB_m362B hrC
    obtain ⟨c', hcand⟩ :=
      Env.actWrapViaMB_coreJ_m473A hwf hhw hget hQ₀ hrK hs hc hs₁ hrN hsm' hrD hnmb hfN hJ hrb
    exact ⟨R₁ ++ Rm', R₄ ++ R₃, τ_s, _, _, c', by rw [hR₂]; simp, hs, hcand⟩
  rcases hj with ⟨A, rfl, hjb⟩ | ⟨ρ, τ', rfl, hρ, hkill, hfg⟩ | ⟨hdead, hfB, hcomp⟩
  · -- Subtype-Bot: WRAP-MB when the segment reads a mutable borrow
    by_cases hm : ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
        (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
        R₂ = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)
    · obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, hR₂, hsm, hrC⟩ := hm
      have hwN : N.toBC.WellFormed D Δ.toBC := (hs₁.read_toBC hrN).wellFormed hcwf
      obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD hwN hjb
      exact .inr (.inl (hwrap Rm R₃ Pm ℓc αc₀ αc τc_0 τc wc hR₂ hsm hrC hfBC
        fun N' _ hf' hc' => .bot rfl rfl hf' (hcA.trans hc') hwA))
    · exact .inr (.inr ⟨.inl ⟨A, rfl⟩, hm⟩)
  · -- RightForget at a live region: WRAP-V of `N`
    obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx Γ Ω) ρ₀ := by
      cases ρ with
      | none => exact absurd (.emptyDead rfl) hρ
      | some ρ₀ =>
          refine ⟨ρ₀, rfl, ?_⟩
          by_contra hn
          exact hρ (.dead rfl hn)
    set Γh := Env.hctx Γ Ω
    have hP : c.LoanSpineAlong false R₁ := hs₁.loanSpine
    have hnwf := Value.WellFormed.read_at_spine hrN hwfc (Value.LoanSpineAlong.foldedSpine R₁ hP)
    have hrAll : Read root (Q ++ .loan :: R₁) N := hrK.append (Read.cons_iff.mpr ⟨c, hc, hrN⟩)
    have hEN : EnvRead Ω ⟨i, Q ++ .loan :: R₁⟩ N := .base hl hrAll
    have halN : N.AllValidLifetimes Γh :=
      (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
    have hHLN : N.HiddenLive Γh := fun η hη =>
      (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
    have hbot : PathElem.bot ∉ Q ++ .loan :: R₁ := by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨hQ₀.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine R₁ hP).var_bot_not_mem.2⟩
    have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
    have hforg := Forgettable.of_toBC hD hnwf halN rfl hfg.change_alpha_inside hHLN hancN
    have hNwf : N.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
    have hNal : N.toBC.ValidLifetimes Γh := toBC_allLive (hnwf.weak hD) halN rfl
    obtain ⟨c', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ₀ ρ₀ N N.toBC [])
    have hrep := hs₁.write_toBC hrN hwP
    have hvml : (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC =
        .mutLoan (BC.LftVar.ofOpt (some ρ₀)) N.toBC := by
      simp [Value.toBC, latestFuture]
    have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
        (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') :=
      hvml ▸ BC.SubtypeTF.selfRecheck_fwv hkill hfg
    have hρτ : ρ₀ ∈ τ_s.lifetimes :=
      hρs (some ρ₀) τ' rfl (by simp [BC.Ty.lifetimes])
    exact .inl ⟨Q, R₁, R₂, u, c, N, c', τ_s, ρ₀, N.toBC, by rw [hπ]; simp, hrK, hs, hc, hP, hrN,
      hwP, hρτ, hρl, .reflOld rfl, hforg, hNwf, hNal, (hrb _ _ hrep hleaf).toSubtype⟩
  · -- Dead-Right at the node: WRAP-MB when the segment reads a mutable borrow
    by_cases hm : ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
        (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
        R₂ = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)
    · obtain ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, hR₂, hsm, hrC⟩ := hm
      have htw' : t.WellFormed D Δ.toBC := by
        rcases hdead with ⟨β, τ'_p, τ'_c, rfl, -⟩ | ⟨β, τ', rfl, -⟩
        · exact htw (.inl ⟨β, τ'_p, τ'_c, rfl⟩)
        · exact htw (.inr ⟨β, τ', rfl⟩)
      exact .inr (.inl (hwrap Rm R₃ Pm ℓc αc₀ αc τc_0 τc wc hR₂ hsm hrC hfB
        fun N' _ hf' hc' => BC.SubtypeTF.drLeaf_m410I htw' hdead hcomp N' hf' hc'))
    · refine .inr (.inr ⟨.inr ?_, hm⟩)
      rcases hdead with ⟨β, τ'_p, τ'_c, rfl, -⟩ | ⟨β, τ', rfl, -⟩
      · exact ⟨β, τ'_p, τ'_c, .inl rfl⟩
      · exact ⟨β, τ', τ', .inr rfl⟩

/-! ### W-ACC at a visible activated node -/

/-- A write strictly below an activated node keeps its stored type. -/
theorem Write.actStored_cons_m481A {u u' nv : Value} {e : PathElem} {S : PathElems} {τ : BC.Ty}
    (hs : u.actStored = some τ) (hw : Write u (e :: S) nv u') : u'.actStored = some τ := by
  cases hw with
  | activatedResBorrow hv hP hout _ =>
      subst hv hout
      simpa [Value.actStored] using hs
  | activatedResLoan hv hP hout _ =>
      subst hv hout
      simpa [Value.actStored] using hs
  | _ => simp_all [Value.actStored]

/-- **W-ACC at a visible ACTIVATED node** (round m481A; `fold_pass_wacc_root` with the visible
    folded value replaced by a visible activated node `u` read at `Q₀`, the subject below its
    content): the root with a literal written at the Fold's place (`r'`; the root itself when the
    place is in another binding) reads at `Q₀` a node `u'` with `u`'s stored type, keeps its
    visibility and index along `Q₀`, and every lifetime of its BC view is live in `kill(Γ, γ⃗)`.
    Unlike a fold, the place may lie strictly below `u` (BC's PlaceProj-Enter-ReservedLoan enters
    a live reserved loan with `mut`): `u'` is then `u` with its content written, same stored
    type (`Write.actStored_cons_m481A`). -/
theorem fold_pass_waccAct_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    {Q₀ Q : PathElems} {u : Value} {τ_s : BC.Ty}
    (hP : π_b.projs = Q₀ ++ .loan :: Q) (hK : Read root Q₀ u) (hs : u.actStored = some τ_s)
    (hvQ₀ : root.VisibleAlong Q₀) :
    ∃ r' u' : Value, r'.VisibleAlong Q₀ ∧ Read r' Q₀ u' ∧ u'.actStored = some τ_s ∧
      (∀ (Θ : BC.LftCtx) (Α : BC.LftSet), Value.alphaAt Θ Α r' Q₀ = Value.alphaAt Θ Α root Q₀) ∧
      (∀ y ∈ r'.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live) ∧
      r'.toBC.lifetimes ⊆ root.toBC.lifetimes := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hcc : Ω.ClosedCycles := hcons ▸ hinv.closedCycles
  obtain ⟨τ, hacc⟩ := hacc₀
  obtain ⟨i_r, Pi⟩ := π
  have hacc' : BC.Env.PlaceProj (hideBase Γ γs) Ω.toBC p .mut τ ⟨i_r, Pi⟩ :=
    bcEnvAccess_congr_ctx (fun _ => hh.base_live.symm) (fun _ _ hab => hh.lftLe_base hab) hacc
  obtain ⟨v, i_l, hpl, -, -, hu, hm⟩ := access_toBC_mut_supported hwf hhw hcc hacc'
  -- the LLBCα write of a literal at the place, and its BC image
  let nv : Value := .lit none ⟨true, .bool true⟩
  obtain ⟨Ω', hwl⟩ := writeExists_of_place hpl nv
  obtain ⟨R, hlR, hRd⟩ : ∃ R, Ω.toBC.lookup i_r = some R ∧ BC.Ty.Read R Pi τ := by
    cases hacc'.toRead with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨outR, hwR⟩ := bcRead_write_exists_w2 hRd nv.toBC
  have hwr : BC.Env.Write Ω.toBC ⟨i_r, Pi⟩ nv.toBC (Ω.toBC.update i_r outR) := .baseOld hlR hwR rfl
  have hto' : Ω'.toBC = Ω.toBC.update i_r outR :=
    envWrite_toBC hpl hacc' hwl hwr rfl hcc hm hu
  -- the BC image of `Ω'` is valid in `kill(Γ, γ⃗)`
  obtain ⟨E_r, hwE, hvalE⟩ := hval
  have hvalΩ' : BC.Env.ValidLifetimes (Γ.kill γs.toFinset)
      ((Ω.toBC.update i_r outR).substSymbolicIds σ) :=
    bcEnvWrite_valid_of_envWrite_w2 (hwr.substSymbolicIds σ) hwE hvalE (by
      simp [nv, Value.toBC, BC.Ty.substSymbolicIds])
  have hlive' : ∀ {x' : String} {r : Value}, Ω'.bindings[π_b.pos]? = some (.named x', r) →
      ∀ y ∈ r.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
    intro x' r hb' y hy
    have hcur' : π_b.pos < Ω'.curFrame.bindings.length := by
      rw [hwl.curFrame_bindings_length]
      exact hcur
    have hmem : (BC.Binder.named x', r) ∈ Ω'.curFrame.bindings :=
      List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur']; exact hb')
    have hmemBC := Env.mem_toBC_of_mem_curFrame hmem
    rw [hto'] at hmemBC
    have hmemσ : (x', r.toBC.substSymbolicIds σ) ∈
        ((Ω.toBC.update i_r outR).substSymbolicIds σ).bindings :=
      List.mem_map.mpr ⟨_, hmemBC, rfl⟩
    have hv := (allValidLifetimes_substSymbolicIds _ _ _).mp (hvalΩ' _ _ hmemσ)
    exact BC.Ty.lifetimes_allLive hv y hy
  obtain ⟨b, r₀, out, hb, hb', hW⟩ := hwl.binding_cases
  by_cases hpos : i_l = π_b.pos
  · simp only at hb hb' hW
    rw [hpos, hget] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [hpos] at hb'
    -- `π_b` is not below the place: so the place's path is not a prefix of `Q₀`
    have hnotpre : ¬ (BC.PathElems.toLLBCA Pi <+: Q₀) := by
      rintro ⟨S, hS⟩
      obtain ⟨π_U, v_U, hplU, hn⟩ : ∃ π_U v_U, Place (hideBase Γ γs) Ω p .mut v_U π_U ∧
          ¬ ∃ S : PathElems, π_b = π_U ++ S := by
        by_contra hc
        push Not at hc
        exact hnU hc
      have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
      refine hn (Place.below_agree hwf.toWellFormed hcc hplU hpl (.base hl hrr)
        ⟨S ++ .loan :: Q, ?_⟩)
      obtain ⟨bp, bP⟩ := π_b
      simp only at hP hpos
      subst hpos hP
      show (⟨i_l, Q₀ ++ .loan :: Q⟩ : Path) = ⟨i_l, BC.PathElems.toLLBCA Pi ++ (S ++ .loan :: Q)⟩
      rw [← List.append_assoc, hS]
    have hnoext : ∀ T', Q₀ ≠ BC.PathElems.toLLBCA Pi ++ T' := fun T' he =>
      hnotpre ⟨T', he.symm⟩
    have hvis' : out.VisibleAlong Q₀ := (hW.visibleAlong_nonext hnoext).mpr hvQ₀
    have hal' : ∀ (Θ : BC.LftCtx) (Α : BC.LftSet),
        Value.alphaAt Θ Α out Q₀ = Value.alphaAt Θ Α root Q₀ :=
      fun _ _ => Value.alphaAt_write hW hnotpre
    have hsubOut : out.toBC.lifetimes ⊆ root.toBC.lifetimes := fun y hy => by
      rcases Finset.mem_union.mp (hW.toBC_lifetimes_subset hy) with h | h
      · exact h
      · simp [nv, Value.toBC, BC.Ty.lifetimes] at h
    by_cases hext : Q₀ <+: BC.PathElems.toLLBCA Pi
    · -- the place is strictly below `u`, in its content: `u` keeps its stored type
      obtain ⟨S', hS'⟩ := hext
      cases S' with
      | nil => exact absurd ⟨[], by simpa using hS'.symm⟩ hnotpre
      | cons e S'' =>
          rw [← hS'] at hW
          obtain ⟨v₁, v₁', hv₁, hwv, hwo⟩ := Write.split hW
          cases Read.det hv₁ hK
          exact ⟨out, v₁', hvis', hwo.readback, Write.actStored_cons_m481A hs hwv, hal',
            hlive' hb', hsubOut⟩
    · exact ⟨out, u, hvis', (Write.read_disjoint_value hW ⟨hnotpre, hext⟩).mpr hK, hs, hal',
        hlive' hb', hsubOut⟩
  · refine ⟨root, u, hvQ₀, hK, hs, fun _ _ => rfl, hlive' (x' := x) ?_, Finset.Subset.refl _⟩
    cases hwl with
    | base hl _ hΩ' =>
        subst hΩ'
        simp only at hb
        rw [Env.bindings_update Ω i_l _ hb, List.getElem?_set_ne hpos]
        exact hget

/-! ### The pass's activated chain walk -/

/-- Proof-only (round m481A): **the leftovers of the pass's activated chain walk** at the state
    `(Ω, root)` it reaches: the subject at the path `Q ++ loan :: (S ++ T)` below the activated node
    `u` read at the pin path `Q` (stored type `τ_s`, content `c`), and the End exit's leftovers
    (L2) and (L3) of `Env.ChainLeftLSA_m477A` (the exit's (L1) — the normed leaf without full form —
    has no pass twin: `fold_pass_actNorm_m481A` asks no full form):
    * (L2) the first fold `K` of the chain (at the loan-spine path `R` of the content) cannot be
      unfolded, and the tracked descent of the stored typing either reaches `K` (ActNRAISE) or
      judges a node `N` of the segment by Subtype-Bot / Dead-Right with no mutable borrow on `N`'s
      segment, `K` a one-constructor existential-free struct and no box on the segment;
    * (L3) `T ≠ []`: the chain ends at a node `X` above the subject, and the descent reaches `X`
      or judges a node of `S` as in (L2) with no box on its segment to `X`.
    Round m565B: this is the body of `Env.PassChainLeftLSA_m481A` before X12-DR. -/
def Env.PassChainLeftLSA0_m565B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) : Prop :=
  ∃ (Q S T : PathElems) (u c : Value) (τ_s : BC.Ty),
    π.projs = Q ++ .loan :: (S ++ T) ∧ Read root Q u ∧ root.PinAlong Q ∧ u.actStored = some τ_s ∧
    u.childAt .loan = some c ∧
    ((∃ (R S₀ : PathElems) (R' : BC.PathElems) (k : Nat) (Tn : String) (n : Nat)
        (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool),
        S = R ++ .field k :: S₀ ∧ c.SLPathFP R R' ∧
        Read c R (.adt Tn n false (some (αs, θ)) τs vs ηs none φ) ∧
        (∀ T_d, D.HasTypeDecl Tn T_d → T_d.ctorExists n = [] →
          ¬ (Value.adt Tn n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ (Env.hctx Γ Ω)
            (Value.alphaAtV_m476A (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c R)) ∧
        ((∃ (t : BC.Ty) (Α' : BC.LftSet),
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
              (Value.adt Tn n false (some (αs, θ)) τs vs ηs none φ).toBC t ∧
            BC.Ty.TgtAlong_m457I D τ_s R' t) ∨
          ∃ (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet),
            R = R₁ ++ R₂ ∧ Read c R₁ N ∧
            BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t ∧
            ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
            (¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
              (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
              R₂ ++ .field k :: (S₀ ++ T) = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧
              Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) ∧
            (∀ T_d, D.HasTypeDecl Tn T_d → T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []) ∧
            ∀ P₂, N.SLPathFP R₂ P₂ → BC.PathElem.deref ∉ P₂)) ∨
      (T ≠ [] ∧ ∃ (S' : BC.PathElems) (X : Value), c.SLPathFP S S' ∧ Read c S X ∧
        ((∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' X.toBC t ∧
            BC.Ty.TgtAlong_m457I D τ_s S' t) ∨
          ∃ (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet),
            S = R₁ ++ R₂ ∧ Read c R₁ N ∧
            BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t ∧
            ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
            (¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
              (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
              R₂ ++ T = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧
              Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) ∧
            ∀ P₂, N.SLPathFP R₂ P₂ → BC.PathElem.deref ∉ P₂)))

/-- Proof-only (round m481A; round m565B, X12-DR): **the leftovers of the pass's activated chain
    walk** — round m481A's (L2) / (L3) (`Env.PassChainLeftLSA0_m565B`), or, since the activated shapes
    no longer ask the node's index to be good: (L5) HbvNF at the activated NORM leaf
    (`Env.ActHbvNF_m565B` with `Hd` the live lifetimes of `Γ^Ω`: the node's index stale, the image
    dead, the subject's view not forgettable) or (L6) HbvNF at the FOLD-level leaf after ActNRAISE
    (`Env.FoldHbvNF_m565B`: the fold-level walk runs with the flag "the re-typed fold's index is
    `NormIdxOK`", `fold_pass_chainLS_m476A`, `fold_pass_actFoldCont_m481A`). -/
def Env.PassChainLeftLSA_m481A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) : Prop :=
  Env.PassChainLeftLSA0_m565B D Δ Γ Ω root π ∨
    Env.ActHbvNF_m565B D Δ Γ (· ∈ (Env.hctx Γ Ω).live) Ω root π ∨
    Env.FoldHbvNF_m565B D Δ Γ (· ∈ (Env.hctx Γ Ω).live) Ω root π

/-- **The pass's ActNUNFOLD from its data** (round m481A; `Env.actNestedUnfoldLSV_m477A` without
    (CF) and the no-fake-loan clause): the content's re-check against the stored type is
    BC-transitivity of the congruence along `R` at the view-filtered index with the content's own
    stored typing. -/
theorem Env.passActUnfoldLSV_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root u c : Value} {Q R : PathElems} {R' : BC.PathElems} {τ_s : BC.Ty} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hR : c.SLPathFP R R')
    (hwfV : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAtV_m476A (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c R))
    (hrN : Read c R (.adt T n false (some (αs, θ)) τs vs [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = []) :
    ∃ c' out, Write c R (.adt T n true none τs vs [] none false) c' ∧
      Write root Q (u.actSet c') out ∧
      Write root (Q ++ .loan :: R) (.adt T n true none τs vs [] none false) out ∧
      Env.PassActUnfold_m481A D Δ Γ i Ω (Ω.update i out) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨c', hwP⟩ := read_write_exists hrN (.adt T n true none τs vs [] none false)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hty := Value.actStored_hasType_m477A hs hc hwfu
  have hnode := Value.unfold_toBC_sub_m468A hT hex hwfV
  have hD : D.WellFormed := hwf.declsWf
  have hwc := hwfu.read_at (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hcong := hR.toBC_subV_m476A (D := D) (Δ := Δ.toBC) (Γ := Env.hctx Γ Ω)
    (Α := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (hwc.toBC.toWF hwc.toBC_closed) hrN hwP hnode
  have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      c'.toBC τ_s := .trans hcong (by simpa only [HasType] using hty)
  obtain ⟨-, hw₁, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrN hwP
  exact ⟨c', out, hwP, hwK, hw₁, x, root, out, Q, u, c, c', τ_s, R, T, n, (αs, θ), τs, vs, φ, T_d,
    hget, hQ, hrK, hwK, hs, hc, hwfu, hR.loanSpine, hrN, hwP, hT, hex, hre, hcur, rfl⟩

/-- Proof-only (round m481A): **the fold-level continuation of the pass's activated chain walk**,
    relative to the walk's starting state `Ω`: at `Ω₁` (both counts of `Ω` kept, the subject's facts
    kept) the subject lies in the field `k` of an unanchored fold read at `P` whose field holds a
    loan-spine chain to the subject (`Env.ExitChainLSN_m468A`), with NORM-goodness at the fold (its
    index `NormIdxOK`, its header's lifetimes not `NormBad`) — the start of the pass's FOLD-level
    walk `fold_pass_chainLS_m476A`. Produced after an ActNRAISE (`fold_pass_actRelax_m481A`) of the
    first fold below the activated node.
    Round m565B: the `NormIdxOK` clause is dropped (the fold-level walk takes the index as a flag). -/
def Env.PassActFoldCont_m481A (D : BC.DeclCtx) (Γ₀ : BC.LftCtx) (Ω : Env) (π_b : Path)
    (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (Ω₁ : Env) : Prop :=
  Ω₁.rlTrueCount = Ω.rlTrueCount ∧ Ω₁.openMbCount = Ω.openMbCount ∧
  Ω₁.arlCount_m282B = Ω.arlCount_m282B ∧ Ω₁.foldCount_m533B ≤ Ω.foldCount_m533B ∧
  π_b.pos < Ω₁.curFrame.bindings.length ∧
  ∃ (x₁ : String) (root₁ : Value) (P S : PathElems) (k : Nat) (Tn : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl) (f : Value) (m : Nat),
    Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
    Read root₁ π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
    Ω₁.PinnablePath α₀ π_b ∧ π_b.projs = P ++ .field k :: S ∧
    Read root₁ P (.adt Tn n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    Env.ExitChainLSN_m468A m f S ∧ D.HasTypeDecl Tn T_d ∧
    k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length ∧
    ∀ y ∈ (Value.adt Tn n false (some (αs, θ)) τs vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx Γ₀ Ω₁) a (some y)

/-- **The pass's activated chain walk** (round m481A; the pass twin of
    `Env.exitLiveWalk_actChainAt_m477A`): the current-frame subject `M` (view `a`) at the path
    `Q ++ loan :: (S ++ T)` below the activated node `u` read at `Q` (stored type `τ_s`, content
    `c`, `S` a loan-spine chain of `c` through `m` unanchored folds), with NORM-goodness at `u`
    (`u`'s index `NormIdxOK`, no lifetime of `τ_s` `NormBad` for `a`: VIS-NO-HBV in the pass), has
    a run of pass steps ending in a step with progress — one open mutable borrow fewer, or `M`
    dead, invisible and pinnable — or reaching a leftover `Env.PassChainLeftLSA_m481A`. By strong
    induction on `m`: ActNUNFOLD first (`fold_pass_actUnfold_m481A`, counts kept; the chain loses
    a fold); otherwise the tracked descent of the stored typing to the first fold / the chain's
    end node: a node judgement is WRAP-V (`fold_pass_wrapVAnyCand_m435A`), WRAP-MB
    (`fold_pass_actCandR_m481A`) or WRAP-K / WRAP-BOX (`Env.actWrapKCand_m477A`, then
    `fold_pass_actCandR_m481A`); at the leaf (`T = []`) `Env.actNormDataL_m473A` gives ActNORM
    (`fold_pass_actNorm_m481A`, NO full form asked) or a node judgement (WRAP-V / WRAP-MB, `M` being
    a mutable borrow of the segment).
    Round m565B (X12-DR / PA5): the premise `NormIdxOK` at `u` is DROPPED; the leaf is
    `Env.actNormDataLX_m565B` (its HbvNF is the leftover (L5), `Env.ActHbvNF_m565B`), and ActNRAISE
    continues to the fold level whatever the index (`Env.PassActFoldCont_m481A` no longer asks it;
    the fold-level HbvNF is (L6), `Env.FoldHbvNF_m565B`). -/
theorem fold_pass_actChainAt_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {T : PathElems} (m : Nat) :
    ∀ {c : Value} {S : PathElems}, Env.ExitChainLSN_m468A m c S →
    ∀ {Ω : Env} {x : String} {root u : Value} {Q : PathElems} {τ_s : BC.Ty},
      Env.SimInvariant D Δ Γ₀ [] Ω → Env.DeadVisiblePinnedP A Ω →
      π_b.pos < Ω.curFrame.bindings.length → Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → root.PinAlong π_b.projs →
      Ω.PinnablePath α₀ π_b →
      π_b.projs = Q ++ .loan :: (S ++ T) → Read root Q u → u.actStored = some τ_s →
      u.childAt .loan = some c →
      (∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) →
      (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
        (Ω_n.openMbCount < Ω.openMbCount ∨ (Ω_n.openMbCount = Ω.openMbCount ∧
          EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ Ω_n.VisiblePath π_b ∧
          Ω_n.PinnablePath α₀ π_b))) ∨
      (∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
        Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧
        π_b.pos < Ω₁.curFrame.bindings.length ∧ Env.PassKeep4_m574B Ω Ω₁ ∧
        Env.PassChainLeftLSA_m481A D Δ Γ₀ Ω₁ root₁ π_b) ∨
      ∃ Ω₁, Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
        Env.PassActFoldCont_m481A D Γ₀ Ω π_b ℓ α₀ a τ_p_0 τ_p w Ω₁ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c S hch Ω x root u Q τ_s hinv hdvp hcur hget hrr hpa hpin hπ hrK hs hc hτok
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: (S ++ T)) (hπ ▸ hpa)
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hfty : τ_s.WellFormed D Δ.toBC := Value.actStored_tyWf_m473A hs hwfu
  have hrcM : Read c (S ++ T) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨m₁, hm₁, hmr⟩ := hr.split
    cases Read.det hm₁ hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hmr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  /- stopping at the current state with a leftover -/
  have hstop : Env.PassChainLeftLSA0_m565B D Δ Γ₀ Ω root π_b →
      (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
        (Ω_n.openMbCount < Ω.openMbCount ∨ (Ω_n.openMbCount = Ω.openMbCount ∧
          EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ Ω_n.VisiblePath π_b ∧
          Ω_n.PinnablePath α₀ π_b))) ∨
      (∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
        Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧
        π_b.pos < Ω₁.curFrame.bindings.length ∧ Env.PassKeep4_m574B Ω Ω₁ ∧
        Env.PassChainLeftLSA_m481A D Δ Γ₀ Ω₁ root₁ π_b) ∨
      ∃ Ω₁, Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
        Env.PassActFoldCont_m481A D Γ₀ Ω π_b ℓ α₀ a τ_p_0 τ_p w Ω₁ := fun h =>
    .inr (.inl ⟨Ω, root, Env.FoldPassStep.refl_m435A hinv hdvp, hget, hcur, .refl Ω, .inl h⟩)
  /- the candidate outcomes as steps with progress -/
  have hWVo : Env.ActWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs →
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
        (Ω_n.openMbCount < Ω.openMbCount ∨ (Ω_n.openMbCount = Ω.openMbCount ∧
          EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ Ω_n.VisiblePath π_b ∧
          Ω_n.PinnablePath α₀ π_b)) := fun hV => by
    obtain ⟨Ω', hstep, hrl, hlt⟩ := fold_pass_wrapVAnyCand_m435A hinv hdvp hcur hget hrr hpa hV
    exact ⟨Ω', hstep, hrl, .inl hlt⟩
  have hRo : ∀ {P' : PathElems}, π_b.projs = Q ++ .loan :: P' →
      Env.ActHasCandRAt_m230I D Δ Γ₀ Ω root Q u c P' →
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
        (Ω_n.openMbCount < Ω.openMbCount ∨ (Ω_n.openMbCount = Ω.openMbCount ∧
          EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ Ω_n.VisiblePath π_b ∧
          Ω_n.PinnablePath α₀ π_b)) := fun hπ' hR => by
    obtain ⟨Ω', hstep, hrl, hlt⟩ :=
      fold_pass_actCandR_m481A hinv hdvp hcur hget hrr hpa hπ' hrK hc hR
    exact ⟨Ω', hstep, hrl, .inl hlt⟩
  cases hch with
  | leaf hQ' =>
      cases T with
      | nil =>
          rw [List.append_nil] at hπ hrcM
          rcases Env.actNormDataLX_m565B (Hd := (· ∈ Γh.live)) hD hwfu hs hc hQ' hrcM
              (fun γ hγ _ => hγ) (fun l hl γ hγ hγa hγl => hτok l hl ⟨γ, hγ, hγa, hγl⟩) with
            ⟨c', hwM, hre⟩ | ⟨P₁, P₂, u₁, t, Α', hP, hst, hj, hDt, hTt, hrb⟩ |
              ⟨t, Α', hsh, hj, hrb⟩ | hnf
          rotate_left 3
          · /- round m565B: HbvNF at the activated leaf, the node's index stale (L5) -/
            have hst := hnf.stale (fun l hl γ hγ hγa hγl => hτok l hl ⟨γ, hγ, hγa, hγl⟩)
              (fun γ hγ hle => BC.LftLiveOpt.not_le_none
                (show BC.LftLiveOpt Γh (some γ) from hγ) hle)
            exact .inr (.inl ⟨Ω, root, Env.FoldPassStep.refl_m435A hinv hdvp, hget, hcur, .refl Ω,
              .inr (.inl ⟨Q, S, _, u, c, τ_s, ℓ, α₀, a, τ_p_0, τ_p, w, hπ, hrK, hpQ, hs, hc, hQ', hrr,
                hst, hnf⟩)⟩)
          · -- ActNORM of `M` (no full form asked in the pass)
            obtain ⟨Ω', hstep, hrl, hmb, hrd, hnv, hpn⟩ := fold_pass_actNorm_m481A hinv hdvp hcur
              hget hrr hpa hpin hπ hrK hc ⟨τ_s, c', hs, hQ'.loanSpine, hwM, hre⟩
            exact .inl ⟨Ω', hstep, hrl, .inr ⟨hmb, hrd, hnv, hpn⟩⟩
          · -- a node judgement at a node of `M`'s path
            obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := hQ'.split_fwv hP hst
            obtain ⟨N, hrN, hNM⟩ := hrcM.split
            have hu : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
            subst hu
            rcases Env.actNodeJCand_m481A (P := π_b.projs) hwf hhw hget hπ hQs hrK hs hc hs₁ hrN
                (fun _ _ _ => hTt.lifetimes_subset) (fun _ => hDt.1 hD hfty) hj hrb with
              hV | hR | ⟨-, hno⟩
            · exact .inl (hWVo hV)
            · exact .inl (hRo hπ hR)
            · exact absurd ⟨R₂, [], P₂, ℓ, α₀, some a, τ_p_0, τ_p, w, by simp, hrest hrN, hNM⟩ hno
          · -- a node judgement at `M` itself
            have hρs : ∀ (ρ : Option Lifetime) (τ' : BC.Ty), t = .mutLoan (BC.LftVar.ofOpt ρ) τ' →
                t.lifetimes ⊆ τ_s.lifetimes := by
              intro ρ τ' ht
              rcases hsh with ⟨A, rfl⟩ | ⟨-, -, -, hT⟩ | ⟨-, ⟨β, p, q, rfl⟩ | ⟨β, q, rfl⟩⟩
              · cases ht
              · exact hT.lifetimes_subset
              · cases ht
              · cases ht
            have htw : ((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c) ∨
                ∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ') →
                t.WellFormed D Δ.toBC := by
              intro hb
              rcases hsh with ⟨A, rfl⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdt, -⟩
              · rcases hb with ⟨_, _, _, h⟩ | ⟨_, _, h⟩
                · cases h
                · cases h
              · rcases hb with ⟨_, _, _, h⟩ | ⟨_, _, h⟩
                · cases h
                · cases h
              · exact hdt.1 hD hfty
            rcases Env.actNodeJCand_m481A (P := π_b.projs) (R₂ := []) hwf hhw hget
                (by rw [hπ, List.append_nil])
                hQs hrK hs hc hQ' hrcM hρs htw hj hrb with hV | hR | ⟨-, hno⟩
            · exact .inl (hWVo hV)
            · exact .inl (hRo (by rw [hπ, List.append_nil]) hR)
            · exact absurd ⟨[], [], [], ℓ, α₀, some a, τ_p_0, τ_p, w, by simp, .nil, .base rfl rfl⟩
                hno
      | cons e T' =>
          /- the chain ends at a node `X` above `M`: the tracked descent to `X` -/
          obtain ⟨X, hrX, -⟩ := hrcM.split
          rcases Value.actDescTr_of_wf_m470I hD hwfu hs hc hQ' hrX with
            ⟨t, Β, hsub, -, hTt, -, -, -⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, hDt, hTt, -, -, hrb⟩
          · exact hstop ⟨Q, S, e :: T', u, c, τ_s, hπ, hrK, hpQ, hs, hc,
              .inr ⟨List.cons_ne_nil e T', _, X, hQ', hrX, .inl ⟨t, Β, hsub, hTt⟩⟩⟩
          · obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := hQ'.split_fwv hP hst
            obtain ⟨N, hrN, hNX⟩ := hrX.split
            have hu : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
            subst hu
            rcases Env.actNodeJCand_m481A (P := π_b.projs) (R₂ := R₂ ++ e :: T') hwf hhw hget
                (by rw [hπ]; simp) hQs hrK hs hc hs₁ hrN
                (fun _ _ _ => hTt.lifetimes_subset) (fun _ => hDt.1 hD hfty) hj hrb with
              hV | hR | ⟨htb, hno⟩
            · exact .inl (hWVo hV)
            · exact .inl (hRo (by rw [hπ]; simp) hR)
            · /- WRAP-BOX -/
              by_cases hWB : ∃ P₂', N.SLPathFP R₂ P₂' ∧ BC.PathElem.deref ∈ P₂'
              · obtain ⟨Rm, R₃, C, c', hR₂, hcand⟩ := Env.actWrapKCand_m477A hwf hhw hget
                  hQs hrK hs hc hs₁ hrN (hrest hrN) hNX hj htb hrb hno (.inr hWB)
                exact .inl (hRo (P' := (R₁ ++ R₂) ++ e :: T') (by rw [hπ])
                  ⟨R₁ ++ Rm, R₃ ++ e :: T', τ_s, C, C.toBC, c', by rw [hR₂]; simp, hs, hcand⟩)
              · exact hstop ⟨Q, R₁ ++ R₂, e :: T', u, c, τ_s, hπ, hrK, hpQ, hs, hc,
                  .inr ⟨List.cons_ne_nil e T', _, X, hQ', hrX,
                    .inr ⟨R₁, R₂, N, t, Β, rfl, hrN, hj, htb, hno,
                      fun P₂ hs₂ hd => hWB ⟨P₂, hs₂, hd⟩⟩⟩⟩
  | @step m' c R S₀ R' k T₁ n αs θ τs vs ηs φ f' hR hK hf' hnext =>
      set Α₀ := Value.alphaAt Γh ∅ root Q with hΑ₀
      have hπN : π_b.projs = (Q ++ .loan :: R) ++ (.field k :: (S₀ ++ T)) := by
        rw [hπ]
        simp
      /- NUNFOLD-first (the pass's ActNUNFOLD) -/
      by_cases hNU : (∃ T_d₁, D.HasTypeDecl T₁ T_d₁ ∧ T_d₁.ctorExists n = []) ∧
          (Value.adt T₁ n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh
            (Value.alphaAtV_m476A Γh Α₀ c R)
      · obtain ⟨⟨T_dU, hTU, hexU⟩, hwfV⟩ := hNU
        have hwfKi := Value.WellFormed.read_at_spine hK hwfc
          (Value.LoanSpineAlong.foldedSpine R hR.loanSpine)
        have hηs : ηs = [] := by
          obtain ⟨T_d', hT', -, -, -, -, -, hc2, -⟩ := hwfKi
          cases hTU.unique hT'
          have hl' := (hc2 rfl).1
          rw [hexU] at hl'
          exact List.eq_nil_of_length_eq_zero hl'
        subst hηs
        obtain ⟨c', out, hwP, hwK, hw₁, hstep⟩ := Env.passActUnfoldLSV_m481A hwf hget hcur hQs hrK hs
          hc hR hwfV hK hTU hexU
        obtain ⟨hstep₁, hrl₁, hmb₁⟩ := fold_pass_actUnfold_m481A (A := A) hinv hdvp hstep
        have hhid₁ := hstep₁.2.2.2.2.1
        have hanc₁ := hstep₁.2.2.2.2.2.1
        obtain ⟨hΘ₁, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ hanc₁
        have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
          rw [Env.curFrame_bindings_length_update]
          exact hcur
        have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
          rw [Env.bindings_update Ω π_b.pos out hget]
          simp [(List.getElem?_eq_some_iff.mp hget).1]
        have hrN : Read root (Q ++ .loan :: R) (.adt T₁ n false (some (αs, θ)) τs vs [] none φ) :=
          hrK.append (Read.cons_iff.mpr ⟨c, hc, hK⟩)
        have hchN : ∀ e, (Value.adt T₁ n true none τs vs [] none false).childAt e =
            (Value.adt T₁ n false (some (αs, θ)) τs vs [] none φ).childAt e :=
          fun e => Value.childAt_adt_any_m468A e
        have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
          rw [hπN] at hrr ⊢
          exact Write.read_below_foldPass hrN hw₁ hchN (by simp) hrr
        have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
          obtain ⟨x', root', hget', hpa₀⟩ := hpin
          rw [hget] at hget'
          cases hget'
          refine ⟨x, out, hget₁, ?_⟩
          have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
          rw [hπN] at hpa₀' ⊢
          have h := Write.pinnableAlong_header_foldPass hrN hw₁ hchN
            (fun hb => by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hb) hpa₀'
          intro P₁ e P₂ y hs' hy hb
          refine h P₁ e P₂ y hs' hy ?_
          simpa only [hchain] using hb
        have hpa₁ : out.PinAlong π_b.projs := by
          obtain ⟨_, _, hg, hpp⟩ := hpin₁
          rw [hget₁] at hg
          cases hg
          exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
        obtain ⟨hs', hc'⟩ := Value.actSet_stored_m477A (c' := c') hs
        have hch' : Env.ExitChainLSN_m468A m' c' (R ++ .field k :: S₀) :=
          hnext.unfoldMerge_m468A (hR.write_keep_m468A hwP) hwP.readback hf'
        have hτok₁ : ∀ y ∈ τ_s.lifetimes,
            ¬ BC.NormBad (Env.hctx Γ₀ (Ω.update π_b.pos out)) a (some y) := by
          rw [hΘ₁]
          exact hτok
        /- round m574B: the ActNUNFOLD keeps the activated reserved loans, lowers the folds -/
        obtain ⟨harl₁, hfc₁⟩ := Env.unfoldWrite_arlFold_m574B hget hrN hw₁
        rcases ih m' (Nat.lt_succ_self m') hch' hstep₁.2.1 hstep₁.2.2.2.1 hcur₁ hget₁ hrr₁ hpa₁
            hpin₁ hπ hwK.readback hs' hc' hτok₁ with
          ⟨Ω_n, hstep₂, hrl₂, hprog⟩ | ⟨Ω₂, root₂, hstep₂, hget₂, hcur₂, hk₂, hleft⟩ |
            ⟨Ω₂, hstep₂, hrl₂, hmb₂, harl₂, hfc₂, hcont⟩
        · refine .inl ⟨Ω_n, hstep₁.trans hstep₂, by rw [hrl₂, hrl₁], ?_⟩
          rw [hmb₁] at hprog
          exact hprog
        · exact .inr (.inl ⟨Ω₂, root₂, hstep₁.trans hstep₂, hget₂, hcur₂,
            Env.PassKeep4_m574B.trans ⟨hrl₁, hmb₁, harl₁, hfc₁.le⟩ hk₂, hleft⟩)
        · exact .inr (.inr ⟨Ω₂, hstep₁.trans hstep₂, hrl₂.trans hrl₁, hmb₂.trans hmb₁,
            harl₂.trans harl₁, hfc₂.trans hfc₁.le, hcont⟩)
      have hnot : ∀ T_d₂, D.HasTypeDecl T₁ T_d₂ → T_d₂.ctorExists n = [] →
          ¬ (Value.adt T₁ n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh
            (Value.alphaAtV_m476A Γh Α₀ c R) :=
        fun T_d₂ hT₂ hex₂ hw => hNU ⟨⟨T_d₂, hT₂, hex₂⟩, hw⟩
      /- the tracked descent of the stored typing to the fold -/
      rcases Value.actDescTr_of_wf_m470I hD hwfu hs hc hR hK with
        ⟨t, Β, hsub, hDt, hTt, hB, -, hr⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, hDt, hTt, -, -, hrb⟩
      · /- the descent reaches the fold `K` -/
        have hleftR : Env.PassChainLeftLSA0_m565B D Δ Γ₀ Ω root π_b :=
          ⟨Q, R ++ .field k :: S₀, T, u, c, τ_s, hπ, hrK, hpQ, hs, hc,
            .inl ⟨R, S₀, R', k, T₁, n, αs, θ, τs, vs, ηs, φ, rfl, hR, hK, hnot,
              .inl ⟨t, Β, hsub, hTt⟩⟩⟩
        have hKto := Value.toBC_adt_folded_m460A T₁ n αs θ τs vs ηs none φ
        rw [hKto] at hsub hr
        rcases BC.SubtypeTF.reachedAdtTr_m460A _ (Nat.lt_succ_self t.size) hsub hDt hTt hB hr with
          ⟨t', Α'', hjK, hrbK⟩ | ⟨t', Α'', himg, hsub', -, -, -, hrb'⟩
        · /- a node judgement at `K` itself: WRAP-K (round m481A) when Bot / Dead-Right and `K` is
             no one-constructor existential-free struct (no `SLPathFP` path enters a fold) -/
          rw [← hKto] at hjK hrbK
          by_cases hWK : (∃ T_d₃, D.HasTypeDecl T₁ T_d₃ ∧
              ¬ (T_d₃.constructors.length = 1 ∧ T_d₃.ctorExists 0 = [])) ∧
              ((∃ A, t' = .bot A) ∨ ∃ β τ'_p τ'_c, t' = .mutBorrow β τ'_p τ'_c ∨ t' = .shrBorrow β τ'_p)
          · obtain ⟨⟨T_d₃, hT₃, hn₃⟩, htb⟩ := hWK
            have hno : ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
                (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
                ([] : PathElems) ++ .field k :: (S₀ ++ T) = Rm ++ R₃ ∧
                (Value.adt T₁ n false (some (αs, θ)) τs vs ηs none φ).SLPathFP Rm Pm ∧
                Read (Value.adt T₁ n false (some (αs, θ)) τs vs ηs none φ) Rm
                  (.mutBorrow ℓc αc₀ αc τc_0 τc wc) := by
              rintro ⟨Rm, R₃, Pm, ℓc, αc₀, αc, τc_0, τc, wc, -, hsm, hrC⟩
              cases hsm with
              | nil => cases Read.det hrC (.base rfl rfl)
            obtain ⟨Rm, R₃, C, c', hR₂, hcand⟩ := Env.actWrapKCand_m477A hwf hhw hget hQs hrK hs hc
              hR hK .nil (.base rfl rfl) hjK htb hrbK hno
              (.inl ⟨T₁, n, αs, θ, τs, vs, ηs, φ, T_d₃, rfl, hT₃, hn₃⟩)
            obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hR₂.symm
            exact .inl (hRo (P' := (R ++ []) ++ .field k :: (S₀ ++ T)) (by rw [hπ]; simp)
              ⟨R ++ [], .field k :: (S₀ ++ T), τ_s, C, C.toBC, c', by simp, hs, hcand⟩)
          · exact hstop hleftR
        rcases himg with ⟨αs', τs', rfl⟩ | ⟨τs', υs, rfl⟩ | ⟨τs', V', rfl⟩
        rotate_left
        · exact hstop hleftR
        · exact hstop hleftR
        /- an ADT image: ActNRAISE (round m481A) of `K` to an admissible header, then the FOLD-level
           walk below it (the subject at the end of the chain: `T = []`) -/
        rcases T with _ | ⟨e, T'⟩
        swap
        · exact hstop hleftR
        by_cases hadm : ∃ (αs₂ : List (Option Lifetime)) (τs₂ : List BC.Ty) (T_d₁ : BC.TypeDecl),
            D.HasTypeDecl T₁ T_d₁ ∧
            Env.RelaxHeaderData D Δ Γh (Value.alphaAt Γh Α₀ c R) T₁ T_d₁ n αs αs₂ τs τs₂ ηs ∧
            BC.SubtypeTF D Δ.toBC Γh Α'' (.adt T₁ (αs₂.map BC.LftVar.ofOpt) τs₂)
              (.adt T₁ (αs'.map BC.LftVar.ofOpt) τs') ∧
            (BC.Ty.adt T₁ (αs₂.map BC.LftVar.ofOpt) τs₂).ValidLifetimes Γh ∧
            ∀ l ∈ (BC.Ty.adt T₁ (αs₂.map BC.LftVar.ofOpt) τs₂).lifetimes,
              ¬ BC.NormBad Γh a (some l)
        swap
        · exact hstop hleftR
        obtain ⟨αs₂, τs₂, T_d₁, hT₁, hdata, hsub₂, hK'v, hgood⟩ := hadm
        obtain ⟨hα'v, hτ'v⟩ := BC.Ty.ValidLifetimes_adt.mp hK'v
        have hαval : ∀ a' ∈ αs₂, BC.LftValid Γh a' := fun a' ha' =>
          BC.LftValidV_ofOpt.mp (hα'v _ (List.mem_map_of_mem ha'))
        obtain ⟨c', hwP⟩ := read_write_exists hK (.adt T₁ n false (some (αs₂, θ)) τs₂ vs ηs none φ)
        have hK'to := Value.toBC_adt_folded_m460A T₁ n αs₂ θ τs₂ vs ηs none φ
        have hrep := hR.write_toBC hK hwP
        rw [hKto, hK'to] at hrep
        have hre : BC.Subtype D Δ.toBC Γh Α₀ c'.toBC τ_s := (hrb' _ _ hrep hsub₂).toSubtype
        obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
        obtain ⟨-, hw₁, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hK hwP
        have hstepR : Env.PassActRelax_m481A D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) :=
          ⟨x, root, out, Q, u, c, c', τ_s, R, T₁, n, αs, αs₂, θ, τs, τs₂, vs, ηs, φ, T_d₁, hget,
            hQs, hrK, hwK, hs, hc, hwfu, hR.loanSpine, hK, hwP, hT₁, hdata, hαval, hτ'v, hre, hcur,
            rfl⟩
        obtain ⟨hstep₁, hrl₁, hmb₁⟩ := fold_pass_actRelax_m481A (A := A) hinv hdvp hstepR
        have hhid₁ := hstep₁.2.2.2.2.1
        have hanc₁ := hstep₁.2.2.2.2.2.1
        obtain ⟨hΘ₁, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ hanc₁
        have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
          rw [Env.curFrame_bindings_length_update]
          exact hcur
        have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
          rw [Env.bindings_update Ω π_b.pos out hget]
          simp [(List.getElem?_eq_some_iff.mp hget).1]
        have hrN : Read root (Q ++ .loan :: R) (.adt T₁ n false (some (αs, θ)) τs vs ηs none φ) :=
          hrK.append (Read.cons_iff.mpr ⟨c, hc, hK⟩)
        have hch : ∀ e, (Value.adt T₁ n false (some (αs₂, θ)) τs₂ vs ηs none φ).childAt e =
            (Value.adt T₁ n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
          cases e with
          | _ => rfl
        have hπN' : π_b.projs = (Q ++ .loan :: R) ++ .field k :: S₀ := by
          rw [hπ]
          simp
        have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
          rw [hπN'] at hrr ⊢
          exact Write.read_below_foldPass hrN hw₁ hch (by simp) hrr
        have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
          obtain ⟨x', root', hget', hpa₀⟩ := hpin
          rw [hget] at hget'
          cases hget'
          refine ⟨x, out, hget₁, ?_⟩
          have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
          rw [hπN'] at hpa₀' ⊢
          have h := Write.pinnableAlong_header_foldPass hrN hw₁ hch id hpa₀'
          intro P₁ e P₂ y hs' hy hb
          refine h P₁ e P₂ y hs' hy ?_
          simpa only [hchain] using hb
        have hpa₁ : out.PinAlong π_b.projs := by
          obtain ⟨_, _, hg, hpp⟩ := hpin₁
          rw [hget₁] at hg
          cases hg
          exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
        /- the field index at the relaxed header -/
        have hwfKi := Value.WellFormed.read_at_spine hK hwfc
          (Value.LoanSpineAlong.foldedSpine R hR.loanSpine)
        obtain ⟨T_d₂, hT₂, -, -, -, -, -, -, hlen, -⟩ := hwfKi
        cases hT₁.unique hT₂
        obtain ⟨hkv₁, -⟩ := List.getElem?_eq_some_iff.mp hf'
        simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
        have hk₁ : k < (T_d₁.fieldTypesExists n αs₂ τs₂ (ηs.map some)).length := by
          have hkK : k < (T_d₁.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hkv₁
          simpa only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hkK
        /- round m574B: the ActNRAISE is a header re-choice (activated reserved loans, folds kept) -/
        obtain ⟨harl₁, hfc₁⟩ := Env.nodeWrite_arlFold_m574B hget hrN hw₁ rfl (le_of_eq rfl)
        refine .inr (.inr ⟨Ω.update π_b.pos out, hstep₁, hrl₁, hmb₁, harl₁, hfc₁, hcur₁, x, out,
          Q ++ .loan :: R, S₀, k, T₁, n, αs₂, θ, τs₂, vs, ηs, φ, T_d₁, f', m', hget₁, hrr₁, hpa₁,
          hpin₁, hπN', hw₁.readback, hf', hnext, hT₁, hk₁, ?_⟩)
        rw [hΘ₁, hK'to]
        exact hgood
      · obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := hR.split_fwv hP hst
        obtain ⟨N, hrN, hNK⟩ := hK.split
        have hu : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
        subst hu
        rcases Env.actNodeJCand_m481A (P := π_b.projs) (R₂ := R₂ ++ .field k :: (S₀ ++ T)) hwf
            hhw hget
            (by rw [hπ]; simp) hQs hrK hs hc hs₁ hrN
            (fun _ _ _ => hTt.lifetimes_subset) (fun _ => hDt.1 hD hfty) hj hrb with
          hV | hRc | ⟨htb, hno⟩
        · exact .inl (hWVo hV)
        · exact .inl (hRo (by rw [hπ]; simp) hRc)
        · /- WRAP-K / WRAP-BOX -/
          by_cases hWK : (∃ T_d₃, D.HasTypeDecl T₁ T_d₃ ∧
              ¬ (T_d₃.constructors.length = 1 ∧ T_d₃.ctorExists 0 = [])) ∨
              ∃ P₂', N.SLPathFP R₂ P₂' ∧ BC.PathElem.deref ∈ P₂'
          · obtain ⟨Rm, R₃, C, c', hR₂, hcand⟩ := Env.actWrapKCand_m477A hwf hhw hget
              hQs hrK hs hc hs₁ hrN (hrest hrN) hNK hj htb hrb hno
              (hWK.imp (fun ⟨T_d₃, hT₃, hn₃⟩ => ⟨T₁, n, αs, θ, τs, vs, ηs, φ, T_d₃, rfl, hT₃, hn₃⟩)
                id)
            exact .inl (hRo (P' := (R₁ ++ R₂) ++ .field k :: (S₀ ++ T)) (by rw [hπ]; simp)
              ⟨R₁ ++ Rm, R₃ ++ .field k :: (S₀ ++ T), τ_s, C, C.toBC, c', by rw [hR₂]; simp, hs,
                hcand⟩)
          · exact hstop ⟨Q, (R₁ ++ R₂) ++ .field k :: S₀, T, u, c, τ_s, hπ, hrK, hpQ, hs, hc,
              .inl ⟨R₁ ++ R₂, S₀, P₁ ++ P₂, k, T₁, n, αs, θ, τs, vs, ηs, φ, rfl,
                hs₁.append_m361I hrN (hrest hrN), hK, hnot,
                .inr ⟨R₁, R₂, N, t, Β, rfl, hrN, hj, htb, hno,
                  fun T_d₃ hT₃ => Classical.byContradiction fun hn => hWK (.inl ⟨T_d₃, hT₃, hn⟩),
                  fun P₂ hs₂ hd => hWK (.inr ⟨P₂, hs₂, hd⟩)⟩⟩⟩

/-- **The activated chain shape is a step of the pass, or a leftover** (round m481A; the pass
    twin of `Env.exitLiveWalk_actChain_m477A`, the activated twin of `fold_pass_chainShapeLS_m476A`):
    a current-frame subject whose path has the activated chain shape `Env.ExitChainShapeLSA_m477A`
    (a VISIBLE activated node `u`, then a loan-spine chain of its content through unanchored folds)
    has a step of the pass with progress (`rlTrueCount` kept; `openMbCount` lower, or kept with
    the subject dead, invisible and pinnable: `Env.PassProgress`, stated downstream), or reaches by
    pass steps a leftover `Env.PassChainLeftLSA_m481A`. NORM-goodness at `u` by W-ACC (`fold_pass_waccAct_m481A`): `u`'s
    index along the visible path and its stored type's lifetimes are lifetimes of the binding's BC
    view after the write at the Fold's place, live in `kill(Γ, γ⃗)`, so not `NormBad`. -/
theorem fold_pass_actChainShape_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hsh : Env.ExitChainShapeLSA_m477A root π_b) :
    (∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Ω_n.rlTrueCount = Ω.rlTrueCount ∧ (Ω_n.openMbCount < Ω.openMbCount ∨
        (Ω_n.openMbCount = Ω.openMbCount ∧ ∃ τ_p' w', EnvRead Ω_n π_b
          (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧ ¬ Ω_n.VisiblePath π_b ∧
          Ω_n.PinnablePath α₀ π_b))) ∨
    (∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
      (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
      π_b.pos < Ω₁.curFrame.bindings.length ∧ Env.PassKeep4_m574B Ω Ω₁ ∧
      Env.PassChainLeftLSA_m481A D Δ (hideBase Γ γs) Ω₁ root₁ π_b) ∨
    ∃ a Ω₁, α = some a ∧ Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
      Env.PassActFoldCont_m481A D (hideBase Γ γs) Ω π_b ℓ α₀ a τ_p_0 τ_p w Ω₁ := by
  obtain ⟨Q, S, T, u, c, m, hπ, hrK, hvis, hu, hc, hch, -⟩ := hsh
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
  obtain ⟨τ_s, hs⟩ : ∃ τ_s, u.actStored = some τ_s := by
    cases u with
    | activatedResBorrow => exact ⟨_, rfl⟩
    | activatedResLoan => exact ⟨_, rfl⟩
    | _ => exact absurd hu (by simp [Value.IsActivatedReserved])
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀) :=
    hwf.toWellFormed.view_le_init (.base hl hrr)
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  obtain ⟨r', u', hvr', hKr', hs', -, hlr', hsub'⟩ :=
    fold_pass_waccAct_m481A hh hinv hval hacc₀ hget hcur hrr hnU hπ hrK hs hvis
  have hτok : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) :=
    fun y hy =>
      Env.foldPass_not_normBad_of_named_kill hh hhw hup hγ_up hU_vis hα₀ hnp haα hmem
        (hlr' y (Read.toBC_lifetimes_subset hKr' hvr' (Value.actStored_lifetimes_m473A hs' hy)))
        (hsub' (Read.toBC_lifetimes_subset hKr' hvr' (Value.actStored_lifetimes_m473A hs' hy)))
  rcases fold_pass_actChainAt_m481A (A := A) m hch hinv hdvp hcur hget hrr hpa hpin hπ hrK hs hc
      hτok with ⟨Ω_n, hstep, hrl, hlt | ⟨hmb, hrd, hnv, hpn⟩⟩ |
        ⟨Ω₁, root₁, hstep, hget₁, hcur₁, hk₁, hleft⟩ | ⟨Ω₁, hstep, hcont⟩
  · exact .inl ⟨Ω_n, hstep, hrl, .inl hlt⟩
  · exact .inl ⟨Ω_n, hstep, hrl, .inr ⟨hmb, τ_p, w, hrd, hnv, hpn⟩⟩
  · exact .inr (.inl ⟨Ω₁, root₁, hstep, ⟨x, hget₁⟩, hcur₁, hk₁, hleft⟩)
  · exact .inr (.inr ⟨a, Ω₁, rfl, hstep, hcont⟩)

/-- Proof-only (round m481A, item (3) of `reports/bc3-wA-m481.md`): **the pass's activated chain
    shape at ANY activated node with NORM-goodness** — the subject (view `a`) at
    `Q ++ loan :: (S ++ T)` below an activated node `u` read at `Q` (not necessarily visible: below a
    fold — fold → ARL — or below another activated node — ARL → ARL), `S` a loan-spine chain of
    its content, `u`'s index `NormIdxOK` and no lifetime of its stored type `NormBad` for `a`. The
    visible top of `fold_pass_actChainShape_m481A` gets this goodness from W-ACC; here it is
    given.
    Round m565B (`reports/bc3-wB-m565.md`, X12-DR / PA5): the `NormIdxOK` clause on the node's index is
    dropped; the walk tries Dead-Right before HID-BELOW-VIEW at its NORM leaf and records the
    stale-index states it cannot dispatch as (L5) / (L6P) of `Env.PassChainLeftLSA_m481A`. -/
def Env.PassActShapeG_m481A (Γ₀ : BC.LftCtx) (Ω : Env) (root : Value) (π : Path) (a : Lifetime) :
    Prop :=
  ∃ (Q S T : PathElems) (u c : Value) (τ_s : BC.Ty) (m : Nat),
    π.projs = Q ++ .loan :: (S ++ T) ∧ Read root Q u ∧ u.actStored = some τ_s ∧
    u.childAt .loan = some c ∧ Env.ExitChainLSN_m468A m c S ∧
    ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)

/-- **The activated chain at any activated node with NORM-goodness is a step of the pass, or a
    leftover, or the fold-level continuation** (round m481A, item (3);
    `fold_pass_actChainAt_m481A` with the goodness read off `Env.PassActShapeG_m481A`). -/
theorem fold_pass_actChainShapeG_m481A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (hsh : Env.PassActShapeG_m481A Γ₀ Ω root π_b a) :
    (∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧
      Ω_n.rlTrueCount = Ω.rlTrueCount ∧ (Ω_n.openMbCount < Ω.openMbCount ∨
        (Ω_n.openMbCount = Ω.openMbCount ∧ ∃ τ_p' w', EnvRead Ω_n π_b
          (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧ ¬ Ω_n.VisiblePath π_b ∧
          Ω_n.PinnablePath α₀ π_b))) ∨
    (∃ (Ω₁ : Env) (root₁ : Value), Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
      (∃ x₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁)) ∧
      π_b.pos < Ω₁.curFrame.bindings.length ∧ Env.PassKeep4_m574B Ω Ω₁ ∧
      Env.PassChainLeftLSA_m481A D Δ Γ₀ Ω₁ root₁ π_b) ∨
    ∃ Ω₁, Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧
      Env.PassActFoldCont_m481A D Γ₀ Ω π_b ℓ α₀ a τ_p_0 τ_p w Ω₁ := by
  obtain ⟨Q, S, T, u, c, τ_s, m, hπ, hrK, hs, hc, hch, hτok⟩ := hsh
  rcases fold_pass_actChainAt_m481A (A := A) m hch hinv hdvp hcur hget hrr hpa hpin hπ hrK hs hc
      hτok with ⟨Ω_n, hstep, hrl, hlt | ⟨hmb, hrd, hnv, hpn⟩⟩ |
        ⟨Ω₁, root₁, hstep, hget₁, hcur₁, hk₁, hleft⟩ | ⟨Ω₁, hstep, hcont⟩
  · exact .inl ⟨Ω_n, hstep, hrl, .inl hlt⟩
  · exact .inl ⟨Ω_n, hstep, hrl, .inr ⟨hmb, τ_p, w, hrd, hnv, hpn⟩⟩
  · exact .inr (.inl ⟨Ω₁, root₁, hstep, ⟨x, hget₁⟩, hcur₁, hk₁, hleft⟩)
  · exact .inr (.inr ⟨Ω₁, hstep, hcont⟩)

end BorrowCheck.LLBCA

end
