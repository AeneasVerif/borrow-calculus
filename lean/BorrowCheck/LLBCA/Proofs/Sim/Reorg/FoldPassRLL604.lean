module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActSlr514
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CongrDesc600

/-!
# ACT-LIFT with a GUARDED rebuild: de-reserving a crossed `RL(true)` at a ReservedLoan-Left stop
(round m604A)

`reports/bc3-wA-m604.md`, item (3); attacker m601C's (RLL) step (`reports/bc3-wC-m601.md` cp. 5):
when the congruent descent of an activated node's stored typing towards the subject STOPS at a
crossed live reservation `W = RL(true)` typed by Subtype-ReservedLoan-Left
(`BC.SubtypeTF.CongrStop_m600A`'s (RLL) disjunct, now carrying the rule's premises), the LLBCα
de-reservation `Subtype.resLoan` (`res' = false`, round m508I's ACT-LIFT leaf `Value.slrLeaf_m508I`)
is a pass step lowering `rlTrueCount`. Round m514B's candidate `Env.PassActSlrCand_m514B` asks the
rebuild of the content's re-check for EVERY node below the continuation's target; a congruent
prefix of the content's typing only gives it for well-formed nodes COMPATIBLE with `W`'s view
(`BC.CongrLs_m595A.replaceS`). The step reads the rebuild once, at the de-reserved leaf, which is
well formed (`Value.slrLeaf_m508I`) and compatible with `W`'s view (both below the target, `W` by
Subtype-ReservedLoan-Left itself). So:

* `Env.PassActSlrCandG_m604A`: m514B's candidate with the rebuild guarded by well-formedness and
  compatibility with `W`'s view;
* `fold_pass_actSlrG_m604A`: the step (m514B's proof, the guard discharged at the leaf).

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- An extended path splits at a prefix it reads (round m639A: the prefix read is given, since a
    prefix ending between the variant and the field of a set of variants reads nothing). -/
theorem Ty.AtX_m571A.split_m604A {σ n : BC.Ty} {A : BC.PathElems} (h₁ : BC.Ty.AtX_m571A σ A n) :
    ∀ {B : BC.PathElems} {u : BC.Ty}, BC.Ty.AtX_m571A σ (A ++ B) u → BC.Ty.AtX_m571A n B u := by
  induction h₁ with
  | nil => exact fun h => h
  | box _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | box h => exact ih h
  | mutBorrow _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | mutBorrow h => exact ih h
  | mutLoan _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | mutLoan h => exact ih h
  | shrLoan _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | shrLoan h => exact ih h
  | ite0 _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | ite0 h => exact ih h
  | ite1 _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | ite1 h => exact ih h
  | resCur _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | resCur h => exact ih h
  | resFut _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | resFut h => exact ih h
  | resCurL _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | resCurL h => exact ih h
  | tuple hg _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | tuple hg' h =>
          rw [hg] at hg'
          cases hg'
          exact ih h
  | cons hg _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | cons hg' h =>
          rw [hg] at hg'
          cases hg'
          exact ih h
  | variants hl hg _ ih =>
      intro B u h
      simp only [List.cons_append] at h
      cases h with
      | variants hl' hg' h =>
          rw [hl] at hl'
          cases hl'
          rw [hg] at hg'
          cases hg'
          exact ih h

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Proof-only (round m604A): **the ACT-LIFT candidate with a GUARDED rebuild** — m514B's
    `Env.PassActSlrCand_m514B` whose rebuild is asked only for nodes `n'` whose view is well formed
    and compatible with the reservation's view (what a congruent decomposition of the content's
    typing gives). -/
def Env.PassActSlrCandG_m604A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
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
    ∀ n' c' : Value, Write c P n' c' → n'.toBC.WellFormed D Δ.toBC →
      BC.Compat D (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC n'.toBC →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn n'.toBC t →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s

/-- **ACT-LIFT with a guarded rebuild is a step of the pass** (round m604A; m514B's
    `fold_pass_actSlr_m514B` verbatim, the rebuild read at the de-reserved leaf `n'`, which is well
    formed and compatible with the reservation's view: both are below the continuation's target,
    the reservation by Subtype-ReservedLoan-Left). It lowers `rlTrueCount`. -/
theorem fold_pass_actSlrG_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (hcand : Env.PassActSlrCandG_m604A D Δ Γ₀ Ω) :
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
  have hre := hreb n' c' hwP ((hwwf.weak hD).toBCWF) (by
    have hWwf := (hNwf.weak hD).toBCWF
    have hWwf' := hWwf
    simp only [Value.toBC] at hWwf'
    obtain ⟨hpc, hpf, hwp, -, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hWwf'
    have hWt : BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Αn
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC t := by
      simp only [Value.toBC]
      exact .resLoanLeft rfl hpc (hpc.symm.trans hpf) hrel hce hfg hcont hwp
    exact (BC.SubtypeM.toCompat hD hWt.toSubtype hWwf).trans
      (BC.SubtypeM.toCompat hD hXw.toSubtype ((hwwf.weak hD).toBCWF)).symm) hXw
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

/-! ### Locating the reservation of a ReservedLoan-Left stop on the value path -/

/-- **No strict BC prefix of an `SLPathFP` path reads a reserved loan** (the views of the nodes
    crossed — boxes, mutable borrows, tuples, constructors, fake mutable loans, visible shared loans,
    conditionals — are not reserved loans; a hidden shared loan's view is its content's). -/
theorem Value.SLPathFP.noResPrefix_m604A {v : Value} {P : PathElems} {P' : BC.PathElems}
    (h : v.SLPathFP P P') : ∀ {P₁ P₂ : BC.PathElems} {a b : Option BC.LftVar}
      {τp τc τf : BC.Ty}, P' = P₁ ++ P₂ → P₂ ≠ [] →
      ¬ BC.Ty.AtX_m571A v.toBC P₁ (.resLoan a τp τc b τf) := by
  induction h with
  | nil =>
      intro P₁ P₂ a b τp τc τf hP hne _
      exact hne (List.append_eq_nil_iff.mp hP.symm).2
  | box _ ih =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      simp only [Value.toBC] at hat
      cases P₁ with
      | nil => cases hat
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hat with
          | box hat => exact ih hP hne hat
  | mutBorrow _ ih =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      simp only [Value.toBC] at hat
      cases P₁ with
      | nil => cases hat
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hat with
          | mutBorrow hat => exact ih hP hne hat
  | tuple hget _ ih =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      simp only [Value.toBC] at hat
      cases P₁ with
      | nil => cases hat
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hat with
          | tuple hg hat =>
              simp only [List.getElem?_map, hget, Option.map_some, Option.some.injEq] at hg
              subst hg
              exact ih hP hne hat
  | adt hget _ ih =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      simp only [Value.toBC] at hat
      cases P₁ with
      | nil => cases hat
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hat with
          | cons hg hat =>
              simp only [List.getElem?_map, hget, Option.map_some, Option.some.injEq] at hg
              subst hg
              exact ih hP hne hat
  | variants hn hget _ ih =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      simp only [Value.toBC] at hat
      cases P₁ with
      | nil => cases hat
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases P₁ with
          | nil => cases hat
          | cons e' P₁ =>
              simp only [List.cons_append, List.cons.injEq] at hP
              obtain ⟨rfl, hP⟩ := hP
              cases hat with
              | variants hl hg hat =>
                  rw [BC.Variants.lookup_set_self hn] at hl
                  cases hl
                  simp only [List.getElem?_map, hget, Option.map_some, Option.some.injEq] at hg
                  subst hg
                  exact ih hP hne hat
  | fakeMutLoan _ ih =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      simp only [Value.toBC] at hat
      cases P₁ with
      | nil => cases hat
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hat with
          | mutLoan hat => exact ih hP hne hat
  | shrLoanVis _ ih =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      simp only [Value.toBC] at hat
      cases P₁ with
      | nil => cases hat
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hat with
          | shrLoan hat => exact ih hP hne hat
  | shrLoanHid _ ih =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      simp only [Value.toBC] at hat
      exact ih hP hne hat
  | iteT _ ih =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      simp only [Value.toBC, if_true] at hat
      cases P₁ with
      | nil => cases hat
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hat with
          | ite0 hat => exact ih hP hne hat
  | iteF _ ih =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      simp only [Value.toBC, Bool.false_eq_true, if_false] at hat
      cases P₁ with
      | nil => cases hat
      | cons e P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          cases hat with
          | ite1 hat => exact ih hP hne hat

/-- **A reserved loan read at a strict BC prefix of an `SLPathRX` path is a crossed live
    reservation** (round m604A; the prefix map of an (RLL) stop back to the value path): its value
    path `PW` (an `SLPathRX` path to it with BC path the prefix) and the rest `.loan :: Q` (into its
    current). -/
theorem Value.SLPathRX_m585.resPrefix_m604A {v : Value} {P : PathElems} {P' : BC.PathElems}
    (h : v.SLPathRX_m585 P P') : ∀ {P₁ P₂ : BC.PathElems} {a b : Option BC.LftVar}
      {τp τc τf : BC.Ty}, P' = P₁ ++ P₂ → P₂ ≠ [] →
      BC.Ty.AtX_m571A v.toBC P₁ (.resLoan a τp τc b τf) →
      ∃ (PW Q : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
        (c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
        (τs : List BC.Ty),
        P = PW ++ .loan :: Q ∧ v.SLPathRX_m585 PW P₁ ∧
        Read v PW (.resLoan true ℓ α₀ α τ_p c vis β₀ β τ_f τs) := by
  induction h with
  | fp h =>
      intro P₁ P₂ a b τp τc τf hP hne hat
      exact absurd hat (h.noResPrefix_m604A hP hne)
  | @rl v c P Q P' Q' ℓ α₀ α τ_p vis β₀ β τ_f τs hP hrl hQ ih =>
      intro P₁ P₂ a b τp τc τf hPP hne hat
      rcases List.append_eq_append_iff.mp hPP.symm with ⟨a', hP', hP₂⟩ | ⟨c', hP₁, hc'⟩
      · cases a' with
        | nil =>
            rw [List.append_nil] at hP'
            subst hP'
            exact ⟨P, Q, ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, τs, rfl, .fp hP, hrl⟩
        | cons d a'' =>
            exact absurd hat (hP.noResPrefix_m604A hP' (List.cons_ne_nil _ _))
      · cases c' with
        | nil =>
            rw [List.append_nil] at hP₁
            subst hP₁
            exact ⟨P, Q, ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, τs, rfl, .fp hP, hrl⟩
        | cons d c'' =>
            simp only [List.cons_append, List.cons.injEq] at hc'
            obtain ⟨rfl, hQ'⟩ := hc'
            subst hP₁
            have hW := BC.Ty.AtX_m571A.ofFP (hP.read_toBC hrl)
            have hnr := BC.Ty.AtX_m571A.split_m604A hW hat
            simp only [Value.toBC] at hnr
            cases hnr with
            | resCurL hnr =>
                obtain ⟨PW, Q₁, ℓ', α₀', α', τ_p', c₁, vis', β₀', β', τ_f', τs', rfl, hRX, hr⟩ :=
                  ih hQ' hne hnr
                refine ⟨P ++ .loan :: PW, Q₁, ℓ', α₀', α', τ_p', c₁, vis', β₀', β', τ_f', τs',
                  by simp, .rl hP hrl hRX, hrl.append (Read.cons_iff.mpr ⟨c, rfl, hr⟩)⟩

/-! ### The ACT-LIFT candidate from a ReservedLoan-Left stop -/

/-- Proof-only (round m604A): **a ReservedLoan-Left stop at a crossed reservation** of an activated
    node's content typing (index `Ι`): the content `cX` reaches some node along the `SLPathRX`
    path `PX` (BC path `PX'`), and the congruent descent of `cX ≤ σX` stops at a STRICT prefix `P₁`
    of `PX'` by Subtype-ReservedLoan-Left (`BC.SubtypeTF.CongrStop_m600A`'s (RLL) disjunct). -/
def Env.RLLCrossed_m604A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ι : BC.LftSet)
    (cX : Value) (σX : BC.Ty) (PX' : BC.PathElems) : Prop :=
  ∃ (P₁ P₂ Pt : BC.PathElems) (u₁ t₁ : BC.Ty) (Β : BC.LftSet), PX' = P₁ ++ P₂ ∧ P₂ ≠ [] ∧
    BC.CongrP_m595A D Δ.toBC Γh Ι cX.toBC σX P₁ Pt u₁ t₁ Β ∧
    ∃ (α β : Option Lifetime) (τ_p τ_c τ_f e : BC.Ty),
      u₁ = .resLoan (BC.LftVar.ofOpt α) τ_p τ_c (BC.LftVar.ofOpt β) τ_f ∧
      BC.SubtypeTF D Δ.toBC Γh Β (.mutLoan (BC.LftVar.ofOpt β) τ_f) t₁ ∧
      BC.Compat D τ_p τ_c ∧ BC.Compat D τ_c τ_f ∧
      BC.Subtype D Δ.toBC Γh (BC.LftSet.filterLe Γh α Β) τ_c e ∧
      BC.Compat D τ_c e ∧ BC.Forgettable D Δ.toBC Γh ∅ false (.mutBorrow none τ_p e) ∧
      BC.Ty.WellFormed D Δ.toBC τ_p

/-- **A ReservedLoan-Left stop at a crossed reservation is an ACT-LIFT candidate** (round m604A;
    m601C's (RLL) step): the reservation `W = RL(true)` located on the value path
    (`Value.SLPathRX_m585.resPrefix_m604A`), the (RLL) premises are the candidate's data at the
    stop's index, and the guarded rebuild is the one-sided rebuild of the content's congruent
    prefix (`BC.CongrLs_m595A.replaceS`), the write's view by `Value.SLPathRX_m585.write_toBC`. -/
theorem Env.rllCandG_m604A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {i : Nat} {x : String} {root : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    {QX : PathElems} {X cX : Value} {σX : BC.Ty}
    (hQX : root.FoldedSpineAlong QX) (hrX : Read root QX X) (hsX : X.actStored = some σX)
    (hcX : X.childAt .loan = some cX) {PX : PathElems} {PX' : BC.PathElems}
    (hRX : cX.SLPathRX_m585 PX PX')
    (hst : Env.RLLCrossed_m604A D Δ (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root QX)
      cX σX PX') :
    Env.PassActSlrCandG_m604A D Δ Γ₀ Ω := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfX := Value.WellFormed.read_at_spine hrX (hwfL.bindingsWf _ hmem) hQX
  obtain ⟨-, -, hσwf, -⟩ := Value.comp_facts_m571A hsX hcX hwfX
  obtain ⟨P₁, P₂, Pt, u₁, t₁, Β, hP, hne, hcp, α', β', τp', τc', τf', e, rfl, hcont, hpc, hcf, hs,
    hce, hf, hwp⟩ := hst
  obtain ⟨PW, Q₁, ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, τs, rfl, hRW, hrW⟩ :=
    hRX.resPrefix_m604A hP hne hcp.readS
  have hW := hRW.read_toBC hrW
  have he := hW.det_m585 hcp.readS
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt, BC.Ty.resLoan.injEq,
    BC.LftVar.ofOpt_inj] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
  have htwf : t₁.WellFormed D Δ.toBC := hcp.readT.wellFormed hσwf
  refine ⟨i, x, root, QX, X, cX, σX, PW, ℓ, α₀, α, τ_p, c, vis, β₀, β, τ_f, τs, Β, e, t₁, hcur,
    hget, hQX, hrX, hsX, hcX, hRW.loanSpine, hrW, hs, hce, hf, ?_, ?_⟩
  · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hcont
  · intro n' c' hw hn'wf hcomp hsub
    have hview := hRW.write_toBC hrW hw
    have hcomp' : BC.Compat D (.resLoan (BC.LftVar.ofOpt α) τ_p c.toBC (BC.LftVar.ofOpt β)
        (latestFuture τ_f τs)) n'.toBC := by
      simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hcomp
    have hview' : BC.Ty.ReplX_m571A cX.toBC P₁ (.resLoan (BC.LftVar.ofOpt α) τ_p c.toBC
        (BC.LftVar.ofOpt β) (latestFuture τ_f τs)) n'.toBC c'.toBC := by
      simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hview
    exact ((BC.CongrLs_m595A.x hcp).replaceS hn'wf htwf hcomp' hsub (.x hview')).toSubtype

end BorrowCheck.LLBCA

end
