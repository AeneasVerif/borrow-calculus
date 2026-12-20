module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassResDesc518
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActSlr514
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassSlr453

/-!
# The fold pass: SLR-W in a fold field (round m570B, P-SLRW)

`reports/bc3-wB-m570.md`; round R1 of `reports/bc3-wI-m560.md` (class PF1, the (L3) disjunct of
`Env.PassResLeft_m518B`). The pass twin of the End exit's fold-field SLR-W
(`Env.exitLiveWalk_foldSlrWAt_m561A`, `reports/bc3-wA-m561.md`) and the fold-field twin of the
pass's activated ACT-LIFT (`fold_pass_actSlr_m514B`): at a live reservation `N` crossed at a loan
spine `P₁` of a field of an unanchored current-frame fold, whose re-check is X2 (Subtype-ReservedLoan-Left's
data `BC.ResX2_m515I`: the core at the filtered index, the guard, the continuation) with the
descent's rebuild of the field, `N` is rewritten into round m508I's leaf `Value.slrLeaf_m508I`
(fresh visible shared loans of the derivation index's non-dead members around the de-reserved
reservation with a VGE content). The data are (L3)'s own; no cover, no hide shape, no
forgettability of the future.

* `Env.PassSlrWCand_m570B` — the candidate;
* `fold_pass_slrW_m570B` — the move is a step of the pass (`Env.FoldPassMove.cur`) lowering
  `rlTrueCount`;
* `Env.PassResLeftN_m570B` — `Env.PassResLeft_m518B` without (L3), and
  `Env.PassResLeft_m518B.slrW_m570B`: on a pin path, (L3) is the candidate.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m570B, P-SLRW): **the fold-field SLR-W candidate of the fold pass**. In the
    current-frame binding `i`, the unanchored folded value read at the folded spine `Q` holds, at a
    loan spine `P₁` of its field `k`, a live reservation `RL(true, ℓ', a₀, a', σ_p){w'}{vis, b₀, b,
    σ_f, σs}` whose X2 data hold at some index `Α'` and target `t` (`BC.ResX2_m515I`), and every
    node whose view is below `t` at `Α'`, written at `P₁`, gives a field re-checking against the
    fold's field type at the fold's index (the rebuild of the field descent). -/
def Env.PassSlrWCand_m570B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root : Value) (Q P₁ : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (T_d : BC.TypeDecl) (ℓ' : LoanId) (a₀ : Lifetime)
    (a' : Option Lifetime) (σ_p : BC.Ty) (w' : Value) (vis : Bool) (b₀ : Lifetime)
    (b : Option Lifetime) (σ_f : BC.Ty) (σs : List BC.Ty) (t : BC.Ty) (Α' : BC.LftSet),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    ∃ hk : k < vs.length, vs[k].LoanSpineAlong false P₁ ∧
      Read vs[k] P₁ (.resLoan true ℓ' a₀ a' σ_p w' vis b₀ b σ_f σs) ∧ D.HasTypeDecl T T_d ∧
      ∃ _hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
        BC.ResX2_m515I D Δ.toBC (Env.hctx Γ Ω) a' σ_p w'.toBC b (latestFuture σ_f σs) Α' t ∧
        ∀ N' f', Write vs[k] P₁ N' f' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N'.toBC t →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **Fold-field SLR-W is a step of the pass** (round m570B; current frame): the leaf
    `Value.slrLeaf_m508I` at the reservation; the Reorg-Subtype of the field
    (`Env.foldFieldRewrite_reorg_at_m109C` with the leaf at `Ω.loanSet` and the rebuilt re-check);
    `sim_inv` by `Env.RetargetFacts.updateCur` and `Env.RetargetFacts.simInvariantCur_m144A`, F‴ₕ by
    round m375B's node rewrite with the leaf's K-rider (`Value.ActContentKept_m121D.node`); the
    write is below the fold (invisible); the outer frames are kept. It lowers `rlTrueCount`. -/
theorem fold_pass_slrW_m570B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (hcand : Env.PassSlrWCand_m570B D Δ Γ₀ Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨i, x, root, Q, P₁, T, n, αs, θ₀, τs, vs, ηs, φ, k, T_d, ℓ', a₀, a', σ_p, w', vis, b₀, b,
    σ_f, σs, t, Α', hcur, hget, hQ, hrK, hk, hP, hrN, hT, hk', hx2, hrb⟩ := hcand
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes (Env.hctx Γ₀ Ω) := hwf.allLive_read_hctx hrootRead
  have hwfK := Value.WellFormed.read_at_spine hrK hwfRoot hQ
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hPf : vs[k].FoldedSpineAlong P₁ := Value.LoanSpineAlong.foldedSpine P₁ hP
  have hnwf := Value.WellFormed.read_at_spine hrN hwff hPf
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: P₁) (.resLoan true ℓ' a₀ a' σ_p w' vis b₀ b σ_f σs) :=
    hrK.append (.fieldAdt rfl hget' rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.resLoan true ℓ' a₀ a' σ_p w' vis b₀ b σ_f σs) :=
    .base hl hrAll
  have hNal := halRoot.read hrAll
  have hNhl : (Value.resLoan true ℓ' a₀ a' σ_p w' vis b₀ b σ_f σs).HiddenLive
      (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hrC : Read root ((Q ++ .field k :: P₁) ++ [.loan]) w' :=
    hrAll.append (Read.cons_iff.mpr ⟨w', rfl, .base rfl rfl⟩)
  have hbot : PathElem.bot ∉ (Q ++ .field k :: P₁) ++ [.loan] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil, or_false,
      not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  have hcAD : w'.AnchorsDead (Env.hctx Γ₀ Ω) := Read.anchorsDead_of_binding hhw hmem hrC hbot
  /- the leaf: fresh wraps around the de-reserved reservation with a VGE content -/
  obtain ⟨e, t', -, -, hcore, hce, hg, hcont, -, hcl⟩ := hx2
  obtain ⟨L, v_c', -, -, hleaf, hwwf, hwal, hXw, -, -, hkeep⟩ :=
    Value.slrLeaf_m508I hD hnwf hNal hNhl hcAD hEN.loanSet_subset hcore hce hg hcont
  obtain ⟨hkeptN, hancN, hrider, -, hrlN⟩ := Value.ActContentKept_m121D.node (ℓ := ℓ')
    (α₀ := a₀) (α := a') (β₀ := b₀) (β := b) (τ_p := σ_p) (τ_f := σ_f) (vis := vis) (τs := σs)
    L hkeep
  have hnoPin : ∀ (H : Lifetime → Prop) (U : PathElems) (ℓ'' : LoanId) (α₀' b' : Lifetime)
      (τ0 τp : BC.Ty) (w : Value),
      Read (Value.shrWrap_m117C L (.resLoan false ℓ' a₀ none σ_p v_c' vis b₀ b σ_f σs)) U
        (.mutBorrow ℓ'' α₀' (some b') τ0 τp w) →
      ¬ (Value.shrWrap_m117C L (.resLoan false ℓ' a₀ none σ_p v_c' vis b₀ b σ_f σs)).PinnableAlong
        H U := by
    have key : ∀ (Ls : List (LoanId × Option Lifetime)) (H : Lifetime → Prop) (U : PathElems)
        (ℓ'' : LoanId) (α₀' b' : Lifetime) (τ0 τp : BC.Ty) (w : Value),
        Read (Value.shrWrap_m117C Ls (.resLoan false ℓ' a₀ none σ_p v_c' vis b₀ b σ_f σs)) U
          (.mutBorrow ℓ'' α₀' (some b') τ0 τp w) →
        ¬ (Value.shrWrap_m117C Ls (.resLoan false ℓ' a₀ none σ_p v_c' vis b₀ b σ_f σs)).PinnableAlong
          H U := by
      intro Ls
      induction Ls with
      | nil =>
          intro H U ℓ'' α₀' b' τ0 τp w hrU hpal
          cases U with
          | nil => cases Read.det (.base rfl rfl) hrU
          | cons e U' =>
              exact hpal [] e U' (.resLoan false ℓ' a₀ none σ_p v_c' vis b₀ b σ_f σs) rfl
                (.base rfl rfl) (by simp [Value.PinBlocks])
      | cons p L' ih =>
          intro H U ℓ'' α₀' b' τ0 τp w hrU hpal
          cases U with
          | nil => cases Read.det (.base rfl rfl) hrU
          | cons e U' =>
              obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hrU
              cases e with
              | loan =>
                  simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hd
                  subst hd
                  exact ih H U' ℓ'' α₀' b' τ0 τp w hdU (Value.PinnableAlong.suffix_of_read
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩) hpal)
              | var | deref | cycle | bot | field _ | ifThenElse =>
                  simp [Value.shrWrap_m117C, Value.childAt] at hd
    exact key L
  generalize Value.shrWrap_m117C L (.resLoan false ℓ' a₀ none σ_p v_c' vis b₀ b σ_f σs) = n'
    at hleaf hwwf hwal hXw hkeptN hancN hrider hrlN hnoPin
  have hXt : BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' n'.toBC t := hcl _ hXw
  /- the writes and the Reorg-Subtype of the field -/
  obtain ⟨f', hwP⟩ := read_write_exists hrN n'
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (_hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt none)
          (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' _
    cases hT.unique hT'
    simp only [BC.LftCtx.killOpt]
    exact (hrb _ _ hwP hXt).toSubtype
  obtain ⟨hreorg, -, -, -, htoE, hb, hhid, hancE⟩ := Env.foldFieldRewrite_reorg_at_m109C hwf hhw
    hinv.borrowDepAcyclic hinv.closedCycles hk hget hQ hrK hwK hwfK hP hrN hwP hleaf hwwf hwal
    (fun _ => hancN) hre
  have hwAll : Write root (Q ++ .field k :: P₁) n' out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hkeptN
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  /- the write is below the fold: invisible, on a folded spine -/
  have hrkv : Read root (Q ++ [.field k]) vs[k] :=
    hrK.append (.fieldAdt rfl hget' rfl (.base rfl rfl))
  have hnvK : ¬ root.VisibleAlong (Q ++ [.field k]) := fun hvis => by
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    simp [Value.visibleChildAt] at hd
  have hnvAll : ¬ root.VisibleAlong (Q ++ .field k :: P₁) := by
    have h' := Value.not_visibleAlong_ext_m77B hrkv hnvK P₁
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h'
  have hsp : root.FoldedSpineAlong (Q ++ .field k :: P₁) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, by
      simp only [Value.FoldedSpineAlong]
      exact ⟨vs[k], hget', hPf⟩⟩
  /- F‴ₕ of the target -/
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD hwfRoot) hcur hget
      (fun a => by rw [hhid]) (fun p => by rw [hancE]) hsp
      (fun R' _ _ _ _ _ _ _ => Value.not_visibleAlong_ext_m77B hrAll hnvAll R') hrAll hwAll
      hrider
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).writeOfSub_m216A hget hrAll hwAll hhid
        (fun p => by rw [hancE])
        fun U ℓ'' α₀' b' τ0 τp w hmU hal _ _ =>
          absurd (Value.PinnableAlong.suffix_of_read hwAll.readback hal)
            (hnoPin _ U ℓ'' α₀' b' τ0 τp w hmU))
  /- the visible dead pins: nothing below the fold is visible -/
  have hewQ : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
      (Ω.update i out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      simp [Value.visibleChildAt] at hd)
    (fun _ _ _ _ _ he => by cases he)
  /- the caller-frame facts: the write is below the fold -/
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvAll) hsp.var_bot_not_mem.1
      hrider.2
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  /- the decrease -/
  have hrl : (Ω.update i out).rlTrueCount < Ω.rlTrueCount := by
    have h2 : (Ω.update i out).rlTrueCount +
        (Value.resLoan true ℓ' a₀ a' σ_p w' vis b₀ b σ_f σs).rlTrueCount =
        Ω.rlTrueCount + n'.rlTrueCount :=
      EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .field k :: P₁⟩) hEN (.base hl hwAll rfl)
    omega
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancE], hfr⟩
  exact ⟨_, ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancE], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancE])).toX hL,
    .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩, hrl⟩

/-- Proof-only (round m570B): **the leftover of the pass's RES-DESC after SLR-W** — the (L1)
    disjunct of `Env.PassResLeft_m518B` alone: HID-BELOW-VIEW at `M`'s reached image through the
    composite below an INVISIBLE unanchored fold `K`. ((L3), X2 at a crossed reservation, is the
    fold-field SLR-W candidate `Env.PassSlrWCand_m570B`, `Env.PassResLeft_m518B.slrW_m570B`.) -/
def Env.PassResLeftN_m570B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (γs : List Lifetime)
    (Ω : Env) (root : Value) (π_b : Path) : Prop :=
  ∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (f : Value)
    (T_d : BC.TypeDecl),
    π_b.projs = Q₀ ++ .field k :: R ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.LoanSpineAlong false R ∧ D.HasTypeDecl T T_d ∧
    ∃ _hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      ∃ (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        Read f R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
        Env.HidBelowViewR_m515I D Δ.toBC (Env.hctx Γ Ω) (Env.FoldHidden γs Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R
          (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a ∧ ¬ root.VisibleAlong Q₀

/-- **(L3) is the fold-field SLR-W candidate** (round m570B): at a current-frame binding read along
    a pin path, the leftover `Env.PassResLeft_m518B` is (L1) (`Env.PassResLeftN_m570B`) or a
    candidate `Env.PassSlrWCand_m570B` — (L3)'s data are the candidate's, the fold read along the
    pin path is on a folded spine. -/
theorem Env.PassResLeft_m518B.slrW_m570B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} {Ω : Env} {root : Value} {π_b : Path} {x : String}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (hpa : root.PinAlong π_b.projs)
    (h : Env.PassResLeft_m518B D Δ Γ γs Ω root π_b) :
    Env.PassResLeftN_m570B D Δ Γ γs Ω root π_b ∨ Env.PassSlrWCand_m570B D Δ Γ Ω := by
  obtain ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, T_d, hP, hK, hf, hls, hT, hk', hL1 | hL3⟩ := h
  · exact .inl ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, T_d, hP, hK, hf, hls, hT, hk', hL1⟩
  · obtain ⟨P₁, P₂, ℓ', a₀, a', σ_p, w', vis, b₀, b, σ_f, σs, t, Α', hR, hrRL, hx2, -, -, hrb⟩ :=
      hL3
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hpa₀ : root.PinAlong (Q₀ ++ .field k :: R) := hP ▸ hpa
    have hQ₀ : root.FoldedSpineAlong Q₀ :=
      Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
    have hls₁ : vs[k].LoanSpineAlong false P₁ := by
      rw [hR] at hls
      exact Value.LoanSpineAlong.prefix_m518B hls
    exact .inr ⟨π_b.pos, x, root, Q₀, P₁, T, n, αs, θ₀, τs, vs, ηs, φ, k, T_d, ℓ', a₀, a', σ_p, w',
      vis, b₀, b, σ_f, σs, t, Α', hcur, hget, hQ₀, hK, hk, hls₁, hrRL, hT, hk', hx2, hrb⟩

/-! ### Round m570B (R0, F2 of `reports/bc3-wI-m560.md`): the innermost opaque node of a pin path -/

/-- **The innermost opaque node of a pin path** (round m570B, R0): a pin path that is not a loan
    spine (`Value.LoanSpineAlong false`, i.e. not visible) passes, at its last non-spine step, a
    FOLDED ADT (at a field) or an ACTIVATED node (at its content); below that node the path is a
    loan spine. (`Value.pinChildAt` and the spine differ exactly at folded ADTs and activated
    nodes.) -/
theorem Value.PinAlong.innermostOpaque_m570B : ∀ {P : PathElems} {v : Value}, v.PinAlong P →
    ¬ v.LoanSpineAlong false P →
    ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (X c : Value),
      P = Q ++ e :: R ∧ Read v Q X ∧ X.pinChildAt e = some c ∧ c.LoanSpineAlong false R ∧
      ((∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat),
          X = .adt T n false hd τs vs ηs ζ φ ∧ e = .field k) ∨
        (∃ (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c' : Value),
          X = .activatedResBorrow a τ_p β τ_f c' ∧ e = .loan) ∨
        (∃ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
          (c' : Value), X = .activatedResLoan a τ_p τ_c β τ_f c' ∧ e = .loan))
  | [], _, _, hn => (hn trivial).elim
  | e :: P, v, hpa, hn => by
      obtain ⟨c, hc, hpc⟩ := hpa
      by_cases hs : c.LoanSpineAlong false P
      · refine ⟨[], e, P, v, c, rfl, .base rfl rfl, hc, hs, ?_⟩
        unfold Value.pinChildAt at hc
        split at hc
        next vs i =>
          exact (hn (by simp only [Value.LoanSpineAlong]; exact ⟨c, hc, hs⟩)).elim
        next =>
          simp only [Option.some.injEq] at hc
          subst hc
          exact (hn (by simp only [Value.LoanSpineAlong]; exact hs)).elim
        next =>
          simp only [Option.some.injEq] at hc
          subst hc
          exact (hn (by simp only [Value.LoanSpineAlong]; exact hs)).elim
        next =>
          simp only [Option.some.injEq] at hc
          subst hc
          exact (hn (by simp only [Value.LoanSpineAlong]; exact hs)).elim
        next =>
          simp only [Option.some.injEq] at hc
          subst hc
          exact (hn (by simp only [Value.LoanSpineAlong]; exact hs)).elim
        next =>
          simp only [Option.some.injEq] at hc
          subst hc
          exact (hn (by simp only [Value.LoanSpineAlong]; exact hs)).elim
        next T n cons hd τs vs ηs ζ φ i =>
          cases cons with
          | true => exact (hn (by simp only [Value.LoanSpineAlong]; exact ⟨c, hc, hs⟩)).elim
          | false => exact .inl ⟨T, n, hd, τs, vs, ηs, ζ, φ, i, rfl, rfl⟩
        next T n τs vs V i =>
          exact (hn (by simp only [Value.LoanSpineAlong]; exact ⟨c, hc, hs⟩)).elim
        next =>
          simp only [Option.some.injEq] at hc
          subst hc
          exact (hn (by simp only [Value.LoanSpineAlong]; exact hs)).elim
        next a τ_p β τ_f c' => exact .inr (.inl ⟨a, τ_p, β, τ_f, c', rfl, rfl⟩)
        next a τ_p τ_c β τ_f c' => exact .inr (.inr ⟨a, τ_p, τ_c, β, τ_f, c', rfl, rfl⟩)
        next => cases hc
      · obtain ⟨Q, e', R, X, c', hP, hr, hc', hs', hX⟩ :=
          Value.PinAlong.innermostOpaque_m570B hpc hs
        exact ⟨e :: Q, e', R, X, c', by rw [hP]; rfl,
          Read.cons_iff.mpr ⟨c, Value.pinChildAt_childAt hc, hr⟩, hc', hs', hX⟩

/-- **The fold / activated split of the pass residue** (round m570B, R0; F2 of
    `reports/bc3-wI-m560.md`): the path of a subject read at an invisible pin path of a binding
    passes, at its innermost opaque node, an UNANCHORED HEADED fold (case F: the field below is a
    loan spine — the shape `hnRD` of the residue reads) or an activated reserved borrow / loan
    (case A: its content below is a loan spine). Anchors by `Read.adt_anchor_none`, the header by
    the fold's well-formedness (`cons = false ↔ αs? ≠ none`). -/
theorem Env.passOpaqueSplit_m570B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π_b : Path} {x : String}
    {root : Value} (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hpa : root.PinAlong π_b.projs) (hnv : ¬ Ω.VisiblePath π_b) :
    (∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
        (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
        (f : Value),
      π_b.projs = Q₀ ++ .field k :: R ∧
      Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
      f.LoanSpineAlong false R) ∨
    (∃ (Q R : PathElems) (u c : Value), π_b.projs = Q ++ .loan :: R ∧ Read root Q u ∧
      u.childAt .loan = some c ∧ c.LoanSpineAlong false R ∧
      ((∃ (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
          u = .activatedResBorrow a τ_p β τ_f c) ∨
        (∃ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
          u = .activatedResLoan a τ_p τ_c β τ_f c))) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hns : ¬ root.LoanSpineAlong false π_b.projs := fun hl =>
    hnv ⟨x, root, hget, Value.LoanSpineAlong.visible_m471B _ hl (hwf.bindingsWf _ hmem).variantsGuarded_m638⟩
  obtain ⟨Q, e, R, X, c, hP, hrX, hc, hs, hX⟩ := Value.PinAlong.innermostOpaque_m570B hpa hns
  have hpaQ : root.PinAlong Q := Value.PinAlong.prefix_of_append Q (hP ▸ hpa)
  rcases hX with ⟨T, n, hd, τs, vs, ηs, ζ, φ, k, rfl, rfl⟩ | ⟨a, τ_p, β, τ_f, c', rfl, rfl⟩ |
    ⟨a, τ_p, τ_c, β, τ_f, c', rfl, rfl⟩
  · obtain rfl := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrX hpaQ.bot_not_mem
    have hwfX := Value.WellFormed.read_at_spine hrX (hwf.bindingsWf _ hmem)
      (Value.PinAlong.foldedSpine Q hpaQ)
    obtain ⟨-, -, hcons, -⟩ := hwfX
    cases hd with
    | none => exact absurd (hcons.mpr rfl) (by simp)
    | some p =>
        obtain ⟨αs, θ₀⟩ := p
        exact .inl ⟨Q, R, k, T, n, αs, θ₀, τs, vs, ηs, φ, c, hP, hrX, hc, hs⟩
  · simp only [Value.pinChildAt, Option.some.injEq] at hc
    subst hc
    exact .inr ⟨Q, R, _, c', hP, hrX, rfl, hs, .inl ⟨a, τ_p, β, τ_f, rfl⟩⟩
  · simp only [Value.pinChildAt, Option.some.injEq] at hc
    subst hc
    exact .inr ⟨Q, R, _, c', hP, hrX, rfl, hs, .inr ⟨a, τ_p, τ_c, β, τ_f, rfl⟩⟩

end BorrowCheck.LLBCA

end
