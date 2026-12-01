module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitCascade
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitPin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlCases
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlAdt
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.BC.Proofs.BotPremises
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCrossKeepRec
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCrossKeepGen
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormPinD115
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitOSV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCandDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCrossTopWrap215
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndKitCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersExitPass252
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DeadGoodPath256
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeExit315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFormsPin315

/-!
# SYNC at the End's exit: ActLOWER re-choosing an in-fold activated loan's future as the field
image (round m335A, R2 of `reports/bc3-wI-m330.md`)

`reports/bc3-wI-m330.md` cp. 4.2 (design), `reports/bc3-wC-m331.md` cp. 3 / 5 (T9: SYNC's BC core
is right in the CURRENT frame, `sync_header_m331C`, `sync_wrap_recheck_m331C`; it is NOT an
ActLOWER in an outer frame, `sync_outer_fails_closed_m331C`; it needs the `TyRef0` clause dropped,
`sync_not_tyRef0_m331C`, done in round m335A R1).

**SYNC**: in the current frame, an activated reserved loan `u = ARL(a, τ_p, τ_c, β, τ_f, c)` read at
a structural path `P` of the field `k` of a folded value `K` (anchor `none`) whose field typing
reaches `u` by the Subtype-ReservedLoan congruence at the field image `⌊α' res (P'|C') β' F⌋`
(`Env.ActSyncData_m335A`) gets the future type `F`, its content KEPT: an `Env.ActLowerStep`
(`Env.actLower_sync_m335A`) — header `res_loan(…, τ_f) ≤ res_loan(…, F)` by the congruence's future
premise, the content's re-check `toBC c ≤ mut_loan β τ_f ≤ mut_loan β F`, the field re-check by the
field typing's rebuild with the future premise `F ≤ F`. The `eraseLifetimes` clause of
`Env.ActLowerStep` (kept: it has readers) is the data's premise `F.eraseLifetimes =
τ_f.eraseLifetimes`. After SYNC the node's re-check type is BC-visible, so the walk's (R) candidate
test is run against it (`Env.exitLiveWalk_syncCandR_m335A`, `ExitLive.lean`).

Also here: the position transports of the step (`Env.fksFresh_sameChildren_m335A`,
`Env.ArlDeadRegionProtOn.of_sameChildrenInvis_m335A`), and three lemmas moved unchanged (same
names) from `Reorg/FoldPassInvisible.lean` (`Value.alphaS_le_alphaAt_foldPass`) and
`Reorg/ActRaiseProducer276.lean` (`Env.alphaS_retarget_m276A`, `Env.foldFieldNode_facts_m276A`),
which import this file through `ExitLive.lean`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ## Moved lemmas (round m335A; names unchanged) -/

/-- The BC index along a structural path (filtered by the borrows' views) is below the LLBCα
    index (filtered by their initial lifetimes), when every view is below its initial lifetime. -/
theorem Value.alphaS_le_alphaAt_foldPass {Γ : BC.LftCtx} : ∀ (R : PathElems) {v : Value}
    {Α Α' : BC.LftSet}, v.StructAlong R →
    (∀ R₁ R₂ ℓ α₀ α τ_p_0 τ_p w, R = R₁ ++ .deref :: R₂ →
      Read v R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftLe Γ α (some α₀)) →
    (∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) →
    ∀ β ∈ BC.Ty.alphaS Γ Α v.toBC (PathElems.toBCS R),
      ∃ γ ∈ Value.alphaAt Γ Α' v R, BC.LftLe Γ β γ
  | [], v, Α, Α', _, _, h => by
      have h0 : BC.Ty.alphaS Γ Α v.toBC [] = Α := by
        cases v.toBC <;> rfl
      simpa only [PathElems.toBCS, h0, Value.alphaAt] using h
  | e :: R, v, Α, Α', hs, hv, h => by
      have hv' : ∀ {c : Value}, v.childAt e = some c →
          ∀ R₁ R₂ ℓ α₀ α τ_p_0 τ_p w, R = R₁ ++ .deref :: R₂ →
            Read c R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftLe Γ α (some α₀) :=
        fun hc R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
          hv (e :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl) (Read.cons_iff.mpr ⟨_, hc, hr⟩)
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              simp only [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, Value.alphaAt,
                List.getElem?_map, hc, Option.map_some]
              exact Value.alphaS_le_alphaAt_foldPass R hs' (hv' (by simpa [Value.childAt] using hc)) h
          | _ => exact (show False from hs).elim
      | box c =>
          cases e with
          | deref =>
              simp only [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, Value.alphaAt]
              exact Value.alphaS_le_alphaAt_foldPass R hs (hv' rfl) h
          | _ => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
          cases e with
          | deref =>
              have hα := hv [] R ℓ α₀ α τ_p_0 τ_p c rfl (.base rfl rfl)
              simp only [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, Value.alphaAt,
                BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt]
              refine Value.alphaS_le_alphaAt_foldPass R hs (hv' rfl) fun β hβ => ⟨β, ?_, .reflOld rfl⟩
              obtain ⟨hl, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
              obtain ⟨γ', hγ', hγγ'⟩ := h γ hγ
              exact BC.LftSet.mem_filterLe.mpr ⟨hl, .trans hle hα, γ', hγ', .trans hβγ hγγ'⟩
          | _ => exact (show False from hs).elim
      | adt T n cons h' τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hs'⟩ := hs
                  simp only [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, Value.alphaAt,
                    List.getElem?_map, hc, Option.map_some]
                  exact Value.alphaS_le_alphaAt_foldPass R hs'
                    (hv' (by simpa [Value.childAt] using hc)) h
              | _ => exact (show False from hs).elim
          | false =>
              cases e with
              | _ => exact (show False from hs).elim
      | _ =>
          cases e with
          | _ => exact (show False from hs).elim


/-- **The BC index of the field typing along a structural path is below the node's LLBCα index**
    (`Value.alphaS_le_alphaAt_foldPass`; the views of the crossed borrows are below their initial
    lifetimes, `Env.WellFormed.view_le_init`). -/
theorem Env.alphaS_retarget_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q₀ (.adt T n false hd τs vs ηs ζ φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) :
    BC.AlphaRetarget (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P))
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hview : ∀ R₁ R₂ ℓ' α₀' α' τ_p_0' τ_p' w', P = R₁ ++ .deref :: R₂ →
      Read vs[k] R₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') →
      BC.LftLe (Env.hctx Γ Ω) α' (some α₀') :=
    fun R₁ _ ℓ' α₀' α' τ_p_0' τ_p' w' _ hr₁ => hwf.toWellFormed.view_le_init
      (EnvRead.base (π := ⟨i, Q₀ ++ .field k :: R₁⟩) hl
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr₁)))
  have hle := Value.alphaS_le_alphaAt_foldPass
    (Α := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) (Α' := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
    P hP hview (fun β hβ => ⟨β, hβ, .refl⟩)
  exact fun β hβ => .inr (hle β hβ)


/-- The node read at a structural path of a folded field: well formed at its index, valid,
    hidden lifetimes live, anchors dead. -/
theorem Env.foldFieldNode_facts_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N) :
    N.WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) ∧
      N.AllValidLifetimes (Env.hctx Γ Ω) ∧ N.HiddenLive (Env.hctx Γ Ω) ∧
      N.AnchorsDead (Env.hctx Γ Ω) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hPf := Value.StructAlong.foldedSpine P hP
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P) := ⟨vs[k], List.getElem?_eq_getElem hk, hPf⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: P⟩ N := .base hl hrAll
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  exact ⟨hnwf, (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll,
    fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη)),
    Read.anchorsDead_of_binding hhw hmem hrAll hbot⟩

/-! ## SYNC: the data and the producer -/

/-- Proof-only (round m335A): **an activated reserved loan with its future type re-chosen**
    (identity on every other value). -/
def Value.arlSetFuture_m335A : Value → BC.Ty → Value
  | .activatedResLoan a τ_p τ_c β _ c, F => .activatedResLoan a τ_p τ_c β F c
  | v, _ => v

@[simp] theorem Value.arlSetFuture_arl_m335A (a : Option Lifetime) (τ_p τ_c : BC.Ty)
    (β : Option Lifetime) (τ_f F : BC.Ty) (c : Value) :
    (Value.activatedResLoan a τ_p τ_c β τ_f c).arlSetFuture_m335A F =
      .activatedResLoan a τ_p τ_c β F c := rfl

/-- Proof-only (round m335A): **the SYNC data at the node `u` read at `Q`**: `Q` crosses the folded
    value `K` (anchor `none`) at the folded spine `Q₀`, `u` is an activated reserved loan
    `ARL(a, τ_p, τ_c, β, τ_f, c)` at the structural path `P` of `K`'s field `k`, and the field
    typing reaches it by the Subtype-ReservedLoan congruence at the field image
    `⌊α' res (P'|C') β' F⌋` (the congruence's premises at the BC index of the position, `hge`,
    `hle`, `hp`, `hc`, `hf`, and the field typing's rebuild there, `hreb`, the congruent outcome of
    `BC.SubtypeTF.structPath_inv`), the image well formed and valid, and the new future has the
    old one's erased shape (the `eraseLifetimes` clause of `Env.ActLowerStep`). -/
def Env.ActSyncData_m335A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (u : Value) (F : BC.Ty) : Prop :=
  ∃ (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (hk : k < vs.length) (P : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (c : Value) (T_d : BC.TypeDecl)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (α' : Option Lifetime) (P' C' : BC.Ty) (β' : Option Lifetime),
    Q = Q₀ ++ .field k :: P ∧ root.FoldedSpineAlong Q₀ ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    vs[k].StructAlong P ∧ Read vs[k] P u ∧ u = .activatedResLoan a τ_p τ_c β τ_f c ∧
    D.HasTypeDecl T T_d ∧
    (∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS P)
        (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P)) w (.resLoan α' P' C' β' F) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    (BC.Ty.resLoan α' P' C' β' F).WellFormed D Δ.toBC ∧
    BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.resLoan α' P' C' β' F) ∧
    BC.LftGe (Env.hctx Γ Ω) a α' ∧ BC.LftLe (Env.hctx Γ Ω) β β' ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ P' τ_p ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
      (BC.LftSet.filterLe (Env.hctx Γ Ω) a
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P))) τ_c C' ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P)) τ_f F ∧
    F.eraseLifetimes = τ_f.eraseLifetimes

/-- **SYNC is an ActLOWER** (round m335A, the producer of R2): from the SYNC data at the node `u`
    read at `Q` in the named binding `i` of the CURRENT frame, with (CF) at the node's position
    (`hcf`; the walk's violator gives it, `Env.WalkViolator.crossNonSubj_m230I`), the node with its
    future re-chosen as the field image `F` (content kept) is written by an `Env.ActLowerStep`. -/
theorem Env.actLower_sync_m335A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {u : Value} {F : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q⟩) (hsd : Env.ActSyncData_m335A D Δ Γ Ω root Q u F) :
    ∃ out, Write root Q (u.arlSetFuture_m335A F) out ∧
      Env.ActLowerStep D Δ Γ i Ω (Ω.update i out) := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, c, T_d, hk', α', P', C',
    β', rfl, hQ₀, hrK, hP, hrN, rfl, hT, hreb, hwfQ, hvQ, hge, hle, hp, hc, hf, herase⟩ := hsd
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hnwf, halN, -, -⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hrK hk hP hrN
  have hret := Env.alphaS_retarget_m276A hwf hget hrK hk hP
  have hnwf₀ := hnwf
  obtain ⟨-, hNty, -, hcty⟩ := hnwf₀
  obtain ⟨hpc, -, hwp, hwc, -, hcla, hclb⟩ := BC.Ty.WellFormed.resLoan_iff.mp hNty
  obtain ⟨-, hcPF, hwP', -, hwF, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwfQ
  obtain ⟨-, -, -, -, hvF⟩ := BC.Ty.ValidLifetimes_resLoan.mp hvQ
  have hpF : BC.Compat D τ_p F := (hp.toSubtype.wf_compat hD hwP').symm.trans hcPF
  have hfA : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) τ_f F :=
    hf.toSubtype.retarget_alpha hret
  obtain ⟨f', hwP⟩ := read_write_exists hrN (Value.activatedResLoan a τ_p τ_c β F c)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  refine ⟨out, Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK,
    x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, F, c, f',
    hget, hQ₀, hrK, hwK, Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀,
    Value.StructAlong.loanSpine P hP, hrN, hwP,
    .resLoan rfl rfl .refl .refl .refl .refl hfA,
    BC.Ty.WellFormed.resLoan_iff.mpr ⟨hpc, hpF, hwp, hwc, hwF, hcla, hclb⟩, hvF,
    .trans hcty (.mutLoan rfl rfl .refl hfA), ?_, hnwf, ?_,
    ⟨herase, fun h => absurd hcur (Nat.not_lt.mpr h), fun _ => hcf⟩, rfl⟩
  · intro P₁ S y hPS hy _ a' ha'
    by_cases hS : S = []
    · subst hS
      simp only [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrN
      simp [Value.hardInitLfts] at ha'
    · rw [Value.StructAlong.hardInit_strict P₁ (hPS ▸ hP) hS hy] at ha'
      exact absurd ha' (Finset.notMem_empty a')
  · intro T_d' hT' _
    cases hT.unique hT'
    simpa only [BC.LftCtx.killOpt] using (hreb _ _ (Write.toBC_replaceAt_struct P hP hrN hwP)
      (.resLoan (by simp [Value.toBC]) rfl hge hle hp hc (.refl rfl) hwP')).toSubtype

/-! ## NRAISE (R2⁺): the data and the producer -/

/-- Proof-only (round m335A): **an ADT value with its type arguments re-chosen** (identity on every
    other value). -/
def Value.adtSetTys_m335A : Value → List BC.Ty → Value
  | .adt T n cons h _ vs ηs ζ φ, τs' => .adt T n cons h τs' vs ηs ζ φ
  | v, _ => v

@[simp] theorem Value.adtSetTys_adt_m335A (T : String) (n : Nat) (cons : Bool)
    (h : Option AdtHeader) (τs τs' : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n cons h τs vs ηs ζ φ).adtSetTys_m335A τs' = .adt T n cons h τs' vs ηs ζ φ :=
  rfl

/-- Proof-only (round m335A, R2⁺ of `reports/bc3-wI-m334.md`): **the NRAISE data at the folded
    value `K₁` read at the structural path `P` of the field `k` of the folded value `K` (anchor
    `none`) at the folded spine `Q₀`**: `K₁` is unanchored, the field typing of `K` reaches `K₁`'s
    position congruently at the image `T₁<αs₁; τs'₁>` (the rebuild `hreb` of
    `BC.SubtypeTF.structPath_inv`'s congruent outcome, with `K₁`'s lifetime arguments kept), the new
    type arguments are related to the old ones by the declared variance (Subtype-Adt's premises),
    well formed and valid, and have the old ones' erased shape. -/
def Env.NRaiseData_m335A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q₀ : PathElems) (k : Nat) (P : PathElems) (K₁ : Value)
    (τs'₁ : List BC.Ty) : Prop :=
  ∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (φ : Bool) (hk : k < vs.length) (T₁ : String)
    (n₁ : Nat) (αs₁ : List (Option Lifetime)) (θ₁ : BC.Ty) (τs₁ : List BC.Ty)
    (vs₁ : List Value) (ηs₁ : List Lifetime) (φ₁ : Bool) (T_d T_d₁ : BC.TypeDecl)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hlenτ : τs₁.length = τs'₁.length),
    K₁ = .adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁ ∧
    root.FoldedSpineAlong Q₀ ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    vs[k].StructAlong P ∧ Read vs[k] P K₁ ∧ D.HasTypeDecl T T_d ∧ D.HasTypeDecl T₁ T_d₁ ∧
    (∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS P) K₁.toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P)) w (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs'₁) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    (∀ j (hj : j < τs₁.length), BC.SubtypeMV D Δ.toBC (Env.hctx Γ Ω) (T_d₁.adtMode j .regular)
      (T_d₁.tyVarVariance j) τs₁[j] (τs'₁[j]'(hlenτ ▸ hj))) ∧
    (∀ v ∈ τs'₁, BC.Ty.WellFormed D Δ.toBC v) ∧
    (∀ v ∈ τs'₁, v.ValidLifetimes (Env.hctx Γ Ω)) ∧
    τs'₁.map BC.Ty.eraseLifetimes = τs₁.map BC.Ty.eraseLifetimes

/-- The lifetime arguments of a folded value's BC view, as the BC view writes them. -/
theorem BC.flatMap_lift_eq_map_ofOpt_m335A (l : List (Option Lifetime)) :
    List.flatMap (fun a => [Option.map BC.LftVar.free a]) l = List.map BC.LftVar.ofOpt l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [BC.LftVar.ofOpt, ih]

/-- **NRAISE is an `Env.NestedRaiseStep_m334I`** (round m335A, the producer of R2⁺): from the
    NRAISE data at `K₁` in the named binding `i` of the CURRENT frame, with (CF) at its position,
    `K₁` with its type arguments re-chosen (fields kept) is written by an NRAISE step (round m420A:
    the NRAISE-L instance with the lifetime arguments kept, `αs'₁ := αs₁`). -/
theorem Env.nestedRaise_m335A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q₀ : PathElems} {k : Nat} {P : PathElems} {K₁ : Value} {τs'₁ : List BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q₀ ++ .field k :: P⟩)
    (hd : Env.NRaiseData_m335A D Δ Γ Ω root Q₀ k P K₁ τs'₁) :
    ∃ out, Write root (Q₀ ++ .field k :: P) (K₁.adtSetTys_m335A τs'₁) out ∧
      Env.NestedRaiseStep_m334I D Δ Γ i Ω (Ω.update i out) := by
  obtain ⟨T, n, αs, θ₀, τs, vs, ηs, φ, hk, T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, φ₁, T_d, T_d₁, hk',
    hlenτ, rfl, hQ₀, hrK, hP, hrN, hT, hT₁, hreb, hτ, hτwf, hτval, herase⟩ := hd
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hnwf, -, -, -⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hrK hk hP hrN
  obtain ⟨hleaf, hwf'⟩ := Subtype.raiseFoldedHeader_m335A hD hT₁ hlenτ hτ hτwf hnwf
  obtain ⟨f', hwP⟩ := read_write_exists hrN
    (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hαval : ∀ a ∈ αs₁, BC.LftValid (Env.hctx Γ Ω) a := by
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hrN' : EnvRead Ω ⟨i, Q₀ ++ .field k :: P⟩
        (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
      .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN))
    exact (hwf.allLive_read_hctx hrN').1
  refine ⟨out, Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK,
    x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P, T₁, n₁, αs₁, αs₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, f', hget, hQ₀, hrK, hwK,
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀,
    Value.StructAlong.loanSpine P hP, hrN, hwP, hleaf, hwf', hτval, hαval, ?_, ?_, herase, hcur,
    hcf, rfl⟩
  · intro P₁ S y hPS hy _ a' ha'
    by_cases hS : S = []
    · subst hS
      simp only [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrN
      simp [Value.hardInitLfts] at ha'
    · rw [Value.StructAlong.hardInit_strict P₁ (hPS ▸ hP) hS hy] at ha'
      exact absurd ha' (Finset.notMem_empty a')
  · intro T_d' hT' _
    cases hT.unique hT'
    simpa only [BC.LftCtx.killOpt] using (hreb _ _ (Write.toBC_replaceAt_struct P hP hrN hwP)
      (.refl (by
        simp only [Value.toBC]
        congr 1
        exact BC.flatMap_lift_eq_map_ofOpt_m335A αs₁))).toSubtype

/-! ## SYNC: the position transports -/

/-- **A write of a node with the same children at an invisible position keeps
    `Env.ArlDeadRegionProtOn`** (`Env.ArlDeadRegionProtOn.of_sameChildren` with its premise "the new
    node is no activated reserved loan" replaced by "the position is not visible": a visible
    activated reserved loan of the target is not the written node). -/
theorem Env.ArlDeadRegionProtOn.of_sameChildrenInvis_m335A {S : String → Prop} {K : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {root old nt : Value} (h : Env.ArlDeadRegionProtOn S K Ω)
    (hl : Ω.lookup π.pos = some root) (hm : Read root π.projs old) (hpa : root.PinAlong π.projs)
    (hnvis : ¬ root.VisibleAlong π.projs)
    (hw : EnvWrite Ω π nt Ω') (hc : ∀ e, old.childAt e = nt.childAt e)
    (hvc : ∀ e, nt.visibleChildAt e = old.visibleChildAt e)
    (hpc : ∀ e, nt.pinChildAt e = old.pinChildAt e)
    (hnmb : ∀ ℓ α₀ a τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hK : Env.hctx K Ω' = Env.hctx K Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hP : Env.prot K Ω' = Env.prot K Ω) : Env.ArlDeadRegionProtOn S K Ω' := by
  intro i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK hrM
    hpa' hst hb hh
  rw [hP]
  rw [hK] at hb
  rw [hhid] at hh
  have hw₀ := hw
  obtain ⟨hl₀, hwr, hΩ⟩ := hw₀
  rename_i root₀ out
  obtain rfl : root₀ = root := Option.some.inj (hl₀.symm.trans hl)
  subst hΩ
  obtain ⟨⟨b₀, r₀⟩, hget₀, hr₀e⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root₀ at hr₀e
  subst hr₀e
  have hlen := Env.curFrame_bindings_length_update Ω π.pos out
  rw [hlen] at hi
  have hbind := Env.bindings_update Ω π.pos out hget₀
  have hget' := hget
  rw [hbind] at hget
  by_cases hpos : i = π.pos
  · subst hpos
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₀).1] at hget
    simp only [Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    have hl' : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget']
    -- visibility of `Q`
    have hvis₀ : r₀.VisibleAlong Q := by
      by_cases hQ : ∃ (e : PathElem) (S' : PathElems), Q = π.projs ++ e :: S'
      · obtain ⟨e, S', rfl⟩ := hQ
        obtain ⟨hvπ, hvn⟩ := (Read.visibleAlong_append hwr.readback (e :: S')).mp hvis
        have hvπ₀ := (hwr.visibleAlong_iff π.projs fun e' S'' h' => by
          have := congrArg List.length h'
          simp at this).mp hvπ
        obtain ⟨d, hd, hdv⟩ := Value.visibleAlong_cons.mp hvn
        rw [hvc e] at hd
        exact (Read.visibleAlong_append hm (e :: S')).mpr
          ⟨hvπ₀, Value.visibleAlong_cons.mpr ⟨d, hd, hdv⟩⟩
      · exact (hwr.visibleAlong_iff Q fun e S' h' => hQ ⟨e, S', h'⟩).mp hvis
    -- the activated reserved loan of the source
    obtain ⟨c₀, hrK₀⟩ : ∃ c₀, Read r₀ Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) := by
      rcases EnvWrite.keepPin_read_back hl hm hpa hw hc (ρ := ⟨π.pos, Q⟩) (.base hl' hrK) with
        ⟨hρ, -⟩ | hr₀ | ⟨e, S', y, -, -, hry, hwy, -⟩
      · have hQπ : Q = π.projs := congrArg Path.projs hρ
        subst hQπ
        exact absurd hvis₀ hnvis
      · cases hr₀ with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨c, hr₂⟩
      · obtain ⟨c₀, rfl⟩ := Write.cons_inv_activatedResLoan hwy
        cases hry with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨c₀, hr₂⟩
    -- the mutable borrow of the source
    obtain ⟨w₀, hrM₀⟩ : ∃ w₀, Read r₀ (Q ++ .loan :: .loan :: R)
        (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w₀) := by
      rcases EnvWrite.keepPin_read_back hl hm hpa hw hc
          (ρ := ⟨π.pos, Q ++ .loan :: .loan :: R⟩) (.base hl' hrM) with
        ⟨-, he⟩ | hr₀ | ⟨e, S', y, -, -, hry, hwy, -⟩
      · exact absurd he.symm (hnmb _ _ _ _ _ _)
      · cases hr₀ with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨w, hr₂⟩
      · obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwy
        cases hry with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨w₀, hr₂⟩
    -- the pin path
    have hpa₀ : r₀.PinAlong (Q ++ .loan :: .loan :: R) := by
      by_cases hext : ∃ T, Q ++ .loan :: .loan :: R = π.projs ++ T
      · obtain ⟨T, hT⟩ := hext
        rw [hT] at hpa' ⊢
        have hnt : nt.PinAlong T := hpa'.append_left hwr.readback
        have hold : old.PinAlong T := by
          cases T with
          | nil => trivial
          | cons e T =>
              obtain ⟨d, hd, hdp⟩ := Value.pinAlong_cons.mp hnt
              rw [hpc e] at hd
              exact Value.pinAlong_cons.mpr ⟨d, hd, hdp⟩
        exact Value.PinAlong.append_read hold hpa hm
      · exact hwr.pinAlong_back hpa' fun U hU => hext ⟨U, hU⟩
    exact h π.pos x r₀ Q R a τ_p₁ τ_c₁ β τ_f c₀ ℓ α₀ α τ_p_0 τ_p w₀ b τ'_p τ'_c hi hget₀ hSx
      hvis₀ hrK₀ hrM₀ hpa₀ hst hb hh
  · rw [List.getElem?_set_ne (Ne.symm hpos)] at hget
    exact h i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK
      hrM hpa' hst hb hh

/-- **The fresh kill-steps of a write of a node with the same children, no mutable borrow**, below
    the content container `K` read at `Q₀` (the ActLOWER of SYNC): the borrows below the new node
    are the old node's (kept); the others are crossed strictly above it, below `K`, whose clauses
    are the premise `hcross`. -/
theorem Env.fksFresh_sameChildren_m335A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {root out K old nt : Value} {Q₀ P : PathElems}
    {e₀ : PathElem} (hget : Ω.bindings[i]? = some (b, root)) (hrK : Read root Q₀ K)
    (hct : K.IsContentContainer) (hr : Read root (Q₀ ++ e₀ :: P) old)
    (hw : Write root (Q₀ ++ e₀ :: P) nt out) (hch : ∀ e, nt.childAt e = old.childAt e)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hcross : ∀ (q : Path) (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty)
      (u : Value) (S S' : PathElems), q.pos = i → S ≠ [] → Q₀ ++ e₀ :: P = q.projs ++ S →
      q.projs = Q₀ ++ e₀ :: S' → EnvRead (Ω.update i out) q (.mutBorrow ℓ β₀ β' σ_0 σ u) →
      (∃ u₀, EnvRead Ω q (.mutBorrow ℓ β₀ β' σ_0 σ u₀)) →
      Env.FksAt D Δ Γ (Ω.update i out) q β₀ β' σ u) :
    Env.FksFresh D Δ Γ Ω (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwE : EnvWrite Ω ⟨i, Q₀ ++ e₀ :: P⟩ nt (Ω.update i out) := .base hl hw rfl
  intro q ℓ β₀ β' σ_0 σ u hr' hnk
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q₀) (e₀ := e₀) (P := P) rfl hrK hct hr'
      hnk with ⟨S, rfl, hn⟩ | ⟨hqpos, hex, S, S', hSne, hproj, hq'⟩
  · exfalso
    cases S with
    | nil => exact hnmb _ _ _ _ _ _ (Read.det hn (.base rfl rfl)).symm
    | cons e T =>
        obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hn
        rw [hch e] at hd
        exact hnk ⟨u, .base hl (by
          simpa only [Path.append_projs] using hr.append (Read.cons_iff.mpr ⟨d, hd, hdr⟩)), rfl⟩
  · exact hcross q ℓ β₀ β' σ_0 σ u S S' hqpos hSne hproj hq' hr' hex

/-- **Reads strictly below a node rewritten with the same children are kept, both ways.** -/
theorem Write.read_below_iff_m335A {root out old nt y : Value} {Q S : PathElems}
    (hr : Read root Q old) (hw : Write root Q nt out) (hch : ∀ e, nt.childAt e = old.childAt e)
    (hS : S ≠ []) : Read out (Q ++ S) y ↔ Read root (Q ++ S) y := by
  obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hS
  constructor
  · intro hx
    obtain ⟨z, hz, hzx⟩ := Read.split hx
    cases Read.det hz hw.readback
    obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hzx
    exact hr.append (Read.cons_iff.mpr ⟨d, (hch e) ▸ hd, hdr⟩)
  · intro hx
    obtain ⟨z, hz, hzx⟩ := Read.split hx
    cases Read.det hz hr
    obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hzx
    exact hw.readback.append (Read.cons_iff.mpr ⟨d, (hch e).trans hd, hdr⟩)

/-- **A mutable borrow after a write of a node with the same children (no mutable borrow) was a
    mutable borrow with the same signature at the same position before.** -/
theorem EnvWrite.mutBorrow_back_sameChildren_m335A {Ω Ω' : Env} {p q : Path}
    {root old nt : Value} (hw : EnvWrite Ω p nt Ω') (hl : Ω.lookup p.pos = some root)
    (hr : Read root p.projs old) (hch : ∀ e, nt.childAt e = old.childAt e)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) {ℓ : LoanId}
    {β₀ : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {u : Value}
    (hx : EnvRead Ω' q (.mutBorrow ℓ β₀ β' σ_0 σ u)) :
    ∃ u₀, EnvRead Ω q (.mutBorrow ℓ β₀ β' σ_0 σ u₀) := by
  rcases EnvWrite.read_cases hw hx with ⟨-, h₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, -, hS, old', hold, hwo⟩
  · exact ⟨u, h₀⟩
  · cases S with
    | nil => exact absurd (Read.det hn (.base rfl rfl)).symm (hnmb _ _ _ _ _ _)
    | cons e T =>
        obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hn
        exact ⟨u, .base hl (by
          simpa only [Path.append_projs] using hr.append (Read.cons_iff.mpr ⟨d, (hch e) ▸ hd, hdr⟩))⟩
  · obtain ⟨e, T, rfl⟩ := List.exists_cons_of_ne_nil hS
    obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwo
    exact ⟨w₀, hold⟩

/-- **A W-DR candidate is a gated `Env.ExitWrapDRStepAct`, from the FKS-free part of `sim_inv`**
    (round m335A: `Env.ExitWrapDRStepG.of_wdrCand_m157A` with `Env.SimInvariantPending` weakened to
    `Env.SimInvariantCore`, which is all it reads — for the post-SYNC state, where only the
    FKS-free part is carried by the cascade, `Env.ExitCascadeStep.facts`). -/
theorem Env.ExitWrapDRStepG.of_wdrCandCore_m335A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root out : Value} {Q : PathElems} {u c c' : Value} {τ_s : BC.Ty} {P : PathElems}
    {n d : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c)
    (hcand : Env.ActWDRCand_m157A D Δ Γ Ω root Q c τ_s P n d c')
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) :
    Env.ExitWrapDRStep D Δ Γ Ω (Ω.update i out) ∧ Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hP, hrc, hdw, hwP, hleaf, hdwf, hdal, hre, hhf, hkT⟩ := hcand
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hstep : Env.ExitWrapDRStepAct D Δ Γ Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc, hdw,
      hwP, hleaf, hdwf, hdal, hre, hhf, hmb, fun _ => .inl hkT, rfl⟩
  obtain ⟨-, hwf', -, -, -, -, -, -⟩ :=
    hstep.reorg hwf hinv.borrowDepAcyclic hinv.closedCycles
  have hget₁ : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hmem₁ : (BC.Binder.named x, out) ∈ (Ω.update i out).bindings := List.mem_of_getElem? hget₁
  have hwfo : ∀ (S : PathElems) (v : Value), Read out S v → v.WeakWellFormed D Δ :=
    fun S v hr => ((hwf'.bindingsWf _ hmem₁).weak hD).read hr
  obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, -⟩ := hmb
  exact ⟨.inl hstep, Env.ExitWrapDRGate.of_actKept_m157A hD hget hrK hwK hs hc hrc hwP hdw
    (Value.not_bot_of_read_mutBorrow hR hbR) hwfo hkT⟩

end BorrowCheck.LLBCA

end
