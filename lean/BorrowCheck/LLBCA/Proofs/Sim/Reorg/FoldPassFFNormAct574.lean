module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFFNorm574
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActChain481
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassSlrW570

/-!
# The fold pass: FF-NORM then ActNUNFOLD, and the non-struct (L1) (round m574B, FN-P)

`reports/bc3-wB-m574.md`. The activated twin of `fold_pass_ffNormUnfold_m574B`: an existential-free
nested fold `K` at a loan spine of the content of a current-frame activated node `u` (an
`Env.ActUnfoldCand_m574B`) is normalized (`Env.FFNormStep_m564`, along the folded spine through `u`'s
content) and then unfolded in place by the pass's ActNUNFOLD (`Env.PassActUnfold_m481A`), whose
re-check of `u`'s content against its stored type is derived from the LOCAL node fact (the new
content is below the old one at every index, `BC.SubtypeTF.replaceIn_le`,
`Value.unfold_toBC_sub_ff_m482I`) — no stored R10.3, no view-filtered well-formedness.

* `Env.ActUnfoldCand_m574B`, `Env.passActUnfoldLoc_m574B`, `fold_pass_ffNormActUnfold_m574B`;
* `Env.PassUFReachA_m574B` — the dispatcher's NUNFOLD-first condition with both candidates, and its
  move `fold_pass_ufReachA_m574B`;
* `Env.PassResLeftNS_m574B`, `Env.PassResLeftN_m570B.nonStruct_m574B` — without a candidate, the
  pass residue's case F ((L1) of `Env.PassResLeft_m518B`) is at a fold whose constructor has
  existentials (a hiding fold): an existential-free `K` below its innermost opaque ancestor (a fold
  or an activated node, `Value.PinAlong.innermostOpaque_m570B`) is a candidate.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m574B): **an ActNUNFOLD candidate of the pass** — in a current-frame named
    binding, an existential-free unanchored nested fold at a loan spine of the content of an
    activated node read along a folded spine. -/
def Env.ActUnfoldCand_m574B (D : BC.DeclCtx) (Ω : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root u c : Value) (Q R : PathElems) (τ_s : BC.Ty) (T : String)
    (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (φ : Bool) (T_d : BC.TypeDecl),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u ∧ u.actStored = some τ_s ∧
    u.childAt .loan = some c ∧ c.LoanSpineAlong false R ∧
    Read c R (.adt T n false (some (αs, θ)) τs vs [] none φ) ∧ D.HasTypeDecl T T_d ∧
    T_d.ctorExists n = []

/-- **ActNUNFOLD from the LOCAL node fact** (round m574B; `Env.passActUnfoldLSV_m481A` with its
    view-filtered well-formedness replaced by `Value.FoldedFieldsLocal`): the content re-check against
    the stored type at the node's index holds along ANY loan spine of the content (a downward move). -/
theorem Env.passActUnfoldLoc_m574B {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root u c : Value} {Q R : PathElems} {τ_s : BC.Ty} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hR : c.LoanSpineAlong false R)
    (hrN : Read c R (.adt T n false (some (αs, θ)) τs vs [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = [])
    (hloc : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).FoldedFieldsLocal D Δ
      (Env.hctx Γ Ω)) :
    ∃ c' out, Write c R (.adt T n true none τs vs [] none false) c' ∧
      Write root Q (u.actSet c') out ∧
      Write root (Q ++ .loan :: R) (.adt T n true none τs vs [] none false) out ∧
      Env.PassActUnfold_m481A D Δ Γ i Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hwfN := Value.WellFormed.read_at_spine hrN hwfc (Value.LoanSpineAlong.foldedSpine R hR)
  have hwfU := Value.WellFormed.unfoldNode hD hwfN
  obtain ⟨c', hwP⟩ := read_write_exists hrN (.adt T n true none τs vs [] none false)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hty := Value.actStored_hasType_m477A hs hc hwfu
  have hle : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      c'.toBC c.toBC := by
    have hrep := Write.toBC_replaceIn R hR hrN hwP
    refine BC.SubtypeTF.replaceIn_le hrep (hwfc.weak hD).toBCWF (fun Α' => ?_)
    exact BC.Subtype.toTransFree hD (hwfU.weak hD).toBCWF
      (Value.unfold_toBC_sub_ff_m482I hT hex hwfN hloc Α')
  have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      c'.toBC τ_s := .trans hle.toSubtype (by simpa only [HasType] using hty)
  obtain ⟨-, hw₁, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrN hwP
  exact ⟨c', out, hwP, hwK, hw₁, x, root, out, Q, u, c, c', τ_s, R, T, n, (αs, θ), τs, vs, φ, T_d,
    hget, hQ, hrK, hwK, hs, hc, hwfu, hR, hrN, hwP, hT, hex, hre, hcur, rfl⟩

/-- The content path of an activated node, from a folded spine to it, is a folded spine. -/
theorem Value.FoldedSpineAlong.actContent_m574B {u c : Value} {τ_s : BC.Ty} {R : PathElems}
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c) (hR : c.LoanSpineAlong false R) :
    u.FoldedSpineAlong (.loan :: R) := by
  cases u with
  | activatedResBorrow a τ_p β τ_f v =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact Value.LoanSpineAlong.foldedSpine R hR
  | activatedResLoan a τ_p τ_c β τ_f v =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact Value.LoanSpineAlong.foldedSpine R hR
  | _ => simp [Value.actStored] at hs

/-- **FF-NORM then ActNUNFOLD at ANY ActNUNFOLD candidate** (round m574B, FN-P): no stored R10.3.
    The composite keeps `rlTrueCount`, `openMbCount`, `arlCount_m282B` and lowers
    `foldCount_m533B`. -/
theorem fold_pass_ffNormActUnfold_m574B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hc : Env.ActUnfoldCand_m574B D Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount ∧ Ω'.arlCount_m282B = Ω.arlCount_m282B ∧
      Ω'.foldCount_m533B < Ω.foldCount_m533B := by
  obtain ⟨i, x, root, u, c, Q, R, τ_s, T, n, αs, θ, τs, vs, φ, T_d, hcur, hget, hQ, hrK, hs, hcu,
    hR, hrN, hT, hex⟩ := hc
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hQ' : root.FoldedSpineAlong (Q ++ .loan :: R) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
      ⟨hQ, Value.FoldedSpineAlong.actContent_m574B hs hcu hR⟩
  have hrN' : Read root (Q ++ .loan :: R) (.adt T n false (some (αs, θ)) τs vs [] none φ) :=
    hrK.append (Read.cons_iff.mpr ⟨c, hcu, hrN⟩)
  have hwfK := Value.WellFormed.read_at_spine hrN' (hwf.bindingsWf _ hmem) hQ'
  have hHL : ∀ k (hk : k < vs.length), vs[k].HiddenLive (Env.hctx Γ₀ Ω) := fun k hk η hη => by
    have hEk : EnvRead Ω ⟨i, (Q ++ .loan :: R) ++ [.field k]⟩ vs[k] :=
      .base hl (hrN'.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
    exact (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hEk.hidden_subset η hη))
  /- FF-NORM of `K`, through the content of `u` -/
  obtain ⟨vs', htup, hsub, hto, hloc, hwfK', hlr, hrider⟩ := Value.ffNorm_m574B hD hwfK hHL
  obtain ⟨c₁, hwP₁⟩ := read_write_exists hrN (.adt T n false (some (αs, θ)) τs vs' [] none φ)
  obtain ⟨out₁, hwK₁⟩ := read_write_exists hrK (u.actSet c₁)
  obtain ⟨-, hwAll₁, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK₁ hs hcu hrN hwP₁
  have hFN : Env.FFNormStep_m564 D Δ Γ₀ i Ω (Ω.update i out₁) :=
    ⟨x, root, out₁, Q ++ .loan :: R, T, n, αs, θ, τs, vs, vs', φ, hcur, hget, hQ', hrN', hwAll₁,
      htup, hsub, hto, hloc, hwfK', hlr, hrider, rfl⟩
  obtain ⟨hstep₁, hrl₁, hmb₁, harl₁, hfc₁⟩ := fold_pass_ffNorm_m574B hinv hdvp hFN
  /- the state after FF-NORM -/
  have hhid₁ := hstep₁.2.2.2.2.1
  have hanc₁ := hstep₁.2.2.2.2.2.1
  have hΘ : Env.hctx Γ₀ (Ω.update i out₁) = Env.hctx Γ₀ Ω :=
    Env.hctx_congr (fun a => by rw [hhid₁]) hanc₁
  have hcur₁ : i < (Ω.update i out₁).curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_update]
    exact hcur
  have hget₁ : (Ω.update i out₁).bindings[i]? = some (.named x, out₁) := by
    rw [Env.bindings_update Ω i out₁ hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hcons₁ : Env.consAnonList [] (Ω.update i out₁) = Ω.update i out₁ := by
    simp [Env.consAnonList]
  have hwf₁ : Env.WellFormedAndLive D Δ Γ₀ (Ω.update i out₁) :=
    hcons₁ ▸ hstep₁.2.1.core.wellFormedAndLive
  have hQ₁ : out₁.FoldedSpineAlong Q := (Value.FoldedSpineAlong.writeAt_iff_m18 hrK hwK₁).mpr hQ
  obtain ⟨hs₁, hc₁⟩ := Value.actSet_stored_m477A (c' := c₁) hs
  have hR₁ : c₁.LoanSpineAlong false R := Value.LoanSpineAlong.write_m574B hwP₁ hR
  have hloc₁ : (Value.adt T n false (some (αs, θ)) τs vs' [] none φ).FoldedFieldsLocal D Δ
      (Env.hctx Γ₀ (Ω.update i out₁)) := by
    rw [hΘ]
    exact hloc
  obtain ⟨c₂, out₂, -, -, hw₂, hU⟩ := Env.passActUnfoldLoc_m574B hwf₁ hget₁ hcur₁ hQ₁ hwK₁.readback
    hs₁ hc₁ hR₁ hwP₁.readback hT hex hloc₁
  obtain ⟨hstep₂, hrl₂, hmb₂⟩ := fold_pass_actUnfold_m481A (A := A) hstep₁.2.1 hstep₁.2.2.2.1 hU
  have hrAll₁ : Read out₁ (Q ++ .loan :: R) (.adt T n false (some (αs, θ)) τs vs' [] none φ) :=
    hwK₁.readback.append (Read.cons_iff.mpr ⟨c₁, hc₁, hwP₁.readback⟩)
  obtain ⟨harl₂, hfc₂⟩ := Env.unfoldWrite_arlFold_m574B hget₁ hrAll₁ hw₂
  exact ⟨_, hstep₁.trans hstep₂, by omega, by omega, by omega, by omega⟩

/-- Proof-only (round m574B, FN-P): **the dispatcher's NUNFOLD-first condition**, both candidates:
    a count-keeping pass prefix (`Env.PassKeep4_m574B`) reaching a NUNFOLD candidate
    (`Env.UnfoldCand_m533B`, a fold below a fold) or an ActNUNFOLD candidate
    (`Env.ActUnfoldCand_m574B`, a fold below an activated node). -/
def Env.PassUFReachA_m574B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx)
    (A : Lifetime → Prop) (Ω : Env) : Prop :=
  ∃ Ω₁, Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧ Env.PassKeep4_m574B Ω Ω₁ ∧
    (Env.UnfoldCand_m533B D Ω₁ ∨ Env.ActUnfoldCand_m574B D Ω₁)

theorem Env.PassUFReachA_m574B.of_reach {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (h : Env.PassUFReach_m574B D Δ Γ₀ A Ω) : Env.PassUFReachA_m574B D Δ Γ₀ A Ω := by
  obtain ⟨Ω₁, hstep, hk, hc⟩ := h
  exact ⟨Ω₁, hstep, hk, .inl hc⟩

theorem Env.PassUFReachA_m574B.of_cand {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hc : Env.UnfoldCand_m533B D Ω) : Env.PassUFReachA_m574B D Δ Γ₀ A Ω :=
  .of_reach (.of_cand hinv hdvp hc)

theorem Env.PassUFReachA_m574B.of_actCand {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hc : Env.ActUnfoldCand_m574B D Ω) : Env.PassUFReachA_m574B D Δ Γ₀ A Ω :=
  ⟨Ω, Env.FoldPassStep.refl_m435A hinv hdvp, .refl Ω, .inr hc⟩

/-- **The NUNFOLD-first move of the pass, both candidates** (round m574B, FN-P): the prefix, then
    FF-NORM ; NUNFOLD (`fold_pass_ffNormUnfold_m574B`) or FF-NORM ; ActNUNFOLD
    (`fold_pass_ffNormActUnfold_m574B`); the first three components of the measure kept, the fourth
    lowered. -/
theorem fold_pass_ufReachA_m574B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (h : Env.PassUFReachA_m574B D Δ Γ₀ A Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount ∧ Ω'.arlCount_m282B = Ω.arlCount_m282B ∧
      Ω'.foldCount_m533B < Ω.foldCount_m533B := by
  obtain ⟨Ω₁, hstep₁, ⟨hrl, hmb, harl, hfc⟩, hc | hc⟩ := h
  · obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, harl₂, hfc₂⟩ :=
      fold_pass_ffNormUnfold_m574B hstep₁.2.1 hstep₁.2.2.2.1 hc
    exact ⟨Ω₂, hstep₁.trans hstep₂, by omega, by omega, by omega, by omega⟩
  · obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, harl₂, hfc₂⟩ :=
      fold_pass_ffNormActUnfold_m574B hstep₁.2.1 hstep₁.2.2.2.1 hc
    exact ⟨Ω₂, hstep₁.trans hstep₂, by omega, by omega, by omega, by omega⟩

/-- Proof-only (round m574B): **the (L1) leftover at a fold whose constructor has existentials** —
    `Env.PassResLeftN_m570B` with `T_d.ctorExists n ≠ []` (so the fold hides lifetimes, by its
    well-formedness: in particular it is no one-constructor existential-free structure). -/
def Env.PassResLeftNS_m574B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (γs : List Lifetime)
    (Ω : Env) (root : Value) (π_b : Path) : Prop :=
  ∃ (Q₀ R : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (f : Value)
    (T_d : BC.TypeDecl),
    π_b.projs = Q₀ ++ .field k :: R ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.LoanSpineAlong false R ∧ D.HasTypeDecl T T_d ∧ T_d.ctorExists n ≠ [] ∧
    ∃ _hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      ∃ (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        Read f R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
        Env.HidBelowViewR_m515I D Δ.toBC (Env.hctx Γ Ω) (Env.FoldHidden γs Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R
          (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a ∧ ¬ root.VisibleAlong Q₀

/-- **Without a NUNFOLD / ActNUNFOLD candidate, the pass's (L1) is at a fold whose constructor has
    existentials** (round m574B, FN-P): at a current-frame binding read along a pin path, the fold
    `K` of `Env.PassResLeftN_m570B` is invisible, so its path has an innermost opaque node (a fold or
    an activated node, `Value.PinAlong.innermostOpaque_m570B`) with a loan spine below it to `K`; a
    `K` whose constructor is existential-free (hence hiding nothing, by its well-formedness) is then
    an `Env.UnfoldCand_m533B` or an `Env.ActUnfoldCand_m574B` (FF-NORM ; NUNFOLD needs no structure:
    any existential-free constructor unfolds). -/
theorem Env.PassResLeftN_m570B.nonStruct_m574B {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π_b : Path} {x : String}
    {root : Value} (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (hpa : root.PinAlong π_b.projs)
    (hnc : ¬ Env.UnfoldCand_m533B D Ω) (hna : ¬ Env.ActUnfoldCand_m574B D Ω)
    (h : Env.PassResLeftN_m570B D Δ Γ γs Ω root π_b) :
    Env.PassResLeftNS_m574B D Δ Γ γs Ω root π_b := by
  obtain ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, T_d, hP, hK, hf, hls, hT, hk', hrest⟩ := h
  have hrest' := hrest
  obtain ⟨-, -, -, -, -, -, -, -, hnvQ⟩ := hrest'
  by_cases hns : T_d.ctorExists n = []
  swap
  · exact ⟨Q₀, R, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, T_d, hP, hK, hf, hls, hT, hns, hk', hrest⟩
  exfalso
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpaQ₀ : root.PinAlong Q₀ := Value.PinAlong.prefix_of_append Q₀ (hP ▸ hpa)
  have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q₀ hpaQ₀)
  obtain ⟨T_d', hT', -, -, -, -, -, hη, -⟩ := hwfK
  cases hT.unique hT'
  obtain ⟨hηl, -, -⟩ := hη rfl
  rw [hns, List.length_nil, List.length_eq_zero_iff] at hηl
  subst hηl
  /- the innermost opaque node above `K` -/
  have hnsQ : ¬ root.LoanSpineAlong false Q₀ := fun hl =>
    hnvQ (Value.LoanSpineAlong.visible_m471B _ hl (hwf.bindingsWf _ hmem).variantsGuarded_m638)
  obtain ⟨Q, e, R', X, c, hQe, hrX, hcX, hsR', hX⟩ := Value.PinAlong.innermostOpaque_m570B hpaQ₀ hnsQ
  have hpaQ : root.PinAlong Q := Value.PinAlong.prefix_of_append Q (hQe ▸ hpaQ₀)
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpaQ
  have hchX := Value.pinChildAt_childAt hcX
  have hrc : Read c R' (.adt T n false (some (αs, θ₀)) τs vs [] none φ) := by
    rw [hQe] at hK
    obtain ⟨m, hm, hmr⟩ := hK.split
    cases Read.det hm hrX
    obtain ⟨c', hc', hrc'⟩ := Read.cons_iff.mp hmr
    rw [hchX] at hc'
    cases hc'
    exact hrc'
  rcases hX with ⟨T', n', hd, τs', vs', ηs', ζ', φ', k', rfl, rfl⟩ |
    ⟨a', τ_p', β', τ_f', c'', rfl, rfl⟩ | ⟨a', τ_p', τ_c', β', τ_f', c'', rfl, rfl⟩
  · /- below a fold: a NUNFOLD candidate -/
    obtain rfl := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrX hpaQ.bot_not_mem
    have hwfX := Value.WellFormed.read_at_spine hrX (hwf.bindingsWf _ hmem) hQs
    obtain ⟨-, -, hcons, -⟩ := hwfX
    cases hd with
    | none => exact absurd (hcons.mpr rfl) (by simp)
    | some p =>
        obtain ⟨αs', θ'⟩ := p
        simp only [Value.childAt] at hchX
        obtain ⟨hk'', rfl⟩ := List.getElem?_eq_some_iff.mp hchX
        exact hnc ⟨π_b.pos, x, root, Q, R', k', T', n', αs', θ', τs', vs', ηs', φ', hk'', T, n, αs,
          θ₀, τs, vs, φ, T_d, hcur, hget, hQs, hrX, hsR', hrc, hT, hns⟩
  · /- below an activated reserved borrow: an ActNUNFOLD candidate -/
    exact hna ⟨π_b.pos, x, root, _, c, Q, R', .mutBorrow β' τ_f' τ_p', T, n, αs, θ₀, τs, vs, φ, T_d,
      hcur, hget, hQs, hrX, rfl, hchX, hsR', hrc, hT, hns⟩
  · /- below an activated reserved loan: an ActNUNFOLD candidate -/
    exact hna ⟨π_b.pos, x, root, _, c, Q, R', .mutLoan β' τ_f', T, n, αs, θ₀, τs, vs, φ, T_d, hcur,
      hget, hQs, hrX, rfl, hchX, hsR', hrc, hT, hns⟩

end BorrowCheck.LLBCA

end
