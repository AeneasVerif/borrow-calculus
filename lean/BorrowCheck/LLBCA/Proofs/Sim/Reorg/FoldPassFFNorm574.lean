module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FFNorm574
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF533a
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Six

/-!
# The fold pass: FF-NORM then NUNFOLD at ANY nested struct (round m574B, FN-P)

`reports/bc3-wB-m574.md`; C3 of `reports/bc3-wC-m564.md`. Round m533B's NUNFOLD-first choice of the
pass (`fold_pass_unfoldFF_m533B`) read the STORED R10.3 twice: the nested fold's fields typed at `∅`
and the parent's re-check at `∅`. Without storage (`reports/bc3-wI-m563.md`: R10.3 storage dropped)
the pass takes, at ANY NUNFOLD candidate `Env.UnfoldCand_m533B` of the current frame, the composite

  FF-NORM(K₁) (`Env.FFNormStep_m564`, `Reorg/FFNorm574.lean`) ; NUNFOLD(K₁),

whose NUNFOLD reads the LOCAL node fact `Value.FoldedFieldsLocal` FF-NORM made true, and re-checks
the parent at the parent's OWN index along any loan spine (a downward move: the unfolded view is
below the folded one at every index, `Value.unfold_toBC_sub_ff_m482I`, `BC.SubtypeTF.replaceIn_le`).
FF-NORM keeps `rlTrueCount`, `openMbCount`, `arlCount_m282B` and does not raise `foldCount_m533B`;
the NUNFOLD keeps the first three and lowers the fourth (`fold_pass_ffNormUnfold_m574B`).

* `Value.LoanSpineAlong.write_m574B` — a write at the end of a loan spine keeps the spine;
* `Value.VGE_m123D.arlFold_m574B` — a VGE keeps `arlCount_m282B`, does not raise `foldCount_m533B`;
* `fold_pass_ffNorm_m574B` — the FF-NORM step of the pass with its counts;
* `fold_pass_unfoldLoc_m574B` — NUNFOLD from the local node fact (no R10.3);
* `fold_pass_ffNormUnfold_m574B` — the composite at any `Env.UnfoldCand_m533B`;
* `Env.PassKeep4_m574B`, `Env.PassUFReach_m574B` — the dispatcher's NUNFOLD-first condition: a
  count-keeping pass prefix reaching a NUNFOLD candidate (`fold_pass_ufReach_m574B`).

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **A write at the end of a loan spine keeps the spine** (round m574B): the nodes strictly above
    the written position are rebuilt with the same constructor and flags. -/
theorem Value.LoanSpineAlong.write_m574B {act : Bool} {v x v' : Value} {P : PathElems}
    (hw : Write v P x v') : v.LoanSpineAlong act P → v'.LoanSpineAlong act P := by
  induction hw with
  | base hP _ =>
      subst hP
      exact fun _ => trivial
  | var hv hP _ _ _ | cyclicMutBorrow hv hP _ _ _ | pinnedMutBorrow hv hP _ _ _
  | virtualMutLoan hv hP _ _ _ | bot hv hP _ _ _ | deadMutBorrow hv hP _ _ _
  | deadShrBorrow hv hP _ _ _ | cyclicResLoan hv hP _ _ _ =>
      subst hv hP
      intro h
      simp [Value.LoanSpineAlong] at h
  | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih | fakeMutLoan hv hP hout _ ih
  | shrLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih =>
      subst hv hP hout
      intro h
      simp only [Value.LoanSpineAlong] at h ⊢
      exact ih h
  | activatedResBorrow hv hP hout _ ih | activatedResLoan hv hP hout _ ih =>
      subst hv hP hout
      intro h
      simp only [Value.LoanSpineAlong] at h ⊢
      exact ⟨h.1, ih h.2⟩
  | @resLoan v₀ v_n out v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hP hout _ ih =>
      subst hv hP hout
      intro h
      cases res with
      | true =>
          simp only [Value.LoanSpineAlong] at h ⊢
          exact ih h
      | false => simp [Value.LoanSpineAlong] at h
  | @fieldTuple v₀ v_n out v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      subst hv hP hout
      intro h
      simp only [Value.LoanSpineAlong] at h ⊢
      obtain ⟨c, hc, hcs⟩ := h
      rw [hi] at hc
      cases hc
      have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨v_i', by simp [List.getElem?_set_self hlt], ih hcs⟩
  | @fieldAdt v₀ v_n out υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      subst hv hP hout
      intro h
      cases cons with
      | true =>
          simp only [Value.LoanSpineAlong] at h ⊢
          obtain ⟨c, hc, hcs⟩ := h
          rw [hf] at hc
          cases hc
          have hlt : f < υs.length := (List.getElem?_eq_some_iff.mp hf).1
          exact ⟨υ', by simp [List.getElem?_set_self hlt], ih hcs⟩
      | false => simp [Value.LoanSpineAlong] at h
  | @fieldVariants v₀ v_n out υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      subst hv hP hout
      intro h
      simp only [Value.LoanSpineAlong] at h ⊢
      obtain ⟨c, hc, hcs⟩ := h
      rw [hf] at hc
      cases hc
      have hlt : f < υs.length := (List.getElem?_eq_some_iff.mp hf).1
      exact ⟨υ', by simp [List.getElem?_set_self hlt], ih hcs⟩

/-- **A VGE keeps the activated reserved loans and does not raise the folded ADT nodes** (round
    m574B): every constructor is a congruence or keeps its content verbatim; an in-place unfold
    removes one fold. -/
theorem Value.VGE_m123D.arlFold_m574B {Γ : BC.LftCtx} {A : BC.LftSet} {v v' : Value}
    (h : Value.VGE_m123D D Δ Γ A v v') :
    v'.arlCount_m282B = v.arlCount_m282B ∧ v'.foldCount_m533B ≤ v.foldCount_m533B := by
  induction h with
  | refl => exact ⟨rfl, le_refl _⟩
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih =>
      simp only [Value.arlCount_m282B, Value.foldCount_m533B]
      exact ih
  | ifThenElse _ _ _ ih =>
      simp only [Value.arlCount_m282B, Value.foldCount_m533B]
      exact ih
  | resLoan _ _ _ _ _ _ _ ih =>
      simp only [Value.arlCount_m282B, Value.foldCount_m533B]
      exact ih
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResLoan | cyclicResLoan =>
      exact ⟨rfl, le_refl _⟩
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none => exact ⟨rfl, le_refl _⟩
      | some w => exact ⟨rfl, le_refl _⟩
  | @tuple A vs vs' hlen _ ih =>
      simp only [Value.arlCount_m282B, Value.foldCount_m533B]
      exact ⟨Values.fold_eq_m123D Values.arlCount_m282B Value.arlCount_m282B (· + ·)
          (fun _ _ => by simp [Values.arlCount_m282B]) vs vs' hlen fun i hi _ => (ih i hi).1,
        Values.sum_le_m123D Values.foldCount_m533B Value.foldCount_m533B
          (fun _ _ => by simp [Values.foldCount_m533B]) vs vs' hlen fun i hi _ => (ih i hi).2⟩
  | @variants A T n τs vs vs' V V' hlen _ _ _ _ ih =>
      simp only [Value.arlCount_m282B, Value.foldCount_m533B]
      exact ⟨Values.fold_eq_m123D Values.arlCount_m282B Value.arlCount_m282B (· + ·)
          (fun _ _ => by simp [Values.arlCount_m282B]) vs vs' hlen fun i hi _ => (ih i hi).1,
        Values.sum_le_m123D Values.foldCount_m533B Value.foldCount_m533B
          (fun _ _ => by simp [Values.foldCount_m533B]) vs vs' hlen fun i hi _ => (ih i hi).2⟩
  | @cons A T n τs vs vs' ζ φ hlen _ ih =>
      simp only [Value.arlCount_m282B, Value.foldCount_m533B, if_true]
      exact ⟨Values.fold_eq_m123D Values.arlCount_m282B Value.arlCount_m282B (· + ·)
          (fun _ _ => by simp [Values.arlCount_m282B]) vs vs' hlen fun i hi _ => (ih i hi).1,
        by
          have := Values.sum_le_m123D Values.foldCount_m533B Value.foldCount_m533B
            (fun _ _ => by simp [Values.foldCount_m533B]) vs vs' hlen fun i hi _ => (ih i hi).2
          omega⟩
  | @unfold A T n hd τs vs vs' ζ φ hlen _ _ _ ih =>
      simp only [Value.arlCount_m282B, Value.foldCount_m533B, if_true, Bool.false_eq_true,
        if_false]
      exact ⟨Values.fold_eq_m123D Values.arlCount_m282B Value.arlCount_m282B (· + ·)
          (fun _ _ => by simp [Values.arlCount_m282B]) vs vs' hlen fun i hi _ => (ih i hi).1,
        by
          have := Values.sum_le_m123D Values.foldCount_m533B Value.foldCount_m533B
            (fun _ _ => by simp [Values.foldCount_m533B]) vs vs' hlen fun i hi _ => (ih i hi).2
          omega⟩

/-- **The FF-NORM step of the pass, with its counts** (round m574B): a `FoldPassStep`
    (`Env.FFNormStep_m564.foldPassStep_m574B`) keeping `rlTrueCount`, `openMbCount` (VGE's six
    counts, `Value.VGE_m123D.sixLe`) and `arlCount_m282B`, and not raising `foldCount_m533B`
    (`Value.VGE_m123D.arlFold_m574B`). -/
theorem fold_pass_ffNorm_m574B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (h : Env.FFNormStep_m564 D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount ∧ Ω'.arlCount_m282B = Ω.arlCount_m282B ∧
      Ω'.foldCount_m533B ≤ Ω.foldCount_m533B := by
  have hstep := h.foldPassStep_m574B hinv hdvp
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', φ, -, hget, hQ, hrK, hwK, htup, -, -, -, -, -,
    -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hs1 := htup.sixLe.rlTrue
  have hs2 := htup.sixLe.openMb
  obtain ⟨harl, hfc⟩ := htup.arlFold_m574B
  simp only [Value.rlTrueCount, Value.openMbCount, Value.arlCount_m282B,
    Value.foldCount_m533B] at hs1 hs2 harl hfc
  /- rlTrueCount -/
  have h1 := Write.rlTrueCount_add hwK hrK
  simp only [Value.rlTrueCount] at h1
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
    at henv
  /- openMbCount -/
  have h2 := Write.openMbCount_add hwK hrK hQ.var_bot_not_mem.2 (Value.FoldedSpineAlong.noVml hQ)
  simp only [Value.openMbCount] at h2
  have h2e := Env.openMbCount_update_add_m282B hget out
  /- arlCount -/
  have h3 := Write.arlCount_add_m282B hwK hrK
  simp only [Value.arlCount_m282B] at h3
  have h3e := Env.arlCount_update_add_m282B hget out
  /- foldCount -/
  have h4 := Write.foldCount_add_m533B hwK hrK
  simp only [Value.foldCount_m533B, Bool.false_eq_true, if_false] at h4
  have h4e := Env.foldCount_update_add_m533B hget out
  exact ⟨hstep, by omega, by omega, by omega, by omega⟩

/-- **NUNFOLD of a nested fold carrying the R10.3 node fact LOCALLY** (round m574B; round m533B's
    `fold_pass_unfoldFF_m533B` with the stored R10.3 replaced by the nested fold's
    `Value.FoldedFieldsLocal`, and the parent's re-check done at the parent's OWN index from its
    well-formedness): the leaf `Subtype.nunfold_m464I` at depth along ANY loan spine of a field of an
    unanchored current-frame fold; the new field is below the old one at every index
    (`BC.SubtypeTF.replaceIn_le`, `Value.unfold_toBC_sub_ff_m482I`). It keeps `rlTrueCount`,
    `openMbCount`, `arlCount_m282B` and lowers `foldCount_m533B`. -/
theorem fold_pass_unfoldLoc_m574B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ R : PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat}
    {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
    {ηs₀ : List Lifetime} {φ₀ : Bool} (hk₀ : k₀ < vs₀.length) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    {T_d : BC.TypeDecl}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hR : vs₀[k₀].LoanSpineAlong false R)
    (hrN : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs [] none φ))
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = [])
    (hloc : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).FoldedFieldsLocal D Δ
      (Env.hctx Γ₀ Ω)) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount ∧ Ω'.arlCount_m282B = Ω.arlCount_m282B ∧
      Ω'.foldCount_m533B < Ω.foldCount_m533B := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK₀ := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨f₀', hwP⟩ := read_write_exists hrN (.adt T n true none τs vs [] none false)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  obtain ⟨hwff, hfty⟩ := hwfK₀.foldedField hk₀
  have hwfN := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine R hR)
  have hrN' : Read root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs [] none φ) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hrN)
  have hwfU := Value.WellFormed.unfoldNode hD hwfN
  /- the new field is below the old one at every index (a downward move along the loan spine) -/
  have hle : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α f₀'.toBC vs₀[k₀].toBC := by
    intro Α
    have hrep := Write.toBC_replaceIn R hR hrN hwP
    refine BC.SubtypeTF.replaceIn_le hrep (hwff.weak hD).toBCWF (fun Α' => ?_)
    exact BC.Subtype.toTransFree hD (hwfU.weak hD).toBCWF
      (Value.unfold_toBC_sub_ff_m482I hT hex hwfN hloc Α')
  have hleaf : Env.LeafStepAtDepthF D Δ Γ₀ i Ω (Ω.update i out) := by
    refine ⟨x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, _, _, f₀',
      hget, hQ₀, hrK, hwK, hwfK₀, hR, hrN, hwP, fun _ => Subtype.nunfold_m464I hT hex,
      Value.WellFormed.unfoldNode hD hwfN, fun hv => ⟨hv.2.2.2.1, hv.2.2.2.2⟩,
      fun e => Value.childAt_adt_any_m468A e, (fun _ _ _ _ _ _ he => by cases he),
      (fun _ _ _ _ _ he => by cases he), (fun _ _ he => by cases he),
      (by simp [Value.openMbCount]), ⟨id, id⟩,
      (fun y hy => by simpa [Value.resFalseLoans] using hy),
      fun h => absurd h (Nat.not_le.mpr hcur), fun h => absurd h (Nat.not_le.mpr hcur), ?_,
      fun _ _ _ _ _ _ _ _ he => by
        simp only [Value.adt.injEq] at he
        exact .inl he.2.2.2.2.2.2.1.symm, rfl⟩
    intro T_d' hT' hk'
    have hty := (hfty T_d' hT' hk').2
    simp only [HasType] at hty
    exact .trans (hle _).toSubtype hty
  obtain ⟨hstep, hmb⟩ := fold_pass_leaf (A := A) hinv hdvp hleaf hcur
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q₀ ++ .field k₀ :: R) (.adt T n true none τs vs [] none false) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hrl : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
    have hf := Write.rlTrueCount_add hwAll hrN'
    simp only [Value.rlTrueCount] at hf
    have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
      (.base hl (Write.base rfl rfl) rfl)
    change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
      at henv
    omega
  have harl : (Ω.update i out).arlCount_m282B = Ω.arlCount_m282B := by
    have h1 := Write.arlCount_add_m282B hwAll hrN'
    have h2 := Env.arlCount_update_add_m282B hget out
    simp only [Value.arlCount_m282B] at h1
    omega
  have hfc : (Ω.update i out).foldCount_m533B < Ω.foldCount_m533B := by
    have h1 := Write.foldCount_add_m533B hwAll hrN'
    have h2 := Env.foldCount_update_add_m533B hget out
    simp only [Value.foldCount_m533B, Bool.false_eq_true, if_false, if_true] at h1
    omega
  exact ⟨_, hstep, hrl, hmb, harl, hfc⟩

/-- **FF-NORM then NUNFOLD at ANY NUNFOLD candidate** (round m574B, FN-P; C3 of
    `reports/bc3-wC-m564.md`): no stored R10.3. FF-NORM of the nested fold `K₁`
    (`Env.FFNormStep_m564`, at its own index; the counts by `fold_pass_ffNorm_m574B`), then NUNFOLD of
    the normalized `K₁'` from its LOCAL node fact (`fold_pass_unfoldLoc_m574B`, at the state after
    FF-NORM: the hidden lifetimes and anchors are kept, so the hidden context is). The composite keeps
    `rlTrueCount`, `openMbCount`, `arlCount_m282B` and lowers `foldCount_m533B`. -/
theorem fold_pass_ffNormUnfold_m574B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hc : Env.UnfoldCand_m533B D Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount ∧ Ω'.arlCount_m282B = Ω.arlCount_m282B ∧
      Ω'.foldCount_m533B < Ω.foldCount_m533B := by
  obtain ⟨i, x, root, Q₀, R, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, hk₀, T, n, αs, θ, τs, vs, φ,
    T_d, hcur, hget, hQ₀, hrK, hR, hrN, hT, hex⟩ := hc
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hget' : vs₀[k₀]? = some vs₀[k₀] := List.getElem?_eq_getElem hk₀
  have hQ : root.FoldedSpineAlong (Q₀ ++ .field k₀ :: R) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ₀, by
      simp only [Value.FoldedSpineAlong]
      exact ⟨vs₀[k₀], hget', Value.LoanSpineAlong.foldedSpine R hR⟩⟩
  have hrN' : Read root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs [] none φ) :=
    hrK.append (.fieldAdt rfl hget' rfl hrN)
  have hwfK := Value.WellFormed.read_at_spine hrN' (hwf.bindingsWf _ hmem) hQ
  have hHL : ∀ k (hk : k < vs.length), vs[k].HiddenLive (Env.hctx Γ₀ Ω) := fun k hk η hη => by
    have hEk : EnvRead Ω ⟨i, (Q₀ ++ .field k₀ :: R) ++ [.field k]⟩ vs[k] :=
      .base hl (hrN'.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
    exact (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hEk.hidden_subset η hη))
  /- FF-NORM of `K₁`, through explicit writes (field, then parent) -/
  obtain ⟨vs', htup, hsub, hto, hloc, hwfK', hlr, hrider⟩ := Value.ffNorm_m574B hD hwfK hHL
  obtain ⟨f₁, hwP₁⟩ := read_write_exists hrN (.adt T n false (some (αs, θ)) τs vs' [] none φ)
  obtain ⟨out₁, hwK₁⟩ := read_write_exists hrK
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₁) ηs₀ none φ₀)
  have hwAll₁ : Write root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs' [] none φ)
      out₁ := Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP₁) hwK₁
  have hFN : Env.FFNormStep_m564 D Δ Γ₀ i Ω (Ω.update i out₁) :=
    ⟨x, root, out₁, Q₀ ++ .field k₀ :: R, T, n, αs, θ, τs, vs, vs', φ, hcur, hget, hQ, hrN', hwAll₁,
      htup, hsub, hto, hloc, hwfK', hlr, hrider, rfl⟩
  obtain ⟨hstep₁, hrl₁, hmb₁, harl₁, hfc₁⟩ := fold_pass_ffNorm_m574B hinv hdvp hFN
  /- the state after FF-NORM: the same binding, the parent with the normalized field -/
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
  have hQ₀₁ : out₁.FoldedSpineAlong Q₀ := (Value.FoldedSpineAlong.writeAt_iff_m18 hrK hwK₁).mpr hQ₀
  have hk₀₁ : k₀ < (vs₀.set k₀ f₁).length := by simpa using hk₀
  have hf₁ : (vs₀.set k₀ f₁)[k₀] = f₁ := by simp
  have hR₁ : (vs₀.set k₀ f₁)[k₀].LoanSpineAlong false R := by
    rw [hf₁]
    exact Value.LoanSpineAlong.write_m574B hwP₁ hR
  have hrN₁ : Read (vs₀.set k₀ f₁)[k₀] R (.adt T n false (some (αs, θ)) τs vs' [] none φ) := by
    rw [hf₁]
    exact hwP₁.readback
  have hloc₁ : (Value.adt T n false (some (αs, θ)) τs vs' [] none φ).FoldedFieldsLocal D Δ
      (Env.hctx Γ₀ (Ω.update i out₁)) := by
    rw [hΘ]
    exact hloc
  obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, harl₂, hfc₂⟩ :=
    fold_pass_unfoldLoc_m574B hstep₁.2.1 hstep₁.2.2.2.1 hk₀₁ hcur₁ hget₁ hQ₀₁ hwK₁.readback hR₁
      hrN₁ hT hex hloc₁
  exact ⟨Ω₂, hstep₁.trans hstep₂, by omega, by omega, by omega, by omega⟩

/-! ## The dispatcher's NUNFOLD-first condition -/

/-- Proof-only (round m574B): **a pass prefix keeping the first three components of the pass measure
    and not raising the fourth** (`rlTrueCount`, `openMbCount`, `arlCount_m282B` equal,
    `foldCount_m533B` not raised). -/
def Env.PassKeep4_m574B (Ω Ω' : Env) : Prop :=
  Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.openMbCount = Ω.openMbCount ∧
    Ω'.arlCount_m282B = Ω.arlCount_m282B ∧ Ω'.foldCount_m533B ≤ Ω.foldCount_m533B

theorem Env.PassKeep4_m574B.refl (Ω : Env) : Env.PassKeep4_m574B Ω Ω :=
  ⟨rfl, rfl, rfl, le_refl _⟩

theorem Env.PassKeep4_m574B.trans {Ω₀ Ω₁ Ω₂ : Env} (h₀ : Env.PassKeep4_m574B Ω₀ Ω₁)
    (h₁ : Env.PassKeep4_m574B Ω₁ Ω₂) : Env.PassKeep4_m574B Ω₀ Ω₂ :=
  ⟨h₁.1.trans h₀.1, h₁.2.1.trans h₀.2.1, h₁.2.2.1.trans h₀.2.2.1, h₁.2.2.2.trans h₀.2.2.2⟩

/-- Proof-only (round m574B, FN-P): **the dispatcher's NUNFOLD-first condition** — a pass prefix
    keeping the measure's first three components and not raising the fourth
    (`Env.PassKeep4_m574B`) reaches a state with a NUNFOLD candidate `Env.UnfoldCand_m533B`. (The
    empty prefix: an `Env.UnfoldCand_m533B` at the current state, `Env.PassUFReach_m574B.of_cand`.)
    Replaces round m533B's `R10.3 ∧ Env.UnfoldCand_m533B`: no stored R10.3 is read. -/
def Env.PassUFReach_m574B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (A : Lifetime → Prop)
    (Ω : Env) : Prop :=
  ∃ Ω₁, Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧ Env.PassKeep4_m574B Ω Ω₁ ∧ Env.UnfoldCand_m533B D Ω₁

theorem Env.PassUFReach_m574B.of_cand {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hc : Env.UnfoldCand_m533B D Ω) : Env.PassUFReach_m574B D Δ Γ₀ A Ω :=
  ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl, .refl _,
    fun _ _ _ _ _ _ _ => Env.FoldPassCarryX.refl Ω, .refl, .inl id⟩, .refl Ω, hc⟩

/-- **The NUNFOLD-first move of the pass** (round m574B, FN-P): the prefix, then FF-NORM ; NUNFOLD
    (`fold_pass_ffNormUnfold_m574B`) at the reached candidate. The composite keeps the first three
    components of the measure and lowers the fourth. -/
theorem fold_pass_ufReach_m574B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (h : Env.PassUFReach_m574B D Δ Γ₀ A Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount ∧ Ω'.arlCount_m282B = Ω.arlCount_m282B ∧
      Ω'.foldCount_m533B < Ω.foldCount_m533B := by
  obtain ⟨Ω₁, hstep₁, ⟨hrl, hmb, harl, hfc⟩, hc⟩ := h
  obtain ⟨Ω₂, hstep₂, hrl₂, hmb₂, harl₂, hfc₂⟩ :=
    fold_pass_ffNormUnfold_m574B hstep₁.2.1 hstep₁.2.2.2.1 hc
  exact ⟨Ω₂, hstep₁.trans hstep₂, by omega, by omega, by omega, by omega⟩

/-- **A current-frame P-RELAX keeps the activated reserved loans and the folded ADT nodes** (round
    m574B): only the relaxed fold's header changes. -/
theorem Env.RelaxStepAtDepthF.arlFold_m574B {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.RelaxStepAtDepthF D Δ Γ i Ω Ω') :
    Ω'.arlCount_m282B = Ω.arlCount_m282B ∧ Ω'.foldCount_m533B = Ω.foldCount_m533B := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, hrP, hwP, -, -, -, -, -, -, -,
    rfl⟩ := h
  have hrAll := hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrP)
  have hwAll := Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have h1 := Write.arlCount_add_m282B hwAll hrAll
  have h2 := Env.arlCount_update_add_m282B hget out
  have h3 := Write.foldCount_add_m533B hwAll hrAll
  have h4 := Env.foldCount_update_add_m533B hget out
  simp only [Value.arlCount_m282B, Value.foldCount_m533B, Bool.false_eq_true, if_false] at h1 h3
  exact ⟨by omega, by omega⟩

/-- **A NUNFOLD at a loan spine of a field keeps the activated reserved loans and lowers the folded
    ADT nodes** (round m574B): the write of the unfolded node over the folded one. -/
theorem Env.unfoldWrite_arlFold_m574B {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {P : PathElems} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hr : Read root P (.adt T n false hd τs vs ηs ζ φ))
    (hw : Write root P (.adt T n true none τs vs [] none false) out) :
    (Ω.update i out).arlCount_m282B = Ω.arlCount_m282B ∧
      (Ω.update i out).foldCount_m533B < Ω.foldCount_m533B := by
  have h1 := Write.arlCount_add_m282B hw hr
  have h2 := Env.arlCount_update_add_m282B hget out
  have h3 := Write.foldCount_add_m533B hw hr
  have h4 := Env.foldCount_update_add_m533B hget out
  simp only [Value.arlCount_m282B, Value.foldCount_m533B, Bool.false_eq_true, if_false,
    if_true] at h1 h3
  exact ⟨by omega, by omega⟩

/-- **A node write keeping the node's activated reserved loans and not raising its folds keeps the
    environment's** (round m574B; the header re-choices of the pass: ActNRAISE, SYNC-F / SYNC-A). -/
theorem Env.nodeWrite_arlFold_m574B {Ω : Env} {i : Nat} {x : String} {root out u u' : Value}
    {P : PathElems} (hget : Ω.bindings[i]? = some (.named x, root)) (hr : Read root P u)
    (hw : Write root P u' out) (ha : u'.arlCount_m282B = u.arlCount_m282B)
    (hf : u'.foldCount_m533B ≤ u.foldCount_m533B) :
    (Ω.update i out).arlCount_m282B = Ω.arlCount_m282B ∧
      (Ω.update i out).foldCount_m533B ≤ Ω.foldCount_m533B := by
  have h1 := Write.arlCount_add_m282B hw hr
  have h2 := Env.arlCount_update_add_m282B hget out
  have h3 := Write.foldCount_add_m533B hw hr
  have h4 := Env.foldCount_update_add_m533B hget out
  exact ⟨by omega, by omega⟩

/-- **Every leftover of the loan-spine chain walk is a NUNFOLD candidate** (round m574B): in each
    disjunct of `Env.ChainLeftLS_m476A` the nested fold `K` is a one-constructor existential-free
    structure read at an `SLPathFP` path (a loan spine) of the field of an unanchored fold read along
    a pin path, so in the current frame it is an `Env.UnfoldCand_m533B`
    (`Env.UnfoldCand_m533B.of_structW`). -/
theorem Env.ChainLeftLS_m476A.unfoldCand_m574B {Γ : BC.LftCtx} {G : Option Lifetime → Prop}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π : Path}
    {x : String} {root : Value} (hcur : π.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (h : Env.ChainLeftLS_m476A D Δ Γ G Ω root π) : Env.UnfoldCand_m533B D Ω := by
  obtain ⟨Q₀, R, S, R', k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, T_d₀, hk₀, hk₀', T, n, αs, θ, τs,
    vs, ηs, φ, -, -, hK₀, hpa₀, -, hsl, hK, -, hcase⟩ := h
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hQ₀ : root.FoldedSpineAlong Q₀ := Value.PinAlong.foldedSpine Q₀ hpa₀
  have hR : vs₀[k₀].LoanSpineAlong false R := hsl.loanSpine
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨hwff, -⟩ := hwfK₀.foldedField hk₀
  have hwfK := Value.WellFormed.read_at_spine hK hwff (Value.LoanSpineAlong.foldedSpine R hR)
  obtain ⟨T_d, hT, -⟩ := hwfK
  have hst : ¬ T_d.NonStruct_m529B := by
    intro hns
    apply hns
    rcases hcase with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hstr, -⟩ |
      ⟨-, -, -, T_d', hT', -, -, -, hone, hex, -⟩ | ⟨-, -, -, -, -, hstr, -⟩
    · exact hstr T_d hT
    · cases hT.unique hT'
      exact ⟨hone, hex⟩
    · exact hstr T_d hT
  exact Env.UnfoldCand_m533B.of_structW hwf hhw hk₀ hcur hget hQ₀ hK₀ hR hK hT hst

/-- Proof-only (round m574B): **the (LS1) disjunct of `Env.ChainLeftLRN_m561A` alone** — a node
    judged by Bot / Dead-Right above a nested fold with no mutable borrow on its continuation. (The
    (LRT) disjunct, a nested one-constructor existential-free structure, is a NUNFOLD candidate,
    `Env.ChainLeftLRN_m561A.ls1_or_cand_m574B`.) -/
def Env.ChainLeftLRS1_m574B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) : Prop :=
  ∃ (Q₀ R S : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat)
    (αs₀ : List (Option Lifetime)) (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value)
    (ηs₀ : List Lifetime) (φ₀ : Bool) (T_d₀ : BC.TypeDecl) (hk₀ : k₀ < vs₀.length)
    (_hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
    π.projs = Q₀ ++ .field k₀ :: (R ++ S) ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) ∧ root.PinAlong Q₀ ∧
    D.HasTypeDecl T₀ T_d₀ ∧ vs₀[k₀].LoanSpineAlong false R ∧
    S ≠ [] ∧ ∃ (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet),
      R = R₁ ++ R₂ ∧ Read vs₀[k₀] R₁ N ∧
      BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t ∧
      ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
      ¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
        (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
        R₂ ++ S = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧ Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)

/-- **The (LRT) leftover of the chain through reservations is a NUNFOLD candidate** (round m574B):
    a nested one-constructor existential-free structure at a loan spine of the field of an
    unanchored fold read along a pin path, in the current frame. -/
theorem Env.ChainLeftLRN_m561A.ls1_or_cand_m574B {Γ : BC.LftCtx} {G : Option Lifetime → Prop}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π : Path}
    {x : String} {root : Value} (hcur : π.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (h : Env.ChainLeftLRN_m561A D Δ Γ G Ω root π) :
    Env.ChainLeftLRS1_m574B D Δ Γ Ω root π ∨ Env.UnfoldCand_m533B D Ω := by
  obtain ⟨Q₀, R, S, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, T_d₀, hk₀, hk₀', hP, hK₀, hpa₀, hT₀,
    hR, hLS1 | hLRT⟩ := h
  · exact .inl ⟨Q₀, R, S, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, T_d₀, hk₀, hk₀', hP, hK₀, hpa₀,
      hT₀, hR, hLS1⟩
  · obtain ⟨-, T, n, αs, θ, τs, vs, ηs, φ, T_d, -, -, hK, hT, hone, hex, -⟩ := hLRT
    exact .inr (Env.UnfoldCand_m533B.of_structW hwf hhw hk₀ hcur hget
      (Value.PinAlong.foldedSpine Q₀ hpa₀) hK₀ hR hK hT fun hns => hns ⟨hone, hex⟩)

end BorrowCheck.LLBCA

end
