module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF529a
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF533d
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActRaise282

/-! # The fold pass under R10.3: NUNFOLD first (round m533B)

Proof-only (`reports/bc3-wB-m533.md`, R10.3 round I). The dispatcher's choice for the structure
round trip of P-RELAX / P-RETYPE (m529B's open item (1)): under R10.3 the pass first NUNFOLDs every
existential-free nested fold at a loan spine of a field of a fold in the current frame
(`Env.UnfoldCand_m533B`). The NUNFOLD is a downward move (the unfolded node is below the folded one
at every index, `Value.unfold_toBC_sub_ff_m482I`), so it keeps R10.3 along ANY loan spine, reserved
loans' currents included (`BC.SubtypeTF.replaceIn_le`); it keeps the three components of the pass
measure and lowers a fourth one, the number of folded ADT nodes (`Env.foldCount_m533B`).
A later branch of the pass then knows `¬ (R10.3 ∧ Env.UnfoldCand_m533B)`: a header re-choice of a
one-constructor existential-free structure in the current frame is vacuous under R10.3
(`Env.UnfoldCand_m533B.of_struct`). -/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! The fourth component of the pass measure, `Value.foldCount_m533B` / `Env.foldCount_m533B` and
    their write lemmas, are defined in `Reorg/EndLifetimes/WalkMeasure.lean` (round m590A: MOVED there
    unchanged, so that the End exit's walk measure reads them). -/

/-! ## The candidate and its step -/

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The NUNFOLD candidate as a step of the pass, under R10.3** (round m533B): the leaf
    `Subtype.nunfold_m464I` at depth along ANY loan spine (the parent's re-check from R10.3: the new
    field is below the old one at every index, `BC.SubtypeTF.replaceIn_le` with the node relation
    `Value.unfold_toBC_sub_ff_m482I`), keeping R10.3 (`Env.ffOfWrite_m521B`), `rlTrueCount`,
    `openMbCount`, `arlCount_m282B`, and lowering `foldCount_m533B`. -/
theorem fold_pass_unfoldFF_m533B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω) (hc : Env.UnfoldCand_m533B D Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
      Ω'.openMbCount = Ω.openMbCount ∧ Ω'.arlCount_m282B = Ω.arlCount_m282B ∧
      Ω'.foldCount_m533B < Ω.foldCount_m533B := by
  obtain ⟨i, x, root, Q₀, R, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, hk₀, T, n, αs, θ, τs, vs, φ,
    T_d, hcur, hget, hQ₀, hrK, hR, hrN, hT, hex⟩ := hc
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK₀ := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨f₀', hwP⟩ := read_write_exists hrN (.adt T n true none τs vs [] none false)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  obtain ⟨hwff, -⟩ := hwfK₀.foldedField hk₀
  have hwfN := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine R hR)
  have hrN' : Read root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs [] none φ) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hrN)
  obtain ⟨hroot, hch⟩ := Value.FFAR_iff_children.mp (hff.read_m487A hget hrN')
  have hloc : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).FoldedFieldsLocal D Δ
      (Env.hctx Γ₀ Ω) := by
    intro T' n' αs' θ' τs' vs' ηs' ζ' φ' T_d' he hT' k hk hk'
    simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact hroot αs θ T_d' rfl rfl hT' k hk hk'
  have hwfU := Value.WellFormed.unfoldNode hD hwfN
  /- the new field is below the old one at every index (a downward move along the loan spine) -/
  have hle : ∀ (f'' : Value), Write vs₀[k₀] R (.adt T n true none τs vs [] none false) f'' →
      ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α f''.toBC vs₀[k₀].toBC := by
    intro f'' hw'' Α
    have hrep := Write.toBC_replaceIn R hR hrN hw''
    refine BC.SubtypeTF.replaceIn_le hrep (hwff.weak hD).toBCWF (fun Α' => ?_)
    exact BC.Subtype.toTransFree hD (hwfU.weak hD).toBCWF
      (Value.unfold_toBC_sub_ff_m482I hT hex hwfN hloc Α')
  have hre0 : ∀ (f'' : Value), Write vs₀[k₀] R (.adt T n true none τs vs [] none false) f'' →
      ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) ∅ f''.toBC
          (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := fun f'' hw'' T_d₀ hT₀ hk' =>
    .trans (hle f'' hw'' ∅).toSubtype (hff.fieldTy_m503A hget hrK hT₀ hk₀ hk')
  have hleaf : Env.LeafStepAtDepthF D Δ Γ₀ i Ω (Ω.update i out) := by
    refine ⟨x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, _, _, f₀', hget,
      hQ₀, hrK, hwK, hwfK₀, hR, hrN, hwP, fun _ => Subtype.nunfold_m464I hT hex,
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
    simpa only [BC.LftCtx.killOpt] using (hre0 f₀' hwP T_d' hT' hk').of_empty_alpha
  obtain ⟨hstep, hmb⟩ := fold_pass_leaf (A := A) hinv hdvp hleaf hcur
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwAll : Write root (Q₀ ++ .field k₀ :: R) (.adt T n true none τs vs [] none false) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hrl : (Ω.update i out).rlTrueCount = Ω.rlTrueCount := by
    have hf := Write.rlTrueCount_add hwP hrN
    simp only [Value.rlTrueCount] at hf
    have hroot' := Write.rlTrueCount_add hwK hrK
    have hs := Values.rlTrueCount_set (x := f₀') (List.getElem?_eq_getElem hk₀)
    simp only [Value.rlTrueCount] at hroot'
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
  have hctxE : Env.hctx Γ₀ (Ω.update i out) = Env.hctx Γ₀ Ω :=
    Env.hctx_congr (fun a => by rw [hstep.2.2.2.2.1]) hstep.2.2.2.2.2.1
  have hff' : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] (Ω.update i out) := by
    refine Env.ffOfWrite_m521B hk₀ hff hget hrK hR hrN hwAll rfl hctxE (fun _ => ?_)
      fun f'' hw'' T_d₀ hT₀ hk' => ?_
    · refine Value.FFAR_iff_children.mpr ⟨by simp [Value.FFRoot], fun e c hc => hch e c ?_⟩
      rw [Value.childAt_adt_any_m468A e] at hc
      exact hc
    · rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)]
      exact hre0 f'' hw'' T_d₀ hT₀ hk'
  exact ⟨_, hstep.withFF_m503A fun _ => hff', hrl, hmb, harl, hfc⟩

/-- Proof-only (round m533B): **a P-RELAX at depth of a non-struct fold** — `Env.RelaxStepAtDepthF`
    whose relaxed fold's declaration is not a one-constructor existential-free structure
    (`BC.TypeDecl.NonStruct_m529B`). -/
def Env.RelaxStepNSAt_m533B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (T₁ : String) (n₁ : Nat) (αs₁ αs'₁ : List (Option Lifetime))
    (θ₁ : BC.Ty) (τs₁ τs'₁ : List BC.Ty) (vs₁ : List Value) (ηs₁ : List Lifetime)
    (φ₁ : Bool) (T_d₁ : BC.TypeDecl) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
    Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f' ∧
    D.HasTypeDecl T₁ T_d₁ ∧ T_d₁.NonStruct_m529B ∧
    Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) T₁ T_d₁ n₁
      αs₁ αs'₁ τs₁ τs'₁ ηs₁ ∧
    (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- **A current-frame P-RELAX is of a non-struct fold, or a NUNFOLD candidate exists** (round
    m533B; `Env.UnfoldCand_m533B.of_struct`). Under `¬ (R10.3 ∧ Env.UnfoldCand_m533B)` (the pass's
    `hnUF`) the struct case is vacuous under R10.3. -/
theorem Env.RelaxStepAtDepthF.ns_or_cand_m533B {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hhw : Env.HiddenWf Γ Ω) (hcur : i < Ω.curFrame.bindings.length)
    (h : Env.RelaxStepAtDepthF D Δ Γ i Ω Ω') :
    Env.UnfoldCand_m533B D Ω ∨ Env.RelaxStepNSAt_m533B D Δ Γ i Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, hT₁, hdata, -, -, -, hwf₁,
    hre, rfl⟩ := h
  by_cases hns : T_d₁.NonStruct_m529B
  · exact .inr ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, hQ, hrK, hwK, hP, hrc, hwP, hT₁, hns, hdata, hwf₁,
      hre, rfl⟩
  · exact .inl (Env.UnfoldCand_m533B.of_struct hhw hk hcur hget hQ hrK hP hrc hwf₁ hT₁ hns)

/-- `Env.UnfoldCand_m533B.of_struct` with the nested fold's well-formedness read off the
    environment's (round m533B). -/
theorem Env.UnfoldCand_m533B.of_structW {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {T₁ : String} {n₁ : Nat}
    {αs₁ : List (Option Lifetime)} {θ₁ : BC.Ty} {τs₁ : List BC.Ty} {vs₁ : List Value}
    {ηs₁ : List Lifetime} {φ₁ : Bool} {T_d₁ : BC.TypeDecl}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hT₁ : D.HasTypeDecl T₁ T_d₁) (hst : ¬ T_d₁.NonStruct_m529B) :
    Env.UnfoldCand_m533B D Ω := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  exact Env.UnfoldCand_m533B.of_struct hhw hk hcur hget hQ hrK hP hrc
    (Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine P hP)) hT₁ hst

/-! ## Folds at value index `∅`: the step's re-check is R10.3's -/

/-- **A non-struct P-RELAX keeps R10.3 when no fold is below a visible shared loan** (round m533B):
    the relaxed fold's own fields by the variance premises (`Env.relaxVar_m529B`,
    `Value.FFRoot.relaxHeaderVar_m487A`), the parent's field by the step's own re-check at the
    parent's value index, which is `∅` (`Env.FoldBelowShr_m533B.alpha_empty`). Any binding, any
    loan spine. -/
theorem Env.RelaxStepNSAt_m533B.ffE {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (h : Env.RelaxStepNSAt_m533B D Δ Γ i Ω Ω')
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hBS : ¬ Env.FoldBelowShr_m533B Γ Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, hP, hrc, hwP, hT₁, hns, hdata, hcwf, hre,
    rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  have hKto := Value.toBC_adt_folded_m460A T₁ n₁ αs₁ θ₁ τs₁ vs₁ ηs₁ none φ₁
  have hwN : (BC.Ty.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁).WellFormed D Δ.toBC := by
    rw [← hKto]
    exact (hcwf.weak hD).toBCWF
  have hτwf : ∀ v ∈ τs₁, v.WellFormed D Δ.toBC := by
    obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, -, -, hτ⟩ := hcwf
    exact hτ
  have hvar := Env.relaxVar_m529B hD hT₁ hns hτwf hwN hdata
  have hw : Write root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  refine Env.ffOfWrite_m521B hk hff hget hrK hP hrc hw rfl hW (fun hN => ?_)
    fun f'' hw'' T_d hT hk' => ?_
  · obtain ⟨hroot, hch⟩ := Value.FFAR_iff_children.mp hN
    refine Value.FFAR_iff_children.mpr ⟨hroot.relaxHeaderVar_m487A hD hT₁ hcwf hdata hvar,
      fun e c hc => hch e c ?_⟩
    cases e with
    | field j => simpa only [Value.childAt] using hc
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  · cases Write.det hw'' hwP
    have hv := hre T_d hT hk'
    rwa [Env.FoldBelowShr_m533B.alpha_empty hBS hget hrK] at hv

/-- **WRAP-V-F keeps R10.3 when no fold is below a visible shared loan** (round m533B): the new
    node's children are the old node (`Value.FFAR` of a virtual mutable loan is its content's), and
    the step's re-check at the fold's value index `∅` is R10.3's field typing. -/
theorem Env.FoldWrapVStepM.ffE_m533B {Mb : Value → Prop} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hBS : ¬ Env.FoldBelowShr_m533B Γ Ω) (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, hget,
    -, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, hre, -, rfl⟩ := h
  have hw : Write root (Q ++ .field k :: P) (.virtualMutLoan ρ ρ N τ_N []) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  refine Env.ffOfWrite_m521B hk hff hget hrK hP hrN hw rfl hW
    (fun h => by simpa only [Value.FFAR] using h) fun f'' hw'' T_d hT hk' => ?_
  cases Write.det hw'' hwP
  have hv := hre T_d hT hk'
  rwa [Env.FoldBelowShr_m533B.alpha_empty hBS hget hrK] at hv

end BorrowCheck.LLBCA

end
