module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RaiseDRLeaf465
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DeadGood403
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbRaise422

/-!
# RAISE-DR at a fold in the content of an activated reserved borrow (round m480C, ported m479B)

`reports/bc3-wC-m480.md` (crate KA1, class CT-2 of `reports/bc3-wI-m478.md`, plan item P3),
`reports/bc3-wB-m479.md`. Attacker m480C's kernel-checked scratch (`w4/…/Tests/M480CA1RDScratch.lean`)
ported into the tree, with the cover-keeping (ordered) form added by m479B.

* `Env.RaiseDRArbT_m480C`: m465A's leaf-gated test with an activated reserved borrow as the anchor
  (stored types kept);
* `Env.PostWalkStepRD_m385I.of_raiseDRArbC_m479B` / `of_raiseDRArb_m480C` / `of_raiseDRArbOrd_m479B`:
  the producer (`arbStep` at the anchor over `leafDR` at the nested fold), plain and ordered.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}


/-- Proof-only (round m480C, crate (1) of m478I's A1): **a RAISE-DR at a fold in the content of an
    activated reserved borrow, gated at its leaf** — m465A's `Env.RaiseDRLeafT_m465A` with the
    anchor an activated reserved borrow `ARB(a, τ_p, β, τ_f, c)` at the folded spine `Q` (stored
    types KEPT: the step is `arbStep` with `τ_p' = τ_p`) in place of a fold: at the structural path
    `R` of its content `c` a folded `K₁` (no fold anchor) whose header is raised `τs₁ ↦ τs₁'`; the
    content with the raised header re-checks against the stored `&β mut (τ_f | τ_p)`; `K₁`'s field
    `k₁`, typed against the RAISED field types, has a Dead-Right crossing at the borrow read at `P₁`;
    the gate selects no borrow crossed strictly above that leaf. Crate KA1: `Q = []`, `R = [deref]`,
    `K₁ = k`, `[T] ↦ [T']`, `P₁ = []`. -/
def Env.RaiseDRArbT_m480C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) : Prop :=
  ∃ (Q : PathElems) (a β : Option Lifetime) (τ_p τ_f : BC.Ty) (c : Value) (R : PathElems)
    (T₁ : String) (n₁ : Nat)
    (αs₁ : List (Option Lifetime)) (θ₁ : BC.Ty) (τs₁ τs₁' : List BC.Ty) (vs₁ : List Value)
    (ηs₁ : List Lifetime) (φ₁ : Bool) (k₁ : Nat) (hk₁ : k₁ < vs₁.length) (P₁ : PathElems)
    (T₁_d : BC.TypeDecl) (_ : D.HasTypeDecl T₁ T₁_d)
    (hk₁' : k₁ < (T₁_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some)).length),
    root.FoldedSpineAlong Q ∧ Read root Q (.activatedResBorrow a τ_p β τ_f c) ∧
    c.StructAlong R ∧
    Read c R (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
    BC.HdrRaise_m396B D Δ.toBC (Env.hctx Γ Ω) T₁_d τs₁ τs₁' ∧
    (∀ τ ∈ τs₁', τ.ValidLifetimes (Env.hctx Γ Ω)) ∧
    (∀ σ', BC.Ty.ReplaceAt c.toBC (PathElems.toBCS R)
        (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁) (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁') σ' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (.mutBorrow β τ_f τ_p)) ∧
    vs₁[k₁].StructAlong (P₁ ++ [.deref]) ∧
    BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c R)
      vs₁[k₁].toBC (T₁_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some))[k₁]
      (PathElems.toBCS (P₁ ++ [.deref])) ∧
    (∀ (X₁ X₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), R ++ .field k₁ :: P₁ = X₁ ++ .deref :: X₂ →
      Read c X₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Env.WalkGate D Γ Tr Ω i root Q α₀ α)

/-- **The producer of RAISE-DR at a fold in activated content, gated at its leaf** (round m480C,
    `reports/bc3-wC-m480.md`; ported by round m479B): m465A's
    `Env.PostWalkStepRD_m385I.of_raiseDRL_m465A` with the top of the chain an `arbStep` keeping the
    activated reserved borrow's stored types (C2's AW-R form) in place of a `step` at a fold anchor.
    Round m479B: once the step keeps the hidden lifetimes and anchor pairs it keeps the trigger cover
    (located at the activated reserved borrow and its chain, `Env.memberBack_anchor_m471B`; a failing
    subject crossed there is a selected borrow crossed strictly above the leaf, excluded by the test,
    `Env.CrossSafe_m471B`). -/
theorem Env.PostWalkStepRD_m385I.of_raiseDRArbC_m479B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat}
    {x : String} {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hT : Env.RaiseDRArbT_m480C D Δ Γ Tr Ω i root) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' ∧
      (Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors →
        Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω') := by
  obtain ⟨Q, a, βq, τ_pq, τ_fq, c, R, T₁, n₁, αs₁, θ₁, τs₁, τs₁', vs₁, ηs₁, φ₁,
    k₁, hk₁, P₁L, T₁_d, hT₁, hk₁', hQ, hrK, hR, hrK₁, hhr, hvτ', hreb, hQ₁, hdr, hsel⟩ := hT
  generalize hQ1e : P₁L ++ [PathElem.deref] = Q₁ at hQ₁ hdr
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  set Α₁ := Value.alphaAt Γh ΑK c R
  -- the anchor (an activated reserved borrow) and the nested fold in its content
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfu₀ := hwfu
  obtain ⟨hbwu, hwfc₀, -⟩ := hwfu₀
  have hwfc : c.WellFormed D Δ Γh ΑK := by simpa only [Value.alphaAt] using hwfc₀
  have hRf := Value.StructAlong.foldedSpine R hR
  have hwfK₁ := Value.WellFormed.read_at_spine hrK₁ hwfc hRf
  change (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ Γh Α₁
    at hwfK₁
  have hrc : Read root (Q ++ [.loan]) c := hrK.append Read.arbLoan_m428B
  have hrAK₁ : Read root ((Q ++ [.loan]) ++ R) (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrc.append hrK₁
  have halK₁ : (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAK₁
  have hwfK₁₀ := hwfK₁
  obtain ⟨T₁_d', hT₁', -, -, hτs₁, -, -, -, hlen₁, -, hty₁, hvs₁, hτwf₁⟩ := hwfK₁₀
  cases hT₁.unique hT₁'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen₁ hty₁
  -- the header raise
  obtain ⟨hlenτ, hτv, hcallv, hwτ'⟩ := hhr
  have hwτ₁ : ∀ j (hj : j < τs₁.length), BC.Ty.WellFormed D Δ.toBC τs₁[j] :=
    fun j hj => hτwf₁ _ (List.getElem_mem hj)
  have hwτ₁' : ∀ τ ∈ τs₁', BC.Ty.WellFormed D Δ.toBC τ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hwτ' j hj
  have hhdr : ∀ Α', BC.Subtype D Δ.toBC Γh Α' (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁)
      (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁') :=
    fun Α' => BC.HdrRaise_m396B.subtype ⟨hlenτ, hτv, hcallv, hwτ'⟩ hT₁ hwτ₁ Α'
  have hcmp : ∀ j (hj : j < τs₁.length) (hj' : j < τs₁'.length), BC.Compat D τs₁[j] τs₁'[j] :=
    BC.HdrRaise_m396B.compat ⟨hlenτ, hτv, hcallv, hwτ'⟩ hD hwτ₁
  have hfs := BC.HdrRaise_m396B.fieldSub ⟨hlenτ, hτv, hcallv, hwτ'⟩ hD hT₁ hτs₁ hτwf₁ (αs := αs₁)
    n₁ (ηs₁.map some) Α₁
  have hfld : ∀ T_d, D.HasTypeDecl T₁ T_d → ∀ j (hj : j < vs₁.length)
      (hj' : j < (T_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some)).length),
      BC.Subtype D Δ.toBC (Γh.killOpt none) Α₁ vs₁[j].toBC
        (T_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some))[j] := by
    intro T_d hT' j hj hj'
    cases hT₁.unique hT'
    have hjo : j < (T₁_d.fieldTypesExists n₁ αs₁ τs₁ (ηs₁.map some)).length := hlen₁ ▸ hj
    exact BC.SubtypeM.trans (hty₁ trivial j hj hjo) (hfs j hjo hj')
  obtain ⟨hwfK₁r, -⟩ := Value.foldedRetarget_m396B hD hwfK₁ hlenτ (fun j hj => hcmp j hj _)
    hhdr hwτ₁' hfld
  -- the crossing in the raised field typing
  have hwfk₁ : vs₁[k₁].WellFormed D Δ Γh Α₁ := (hwfK₁.foldedField hk₁).left
  have hfwf : vs₁[k₁].toBC.WellFormed D Δ.toBC := (hwfk₁.weak hD).toBCWF
  have hsub₁ : BC.Subtype D Δ.toBC Γh Α₁ vs₁[k₁].toBC
      (T₁_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some))[k₁] := hfld T₁_d hT₁ k₁ hk₁ hk₁'
  have hτkwf : (T₁_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some))[k₁].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT₁ (hlenτ ▸ hτs₁).symm hwτ₁' k₁ hk₁'
  obtain ⟨Q₁b, Q₂b, α, β, τ_p, τ_c, τ'_p, τ'_c, hQe, hσ₁, hτ₁, hodr, hfB, hcomp, hrebL⟩ :=
    BC.SubtypeTF.DeadRightAlong.first_fdr hfwf (hsub₁.toTransFree hD hfwf) hdr
  obtain ⟨P₁, P₂, ℓ, α₀, α', τ_p_0, τ_p', w, rfl, rfl, hrC⟩ := hQ₁.mutBorrow_of_toBC_drr hQe hσ₁
  have hpre : P₁ <+: P₁L := PathElems.prefix_of_deref_m465A hQ1e
  have hP₁ : vs₁[k₁].StructAlong P₁ := Value.StructAlong.prefix_fdr hQ₁ hrC
  have hCto : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC = .mutBorrow α τ_p τ_c :=
    (Read.structAt_toBC hrC hP₁).det hσ₁
  have hK₁sp : (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).FoldedSpineAlong
      (.field k₁ :: P₁) :=
    ⟨vs₁[k₁], List.getElem?_eq_getElem hk₁, Value.StructAlong.foldedSpine P₁ hP₁⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs₁[k₁], by simp [Value.childAt, hk₁], hrC⟩) hwfK₁ hK₁sp
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk₁] at hnwf
  have hrAll : Read root ((Q ++ [.loan]) ++ (R ++ .field k₁ :: P₁))
      (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    hrc.append (hrK₁.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₁) rfl hrC))
  have hEN : EnvRead Ω ⟨i, (Q ++ [.loan]) ++ (R ++ .field k₁ :: P₁)⟩
      (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) := .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ (Q ++ [.loan]) ++ (R ++ .field k₁ :: P₁) := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or, List.not_mem_nil,
      or_false]
    exact ⟨hQ.var_bot_not_mem.right, hRf.var_bot_not_mem.right,
      (Value.StructAlong.foldedSpine P₁ hP₁).var_bot_not_mem.right⟩
  have hancN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := Α₁) (f := vs₁[k₁]) P₁ hwfk₁ hP₁
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh Α₁ vs₁[k₁] P₁) false
      (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC := hCto ▸ hfB.change_alpha hret
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  have hwτT := hτ₁.wellFormed hτkwf
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτT
  obtain ⟨hαs₁, -, -, -, -⟩ := halK₁
  have hηs₁ : ∀ γ ∈ ηs₁.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, (Q ++ [.loan]) ++ R⟩) hl hrAK₁).hidden_subset η
        (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs₁ hvτ' n₁ (fun γ hγ => (hηs₁ γ hγ).valid)
    (List.getElem_mem hk₁')
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hτ₁.allValid_wvs hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).WellFormed D Δ Γh
      (Value.alphaAt Γh Α₁ vs₁[k₁] P₁) := by
    unfold Value.WellFormed
    exact ⟨hpc, hodr.left, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  have hleaf : ∀ Λ, Subtype D Δ Γh (Value.alphaAt Γh Α₁ vs₁[k₁] P₁) Λ
      (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))) :=
    fun _ => .mutBorrowDeadRight rfl hodr.left (.refl rfl) hforg hpc hcompT
  have hval : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).AllValidLifetimes Γh :=
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩
  obtain ⟨f₁', hwP⟩ := read_write_exists hrC (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)))
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwP
  rw [hCto] at hrep
  have hre₁ : BC.Subtype D Δ.toBC Γh Α₁ f₁'.toBC
      (T₁_d.fieldTypesExists n₁ αs₁ τs₁' (ηs₁.map some))[k₁] :=
    (hrebL _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype
  have hrf₁ : EnvRead Ω ⟨i, ((Q ++ [.loan]) ++ R) ++ [.field k₁]⟩ vs₁[k₁] :=
    EnvRead.append (EnvRead.base (π := ⟨i, (Q ++ [.loan]) ++ R⟩) hl hrAK₁)
      (Read.cons_iff.mpr ⟨vs₁[k₁], by simp [Value.childAt, hk₁], .base rfl rfl⟩)
  have hHLf₁ : vs₁[k₁].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf₁.hidden_subset η hη))
  have hsubf₁ : ∀ Λ', vs₁[k₁].loanSet ⊆ Λ' → Subtype D Δ Γh Α₁ Λ' vs₁[k₁] f₁' := fun Λ' hΛ' =>
    Subtype.write_spine hD P₁ (Value.StructAlong.loanSpine (act := false) P₁ hP₁)
      (fun h => by cases h) hwfk₁ hrC hwP hΛ' fun Λ'' _ => hleaf Λ''
  have hwff₁' : f₁'.WellFormed D Δ Γh Α₁ :=
    hwP.wellFormed_strict hwfk₁ (hwfk₁.subtype (hHL := hHLf₁) hD (hsubf₁ _ subset_rfl)) hxwf
  obtain ⟨-, hfield₁r⟩ := hwfK₁r.foldedField hk₁
  obtain ⟨hwfK₁', -⟩ := Value.WellFormed.replaceFoldedField (Λ := vs₁[k₁].loanSet) hwfK₁r hk₁
    (fun T_d hT' hk'' => by
      cases hT₁.unique hT'
      exact ⟨.trans (BC.Compat.symm
        (Subtype.weak_compat (hsubf₁ _ subset_rfl) hD (hwfk₁.weak hD)).right)
        (hfield₁r T₁_d hT₁ hk'').left, hre₁⟩) hwff₁' hsubf₁
  have hRD : Value.RaiseDR_m385I D Δ Γh Α₁
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁)
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁' (vs₁.set k₁ f₁') ηs₁ none φ₁)
      (.field k₁ :: P₁) (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    .leafDR hk₁ (hhdr ∅) hcmp hvτ' hwfK₁ (Value.StructAlong.loanSpine P₁ hP₁) hrC hwP
      (fun Λ => hleaf Λ) hval hwfK₁'
      ⟨[], ℓ, α₀, α', τ_p_0, τ_p', w, .base rfl rfl, by simp, Value.NoVmlAlong.nil⟩
  -- the anchor: the activated reserved borrow, stored types kept (`arbStep`, `τ_p' = τ_p`)
  obtain ⟨c', hwR⟩ := read_write_exists hrK₁
    (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁' (vs₁.set k₁ f₁') ηs₁ none φ₁)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (.activatedResBorrow a τ_pq βq τ_fq c')
  have hHLc : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrc).hidden_subset η hη))
  have hsubc : ∀ Λ', c.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c c' := fun Λ' hΛ' =>
    Subtype.write_spine hD R (Value.StructAlong.loanSpine (act := false) R hR)
      (fun h => by cases h) hwfc hrK₁ hwR hΛ' fun Λ'' hΛ'' =>
        hRD.subtype hD Λ'' ((Read.loanSet_subset hrK₁).trans (hΛ'.trans hΛ''))
  have hwfc' : c'.WellFormed D Δ Γh ΑK :=
    hwR.wellFormed_strict hwfc (hwfc.subtype (hHL := hHLc) hD (hsubc _ subset_rfl)) hwfK₁'
  have hrepR := Write.toBC_replaceAt_struct R hR hrK₁ hwR
  rw [Value.toBC_adtF_m396B, Value.toBC_adtF_m396B] at hrepR
  have halu : (Value.activatedResBorrow a τ_pq βq τ_fq c).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  -- the crossing fact: no borrow crossed above the leaf is selected
  obtain ⟨Z, hZ⟩ := hpre
  have hcr : Value.WalkCrossTracked D Δ Γh (Env.WalkGate D Γ Tr Ω i root Q)
      (.activatedResBorrow a τ_pq βq τ_fq c) (.activatedResBorrow a τ_pq βq τ_fq c')
      (.loan :: (R ++ .field k₁ :: P₁)) := by
    intro X₁ X₂ ℓ' β₀ β' σp0 σp w₁ w₁' hPe hr₁ _ hS
    cases X₁ with
    | nil => cases hPe
    | cons e X =>
        simp only [List.cons_append, List.cons.injEq] at hPe
        obtain ⟨rfl, hPe⟩ := hPe
        obtain ⟨c₀, hc', hcr'⟩ := Read.cons_iff.mp hr₁
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        refine absurd hS (hsel X (X₂ ++ Z) ℓ' β₀ β' σp0 σp w₁ ?_ hcr')
        rw [← hZ]
        have he : R ++ .field k₁ :: (P₁ ++ Z) = (R ++ .field k₁ :: P₁) ++ Z := by simp
        rw [he, hPe]
        simp
  have hRDt : Value.RaiseDR_m385I D Δ Γh ΑK (.activatedResBorrow a τ_pq βq τ_fq c)
      (.activatedResBorrow a τ_pq βq τ_fq c') (.loan :: (R ++ .field k₁ :: P₁))
      (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    .arbStep .refl halu.right.right.right.left hwfu (Value.StructAlong.loanSpine R hR) hrK₁ hRD hwR
      ⟨hbwu, hwfc', hreb _ hrepR⟩
  have hbc : (Value.activatedResBorrow a τ_pq βq τ_fq c').toBC =
      (Value.activatedResBorrow a τ_pq βq τ_fq c).toBC := by
    simp [Value.toBC]
  have hstep : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q, _, _, _, _, hcr, hb, hQ, hrK, hwK, hRDt, hbc, rfl, hcur⟩
  refine ⟨_, hstep, fun hHA => ?_⟩
  obtain ⟨hh, ha⟩ := hHA
  have hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hh]
  have hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  /- round m479B: the step is located at its anchor (the activated reserved borrow) and chain -/
  have hm := Env.memberBack_anchor_m471B (Pc := .loan :: (R ++ .field k₁ :: P₁)) hb hQ hrK hwK hbc
    Value.visibleChildAt_arb_m471B Value.visibleChildAt_arb_m471B hRDt.subjBackR_m471B
    (hcr.hx_m471B fun _ _ _ _ _ _ he => by cases he) hhid hanc
  /- a failing subject crossed there is a selected borrow crossed strictly above the leaf -/
  have hsafe : Env.CrossSafe_m471B D Δ Γ Ω i Q (.loan :: (R ++ .field k₁ :: P₁)) := by
    intro U Y x' root' ℓ' β₀ β' σp0 σp w₁ hPc hs _ _
    obtain ⟨-, hget', hrr, -, hal, hβ₀, hβ₀p⟩ := hs
    rw [hb] at hget'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
    cases U with
    | nil => cases hPc
    | cons e X =>
        simp only [List.cons_append, List.cons.injEq] at hPc
        obtain ⟨rfl, hPc⟩ := hPc
        obtain ⟨K₀, hK₀, hrest⟩ := Read.split hrr
        cases hK₀.det hrK
        obtain ⟨c₀, hc', hcr'⟩ := Read.cons_iff.mp hrest
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        have hnh : ¬ Ω.InsideFoldedHidingChain ((⟨i, Q⟩ : Path) ++ (.loan :: X)) β₀ :=
          Value.PinnableAlong.not_ifhc_m437A (π := ⟨i, Q ++ .loan :: X⟩) hb hal
        refine absurd (Env.WalkGate.of_fks_m440B (Tr := Tr) (root := root) (α := some β') (.inl
          (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hβ₀, hβ₀p⟩)) hnh)
          (hsel X (Y ++ Z) ℓ' β₀ (some β') σp0 σp w₁ ?_ hcr')
        rw [← hZ]
        have he : R ++ .field k₁ :: (P₁ ++ Z) = (R ++ .field k₁ :: P₁) ++ Z := by simp
        rw [he, hPc]
        simp
  exact fun h => h.memberBack_m471B hm hsafe (Env.hctx_congr hhid hanc)


/-- **The producer of RAISE-DR at a fold in activated content** (round m480C): the step alone (a
    corollary of `Env.PostWalkStepRD_m385I.of_raiseDRArbC_m479B`). -/
theorem Env.PostWalkStepRD_m385I.of_raiseDRArb_m480C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hT : Env.RaiseDRArbT_m480C D Δ Γ Tr Ω i root) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  obtain ⟨Ω', h, -⟩ := Env.PostWalkStepRD_m385I.of_raiseDRArbC_m479B hc hb hcur hT
  exact ⟨Ω', h⟩

/-- **The ordered producer of RAISE-DR at a fold in activated content** (round m479B): with `hHA`
    on RAISE-DR steps (the dispatcher's `Env.WalkHA_m471B`), the step keeps the trigger cover. -/
theorem Env.PostWalkStepRD_m385I.of_raiseDRArbOrd_m479B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat}
    {x : String} {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hT : Env.RaiseDRArbT_m480C D Δ Γ Tr Ω i root)
    (hHA : ∀ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' →
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' ∧
      (Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω') := by
  obtain ⟨Ω', h, hk⟩ := Env.PostWalkStepRD_m385I.of_raiseDRArbC_m479B hc hb hcur hT
  exact ⟨Ω', h, hk (hHA Ω' h)⟩

end BorrowCheck.LLBCA

end
