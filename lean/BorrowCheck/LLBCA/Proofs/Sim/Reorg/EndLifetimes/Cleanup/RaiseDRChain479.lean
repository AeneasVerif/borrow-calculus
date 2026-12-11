module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RaiseDRLeaf465
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DeadGood403

/-!
# Multi-level RAISE-DR: a chain of raised nested folds (round m479B)

`reports/bc3-wB-m479.md`, P2 of `reports/bc3-wI-m478.md` (the multi-level ordered RAISE-DR
producer). m396B's and m465A's producers raise ONE nested fold below the anchor. A bad header can sit
several folds deep (`kkk ⊃ kk ⊃ k`, each header naming the hidden lifetime but the outermost one):
then every fold between the anchor and the Dead-Right leaf is raised, each to the header that the
RAISED field type of its parent assigns it.

* `Value.RDChain_m479B`: the chain data, by levels — at each fold its header raised `τs ↦ τs'`
  (`BC.HdrRaise_m396B`, the lifetime arguments kept), then either (leaf) its field crosses, in the
  field typing against the RAISED field types, a Dead-Right along a structural path, or (step) its
  field holds, at a structural path `R`, a nested fold whose view raised to the header the raised
  field type assigns re-checks, and the chain continues there;
* `Value.RDChain_m479B.raiseDR`: the chain is a `Value.RaiseDR_m385I` (any depth; the leaf is the
  first Dead-Right crossing, at or above the chain's end);
* `Env.RaiseDRChainT_m479B` (the anchor keeps its header, no selected borrow crossed above the end of
  the chain) and its ordered producer `Env.PostWalkStepRD_m385I.of_chainOrd_m479B`;
  `Env.RaiseDRChainT_m479B.of_leafT_m479B`: m465A's one-level test is an instance.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m479B): **a RAISE-DR chain** at the fold `K` (index `Α`), raising its header to
    `τs'`, ending at the path `P` of `K` (the leaf is the first Dead-Right crossing at or above the
    end). `leaf`: `K`'s field `k`, typed against the RAISED field types, crosses a Dead-Right along the
    structural path `P₁ ++ [deref]`. `step`: `K`'s field `k` holds at the structural path `R` a nested
    fold `K₁` whose view, raised to `T₁⟨αs₁, τs₁'⟩`, re-checks against `K`'s RAISED field type, and
    the chain continues at `K₁` with the raise `τs₁'`.
    Round m609A (`reports/bc3-wA-m609.md`): the leaf's field typing and Dead-Right crossing may be at a
    SUB-index `Α₀ ⊆ Α` of the fold's (e.g. `∅` at a field-local fold, `Value.FoldedFieldsLocal`); the
    crossing's forgettability and rebuild lift to `Α` by `mono_alpha`. -/
inductive Value.RDChain_m479B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) :
    BC.LftSet → Value → List BC.Ty → PathElems → Prop
  | leaf {Α Α₀ : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {P₁ : PathElems} {T_d : BC.TypeDecl} (hk : k < vs.length) (hT : D.HasTypeDecl T T_d)
      (hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length) :
      BC.HdrRaise_m396B D Δ.toBC Γh T_d τs τs' →
      (∀ τ ∈ τs', τ.ValidLifetimes Γh) →
      vs[k].StructAlong (P₁ ++ [.deref]) →
      Α₀ ⊆ Α →
      BC.Subtype D Δ.toBC Γh Α₀ vs[k].toBC (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] →
      BC.SubtypeTF.DeadRightAlong D Δ.toBC Γh Α₀ vs[k].toBC
        (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] (PathElems.toBCS (P₁ ++ [.deref])) →
      Value.RDChain_m479B D Δ Γh Α (.adt T n false (some (αs, θ)) τs vs ηs none φ) τs'
        (.field k :: P₁)
  | step {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {R : PathElems} {T₁ : String} {n₁ : Nat} {αs₁ : List (Option Lifetime)} {θ₁ : BC.Ty}
      {τs₁ τs₁' : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool}
      {P : PathElems} {T_d : BC.TypeDecl} (hk : k < vs.length) (hT : D.HasTypeDecl T T_d)
      (hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length) :
      BC.HdrRaise_m396B D Δ.toBC Γh T_d τs τs' →
      (∀ τ ∈ τs', τ.ValidLifetimes Γh) →
      vs[k].StructAlong R →
      Read vs[k] R (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) →
      (∀ σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS R)
          (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁) (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁') σ' →
        BC.Subtype D Δ.toBC Γh Α σ' (T_d.fieldTypesExists n αs τs' (ηs.map some))[k]) →
      Value.RDChain_m479B D Δ Γh (Value.alphaAt Γh Α vs[k] R)
        (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) τs₁' P →
      Value.RDChain_m479B D Δ Γh Α (.adt T n false (some (αs, θ)) τs vs ηs none φ) τs'
        (.field k :: (R ++ P))

/-- The header raise's componentwise data give the folded value's retarget, its fields re-checked
    against the raised field types (`BC.HdrRaise_m396B.fieldSub` after the stored field typing). -/
theorem Value.retargetOfRaise_m479B {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d)
    (hwfK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh Α)
    (hhr : BC.HdrRaise_m396B D Δ.toBC Γh T_d τs τs') :
    (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) ∧
    (∀ Α', BC.Subtype D Δ.toBC Γh Α' (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs.map BC.LftVar.ofOpt) τs')) ∧
    (∀ j (hj : j < vs.length) (hj' : j < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length),
      BC.Subtype D Δ.toBC Γh Α vs[j].toBC (T_d.fieldTypesExists n αs τs' (ηs.map some))[j]) ∧
    (Value.adt T n false (some (αs, θ)) τs' vs ηs none φ).WellFormed D Δ Γh Α := by
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, hlen, -, hty, -, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  obtain ⟨hlenτ, hτv, hcallv, hwτ'⟩ := hhr
  have hwτ : ∀ j (hj : j < τs.length), BC.Ty.WellFormed D Δ.toBC τs[j] :=
    fun j hj => hτwf _ (List.getElem_mem hj)
  have hwτ'' : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hwτ' j hj
  have hhdr : ∀ Α', BC.Subtype D Δ.toBC Γh Α' (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs.map BC.LftVar.ofOpt) τs') :=
    fun Α' => BC.HdrRaise_m396B.subtype ⟨hlenτ, hτv, hcallv, hwτ'⟩ hT hwτ Α'
  have hcmp := BC.HdrRaise_m396B.compat ⟨hlenτ, hτv, hcallv, hwτ'⟩ hD hwτ
  have hfs := BC.HdrRaise_m396B.fieldSub ⟨hlenτ, hτv, hcallv, hwτ'⟩ hD hT hτs hτwf (αs := αs)
    n (ηs.map some) Α
  have hfld : ∀ j (hj : j < vs.length)
      (hj' : j < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length),
      BC.Subtype D Δ.toBC Γh Α vs[j].toBC (T_d.fieldTypesExists n αs τs' (ηs.map some))[j] := by
    intro j hj hj'
    have hjo : j < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hj
    exact BC.SubtypeM.trans (hty trivial j hj hjo) (hfs j hjo hj')
  obtain ⟨hwfr, -⟩ := Value.foldedRetarget_m396B hD hwfK hlenτ (fun j hj => hcmp j hj _) hhdr
    hwτ'' (fun T_d'' hT'' j hj hj' => by
      cases hT.unique hT''
      exact hfld j hj hj')
  exact ⟨hcmp, hhdr, hfld, hwfr⟩

/-- **A RAISE-DR chain is a RAISE-DR** (round m479B, any depth): by induction on the chain. At the
    leaf, m396B's construction (`Env.PostWalkStepRD_m385I.of_raiseDRT_m396B`): the first Dead-Right
    crossing of the raised field typing (`BC.SubtypeTF.DeadRightAlong.first_fdr`) is rewritten to
    `DMB(β, …, some Y)` (LLBCα Subtype-MutableBorrow-Dead-Right; `Y` forgettable from BC's Dead-Right
    premise, `Forgettable.of_toBC`), the field re-checks by the crossing's rebuild, the retargeted
    fold is well formed (`Value.retargetOfRaise_m479B`, `Value.WellFormed.replaceFoldedField`). At a
    step, the nested chain's raised fold is written at `R` and re-checked by the step's rebuild. The
    chain's path `P` extends the RAISE-DR's (`P = Pa ++ Z`); the result keeps the fold's shape with
    the raised header. -/
theorem Value.RDChain_m479B.raiseDR {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed) :
    ∀ {Α : BC.LftSet} {K : Value} {τs' : List BC.Ty} {P : PathElems},
      Value.RDChain_m479B D Δ Γh Α K τs' P →
      K.WellFormed D Δ Γh Α → K.AllValidLifetimes Γh → K.HiddenLive Γh → K.AnchorsDead Γh →
      ∃ (K' : Value) (Pa : PathElems) (C : Value) (Z : PathElems),
        Value.RaiseDR_m385I D Δ Γh Α K K' Pa C ∧ P = Pa ++ Z ∧ K'.WellFormed D Δ Γh Α ∧
        ∀ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
          (vs : List Value) (ηs : List Lifetime) (φ : Bool),
          K = .adt T n false (some (αs, θ)) τs vs ηs none φ →
          ∃ vs', K' = .adt T n false (some (αs, θ)) τs' vs' ηs none φ := by
  intro Α K τs' P h
  induction h with
  | @leaf Α Α₀ T n αs θ τs τs' vs ηs φ k P₁L T_d hk hT hk' hhr hvτ' hQ₁ hΑ₀ hsub hdr =>
      intro hwfK halK hHL hAD
      generalize hQ1e : P₁L ++ [PathElem.deref] = Q₁ at hQ₁ hdr
      obtain ⟨hcmp, hhdr, -, hwfKr⟩ := Value.retargetOfRaise_m479B hD hT hwfK hhr
      have hwfK₀ := hwfK
      obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
      cases hT.unique hT'
      obtain ⟨hlenτ, -, -, hwτ'⟩ := hhr
      have hwτ'' : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        exact hwτ' j hj
      -- the crossing in the raised field typing
      have hwfk : vs[k].WellFormed D Δ Γh Α := (hwfK.foldedField hk).1
      have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
      have hτkwf : (T_d.fieldTypesExists n αs τs' (ηs.map some))[k].WellFormed D Δ.toBC :=
        BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT (hlenτ ▸ hτs).symm hwτ'' k hk'
      obtain ⟨Q₁b, Q₂b, α, β, τ_p, τ_c, τ'_p, τ'_c, hQe, hσ₁, hτ₁, hodr, hfB, hcomp, hrebL⟩ :=
        BC.SubtypeTF.DeadRightAlong.first_fdr hfwf (hsub.toTransFree hD hfwf) hdr
      obtain ⟨P₁, P₂, ℓ, α₀, α', τ_p_0, τ_p', w, rfl, rfl, hrC⟩ := hQ₁.mutBorrow_of_toBC_drr hQe hσ₁
      have hpre : P₁ <+: P₁L := PathElems.prefix_of_deref_m465A hQ1e
      have hP₁ : vs[k].StructAlong P₁ := Value.StructAlong.prefix_fdr hQ₁ hrC
      have hCto : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC = .mutBorrow α τ_p τ_c :=
        (Read.structAt_toBC hrC hP₁).det hσ₁
      -- the crossed borrow's well-formedness, validity, hidden liveness and anchors
      have hKsp : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).FoldedSpineAlong
          (.field k :: P₁) :=
        ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P₁ hP₁⟩
      have hrKN : Read (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) (.field k :: P₁)
          (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
        Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrC⟩
      have hnwf := Value.WellFormed.read_at_spine hrKN hwfK hKsp
      simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
      have halN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AllValidLifetimes Γh := halK.read hrKN
      have hHLN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).HiddenLive Γh := fun η hη =>
        hHL η (hrKN.hidden_subset η hη)
      have hbot : PathElem.bot ∉ (PathElem.field k :: P₁) := by
        simp only [List.mem_cons, reduceCtorEq, false_or]
        exact (Value.StructAlong.foldedSpine P₁ hP₁).var_bot_not_mem.2
      have hancN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AnchorsDead Γh :=
        Read.anchorsDead hrKN hbot hAD
      -- the forgettability, at the LLBCα index
      have hret := Value.alphaS_retarget (Γ := Γh) (Α' := Α₀) (f := vs[k]) P₁ hwfk hP₁
        (fun β hβ => .inr ⟨β, hΑ₀ hβ, .reflOld rfl⟩)
      have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh Α vs[k] P₁) false
          (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC := hCto ▸ hfB.change_alpha hret
      have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
      -- the target node (in the RAISED field type)
      have hwτT := hτ₁.wellFormed hτkwf
      obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτT
      obtain ⟨hαs, -, -, -, -⟩ := halK
      have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
        intro γ hγ
        obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
        exact hHL η (by simp [Value.hidden, hη])
      have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hvτ' n (fun γ hγ => (hηs γ hγ).valid)
        (List.getElem_mem hk')
      obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hτ₁.allValid_wvs hτf)
      have hcompT : CompatType D (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) (.mutBorrow β τ'_p τ'_c) := by
        unfold CompatType
        rw [hCto]
        exact hcomp
      -- the leaf
      have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
          (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).WellFormed D Δ Γh
          (Value.alphaAt Γh Α vs[k] P₁) := by
        unfold Value.WellFormed
        exact ⟨hpc, hodr.1, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
      have hleaf : ∀ Λ, Subtype D Δ Γh (Value.alphaAt Γh Α vs[k] P₁) Λ
          (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)
          (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))) :=
        fun _ => .mutBorrowDeadRight rfl hodr.1 (.refl rfl) hforg hpc hcompT
      have hval : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
          (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).AllValidLifetimes Γh :=
        ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
          hτ'pv, hτ'cv, hτ'cv, halN⟩
      obtain ⟨f', hwP⟩ := read_write_exists hrC (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
        (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)))
      have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwP
      rw [hCto] at hrep
      have hre : BC.Subtype D Δ.toBC Γh Α f'.toBC
          (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] :=
        (hrebL _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype.mono_alpha hΑ₀
      have hHLf : vs[k].HiddenLive Γh := fun η hη =>
        hHL η ((Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩ :
          Read (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) [.field k] vs[k]).hidden_subset
            η hη)
      have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ Γh Α Λ' vs[k] f' := fun Λ' hΛ' =>
        Subtype.write_spine hD P₁ (Value.StructAlong.loanSpine (act := false) P₁ hP₁)
          (fun h => by cases h) hwfk hrC hwP hΛ' fun Λ'' _ => hleaf Λ''
      have hwff' : f'.WellFormed D Δ Γh Α :=
        hwP.wellFormed_strict hwfk (hwfk.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hxwf
      obtain ⟨-, hfieldr⟩ := hwfKr.foldedField hk
      obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := vs[k].loanSet) hwfKr hk
        (fun T_d'' hT'' hk'' => by
          cases hT.unique hT''
          exact ⟨.trans (BC.Compat.symm
            (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwfk.weak hD)).2)
            (hfieldr T_d hT hk'').1, hre⟩) hwff' hsubf
      obtain ⟨Z, hZ⟩ := hpre
      refine ⟨_, .field k :: P₁, _, Z, .leafDR hk (hhdr ∅) hcmp hvτ' hwfK
        (Value.StructAlong.loanSpine P₁ hP₁) hrC hwP (fun Λ => hleaf Λ) hval hwfK'
        ⟨[], ℓ, α₀, α', τ_p_0, τ_p', w, .base rfl rfl, by simp, Value.NoVmlAlong.nil⟩,
        by rw [← hZ]; simp, hwfK', ?_⟩
      intro T₂ n₂ αs₂ θ₂ τs₂ vs₂ ηs₂ φ₂ he
      simp only [Value.adt.injEq] at he
      obtain ⟨rfl, rfl, -, he₁, -, -, rfl, -, rfl⟩ := he
      simp only [Option.some.injEq, Prod.mk.injEq] at he₁
      obtain ⟨rfl, rfl⟩ := he₁
      exact ⟨_, rfl⟩
  | @step Α T n αs θ τs τs' vs ηs φ k R T₁ n₁ αs₁ θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ P T_d hk hT hk' hhr
      hvτ' hR hrK₁ hreb _ ih =>
      intro hwfK halK hHL hAD
      obtain ⟨hcmp, hhdr, -, hwfKr⟩ := Value.retargetOfRaise_m479B hD hT hwfK hhr
      have hwfk : vs[k].WellFormed D Δ Γh Α := (hwfK.foldedField hk).1
      -- the nested fold
      have hKR : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).FoldedSpineAlong
          (.field k :: R) :=
        ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine R hR⟩
      have hrKK₁ : Read (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) (.field k :: R)
          (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrK₁⟩
      have hwfK₁ := Value.WellFormed.read_at_spine hrKK₁ hwfK hKR
      simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hwfK₁
      have hbot : PathElem.bot ∉ (PathElem.field k :: R) := by
        simp only [List.mem_cons, reduceCtorEq, false_or]
        exact (Value.StructAlong.foldedSpine R hR).var_bot_not_mem.2
      obtain ⟨K₁', Pa, C, Z, hRD₁, hPe, hwfK₁', hform₁⟩ := ih hwfK₁ (halK.read hrKK₁)
        (fun η hη => hHL η (hrKK₁.hidden_subset η hη)) (Read.anchorsDead hrKK₁ hbot hAD)
      obtain ⟨vs₁', rfl⟩ := hform₁ T₁ n₁ αs₁ θ₁ τs₁ vs₁ ηs₁ φ₁ rfl
      -- the nested raised fold written back
      obtain ⟨f', hwR⟩ := read_write_exists hrK₁
        (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁' vs₁' ηs₁ none φ₁)
      have hHLf : vs[k].HiddenLive Γh := fun η hη =>
        hHL η ((Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩ :
          Read (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) [.field k] vs[k]).hidden_subset
            η hη)
      have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ Γh Α Λ' vs[k] f' := fun Λ' hΛ' =>
        Subtype.write_spine hD R (Value.StructAlong.loanSpine (act := false) R hR)
          (fun h => by cases h) hwfk hrK₁ hwR hΛ' fun Λ'' hΛ'' =>
            hRD₁.subtype hD Λ'' ((Read.loanSet_subset hrK₁).trans (hΛ'.trans hΛ''))
      have hwff' : f'.WellFormed D Δ Γh Α :=
        hwR.wellFormed_strict hwfk (hwfk.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hwfK₁'
      have hrepR := Write.toBC_replaceAt_struct R hR hrK₁ hwR
      rw [Value.toBC_adtF_m396B, Value.toBC_adtF_m396B] at hrepR
      obtain ⟨-, hfieldr⟩ := hwfKr.foldedField hk
      obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := vs[k].loanSet) hwfKr hk
        (fun T_d'' hT'' hk'' => by
          cases hT.unique hT''
          exact ⟨.trans (BC.Compat.symm
            (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwfk.weak hD)).2)
            (hfieldr T_d hT hk'').1, hreb _ hrepR⟩) hwff' hsubf
      refine ⟨_, .field k :: (R ++ Pa), C, Z, .step hk (hhdr ∅) hcmp hvτ' hwfK
        (Value.StructAlong.loanSpine R hR) hrK₁ hRD₁ hwR hwfK', by rw [hPe]; simp, hwfK', ?_⟩
      intro T₂ n₂ αs₂ θ₂ τs₂ vs₂ ηs₂ φ₂ he
      simp only [Value.adt.injEq] at he
      obtain ⟨rfl, rfl, -, he₁, -, -, rfl, -, rfl⟩ := he
      simp only [Option.some.injEq, Prod.mk.injEq] at he₁
      obtain ⟨rfl, rfl⟩ := he₁
      exact ⟨_, rfl⟩

/-- The reflexive header raise (round m479B): an anchor keeps its header. -/
theorem BC.HdrRaise_m396B.refl_m479B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {T_d : BC.TypeDecl}
    {τs : List BC.Ty} (hwτ : ∀ j (hj : j < τs.length), BC.Ty.WellFormed D Δ τs[j]) :
    BC.HdrRaise_m396B D Δ Γ T_d τs τs := by
  refine ⟨rfl, fun j _ => ?_, fun j _ _ => BC.SubtypeMV.refl_self, hwτ⟩
  generalize T_d.tyVarVariance j = p
  cases p with
  | covariant => exact .covariant (.refl rfl)
  | contravariant => exact .contravariant (.refl rfl)
  | invariant => exact .invariant (.refl rfl) (.refl rfl)

/-- Proof-only (round m479B): **the multi-level RAISE-DR test** — a fold anchor `K` at the folded
    spine `Q` of the binding `i` (its header KEPT: the chain raises `K` to its own header) carries a
    RAISE-DR chain (`Value.RDChain_m479B`, any depth) ending at `P`, and the walk gate selects no
    mutable borrow crossed strictly above the end of the chain. m465A's leaf-gated test is the
    instance of depth two (a `step` at the anchor, a `leaf` at the nested fold). -/
def Env.RaiseDRChainT_m479B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (P : PathElems),
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Value.RDChain_m479B D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) τs P ∧
    (∀ (X₁ X₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = X₁ ++ .deref :: X₂ →
      Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) X₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ Env.WalkGate D Γ Tr Ω i root Q α₀ α)

/-- **The producer of the multi-level RAISE-DR** (round m479B): at a current-frame binding the test
    `Env.RaiseDRChainT_m479B` gives a RAISE-DR step (`Value.RDChain_m479B.raiseDR` at the anchor, its
    header kept); once the step keeps the hidden lifetimes and anchor pairs it keeps the trigger
    cover — located at its anchor and chain (`Env.memberBack_anchor_m471B`), a failing subject
    crossed there being a selected borrow crossed above the end of the chain, which the test
    excludes (`Env.CrossSafe_m471B`). -/
theorem Env.PostWalkStepRD_m385I.of_chainC_m479B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hT : Env.RaiseDRChainT_m479B D Δ Γ Tr Ω i root) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' ∧
      (Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors →
        Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω') := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, P, hQ, hrK, hch, hsel⟩ := hT
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  have hHL : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).HiddenLive (Env.hctx Γ Ω) :=
    fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η hη))
  have hAD : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AnchorsDead (Env.hctx Γ Ω) :=
    Read.anchorsDead_of_binding hhw hmem hrK hQ.var_bot_not_mem.2
  obtain ⟨K', Pa, C, Z, hRD, hPe, -, hform⟩ := hch.raiseDR hD hwfK halK hHL hAD
  obtain ⟨vs', rfl⟩ := hform T n αs θ₀ τs vs ηs φ rfl
  obtain ⟨out, hwK⟩ := read_write_exists hrK (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ)
  have hbc : (Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC := by
    simp [Value.toBC]
  /- the crossing fact: no crossed borrow is selected -/
  have hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ) Pa := by
    intro X₁ X₂ ℓ' β₀ β' σp0 σp w₁ w₁' hPe' hr₁ _ hS
    refine absurd hS (hsel X₁ (X₂ ++ Z) ℓ' β₀ β' σp0 σp w₁ ?_ hr₁)
    rw [hPe, hPe']
    simp
  have hstep : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q, _, _, Pa, C, hcr, hb, hQ, hrK, hwK, hRD, hbc, rfl, hcur⟩
  refine ⟨_, hstep, fun hHA => ?_⟩
  obtain ⟨hh, ha⟩ := hHA
  have hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hh]
  have hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  /- the step is located at its anchor and chain -/
  have hm := Env.memberBack_anchor_m471B (Pc := Pa) hb hQ hrK hwK hbc
    Value.visibleChildAt_fold_m471B Value.visibleChildAt_fold_m471B hRD.subjBackR_m471B
    (hcr.hx_m471B fun _ _ _ _ _ _ he => by cases he) hhid hanc
  /- a failing subject crossed there is a selected borrow crossed above the end of the chain -/
  have hsafe : Env.CrossSafe_m471B D Δ Γ Ω i Q Pa := by
    intro U Y x' root' ℓ' β₀ β' σp0 σp w₁ hPc hs _ _
    obtain ⟨-, hget', hrr, -, hal, hβ₀, hβ₀p⟩ := hs
    rw [hb] at hget'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
    obtain ⟨K₀, hK₀, hrest⟩ := Read.split hrr
    cases hK₀.det hrK
    cases U with
    | nil => cases Read.det hrest (.base rfl rfl)
    | cons e X =>
        have hnh : ¬ Ω.InsideFoldedHidingChain ((⟨i, Q⟩ : Path) ++ (e :: X)) β₀ :=
          Value.PinnableAlong.not_ifhc_m437A (π := ⟨i, Q ++ e :: X⟩) hb hal
        refine absurd (Env.WalkGate.of_fks_m440B (Tr := Tr) (root := root) (α := some β') (.inl
          (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hβ₀, hβ₀p⟩)) hnh)
          (hsel (e :: X) (Y ++ Z) ℓ' β₀ (some β') σp0 σp w₁ ?_ hrest)
        rw [hPe, hPc]
        simp
  exact fun h => h.memberBack_m471B hm hsafe (Env.hctx_congr hhid hanc)

/-- **The ordered producer of the multi-level RAISE-DR** (round m479B): with `hHA` on RAISE-DR steps
    (the dispatcher's `Env.WalkHA_m471B`), the chain's step keeps the trigger cover. -/
theorem Env.PostWalkStepRD_m385I.of_chainOrd_m479B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hT : Env.RaiseDRChainT_m479B D Δ Γ Tr Ω i root)
    (hHA : ∀ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' →
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' ∧
      (Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω') := by
  obtain ⟨Ω', h, hk⟩ := Env.PostWalkStepRD_m385I.of_chainC_m479B hc hb hcur hT
  exact ⟨Ω', h, hk (hHA Ω' h)⟩

/-! ### Raise prefixes: the chain from an anchor down to a nested fold -/

/-- The BC view of a folded value with its header raised to `τs'` (round m479B). -/
def Value.raisedView_m479B : Value → List BC.Ty → BC.Ty
  | .adt T _ _ (some (αs, _)) _ _ _ _ _, τs' => .adt T (αs.map BC.LftVar.ofOpt) τs'
  | K, _ => K.toBC

/-- Proof-only (round m479B): **a raise prefix** from the fold `K` (index `Α`, its header raised to
    `τs'`) along `L` down to the fold `K'` (index `Α'`), which the RAISED field type of its parent
    assigns the header `τs''`: at each level the header raise (`BC.HdrRaise_m396B`), the nested fold
    at a structural path `R` of the field, the raised field type's node there (`T₁⟨αs₁, τs₁'⟩`, the
    lifetime arguments kept) and the field's re-check with the nested view raised. A prefix followed by
    a chain at `K'` is a chain at `K` (`Value.RDPrefix_m479B.chain`). -/
inductive Value.RDPrefix_m479B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) :
    BC.LftSet → Value → List BC.Ty → PathElems → BC.LftSet → Value → List BC.Ty → Prop
  | here {Α : BC.LftSet} {K : Value} {τs' : List BC.Ty} :
      Value.RDPrefix_m479B D Δ Γh Α K τs' [] Α K τs'
  | step {Α : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {R : PathElems} {T₁ : String} {n₁ : Nat} {αs₁ : List (Option Lifetime)} {θ₁ : BC.Ty}
      {τs₁ τs₁' : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool}
      {L : PathElems} {Α' : BC.LftSet} {K' : Value} {τs'' : List BC.Ty} {T_d : BC.TypeDecl}
      (hk : k < vs.length) (hT : D.HasTypeDecl T T_d)
      (hk' : k < (T_d.fieldTypesExists n αs τs' (ηs.map some)).length) :
      BC.HdrRaise_m396B D Δ.toBC Γh T_d τs τs' →
      (∀ τ ∈ τs', τ.ValidLifetimes Γh) →
      vs[k].StructAlong R →
      Read vs[k] R (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) →
      BC.Ty.StructAt (T_d.fieldTypesExists n αs τs' (ηs.map some))[k] (PathElems.toBCS R)
        (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁') →
      (∀ σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS R)
          (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁) (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁') σ' →
        BC.Subtype D Δ.toBC Γh Α σ' (T_d.fieldTypesExists n αs τs' (ηs.map some))[k]) →
      Value.RDPrefix_m479B D Δ Γh (Value.alphaAt Γh Α vs[k] R)
        (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) τs₁' L Α' K' τs'' →
      Value.RDPrefix_m479B D Δ Γh Α (.adt T n false (some (αs, θ)) τs vs ηs none φ) τs'
        (.field k :: (R ++ L)) Α' K' τs''

namespace Value.RDPrefix_m479B

variable {Δ : TyVarCtx} {Γh : BC.LftCtx}

/-- **A prefix followed by a chain is a chain.** -/
theorem chain {Α : BC.LftSet} {K : Value} {τs' : List BC.Ty} {L : PathElems} {Α' : BC.LftSet}
    {K' : Value} {τs'' : List BC.Ty} (h : Value.RDPrefix_m479B D Δ Γh Α K τs' L Α' K' τs'')
    {P : PathElems} (hc : Value.RDChain_m479B D Δ Γh Α' K' τs'' P) :
    Value.RDChain_m479B D Δ Γh Α K τs' (L ++ P) := by
  induction h with
  | here => simpa using hc
  | @step Α T n αs θ τs τs' vs ηs φ k R T₁ n₁ αs₁ θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ L Α' K' τs'' T_d hk hT hk'
      hhr hv hR hrK₁ _ hreb _ ih =>
      have h' := Value.RDChain_m479B.step (θ := θ) (φ := φ) hk hT hk' hhr hv hR hrK₁ hreb (ih hc)
      simpa [List.append_assoc] using h'

/-- **The end of a prefix is read along it.** -/
theorem read {Α : BC.LftSet} {K : Value} {τs' : List BC.Ty} {L : PathElems} {Α' : BC.LftSet}
    {K' : Value} {τs'' : List BC.Ty} (h : Value.RDPrefix_m479B D Δ Γh Α K τs' L Α' K' τs'') :
    Read K L K' := by
  induction h with
  | here => exact .base rfl rfl
  | step hk _ _ _ _ _ hrK₁ _ _ _ ih =>
      exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrK₁.append ih⟩

/-- **The index at the end of a prefix is the index along its path.** -/
theorem alpha {Α : BC.LftSet} {K : Value} {τs' : List BC.Ty} {L : PathElems} {Α' : BC.LftSet}
    {K' : Value} {τs'' : List BC.Ty} (h : Value.RDPrefix_m479B D Δ Γh Α K τs' L Α' K' τs'') :
    Α' = Value.alphaAt Γh Α K L := by
  induction h with
  | here => rfl
  | @step Α T n αs θ τs τs' vs ηs φ k R T₁ n₁ αs₁ θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ L Α' K' τs'' T_d hk _ _ _
      _ _ hrK₁ _ _ _ ih =>
      rw [ih]
      simp only [Value.alphaAt, List.getElem?_eq_getElem hk]
      rw [Value.alphaAt_append hrK₁]

/-- **The raised views along a prefix are dead-good** (DEAD-GOOD transported along the transparent
    path `StructAt R` then the field instance at the hidden — live — existentials). -/
theorem deadGood {Α : BC.LftSet} {K : Value} {τs' : List BC.Ty}
    {L : PathElems} {Α' : BC.LftSet} {K' : Value} {τs'' : List BC.Ty}
    (h : Value.RDPrefix_m479B D Δ Γh Α K τs' L Α' K' τs'') :
    K.WellFormed D Δ Γh Α → K.HiddenLive Γh →
    BC.Ty.DeadGood_m256A D Δ.toBC Γh (Value.raisedView_m479B K τs') →
    BC.Ty.DeadGood_m256A D Δ.toBC Γh (Value.raisedView_m479B K' τs'') := by
  induction h with
  | here => exact fun _ _ hg => hg
  | @step Α T n αs θ τs τs' vs ηs φ k R T₁ n₁ αs₁ θ₁ τs₁ τs₁' vs₁ ηs₁ φ₁ L Α' K' τs'' T_d hk hT
      hk' _ _ hR hrK₁ hnode _ _ ih =>
      intro hwfK hHL hg
      have hwfK₀ := hwfK
      obtain ⟨T_d', hT', -, -, -, -, -, hex, -⟩ := hwfK₀
      cases hT.unique hT'
      obtain ⟨hηl, -, -⟩ := hex rfl
      have hok : ∀ g ∈ ηs.map some, ¬ BC.LftDead Γh g := by
        intro g hg' hdead
        obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hg'
        cases hdead with
        | dead heq hnl =>
            cases heq
            exact hnl (hHL η (by simp [Value.hidden, hη]))
        | emptyDead heq => cases heq
      have hKR : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).FoldedSpineAlong
          (.field k :: R) :=
        ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine R hR⟩
      have hrKK₁ : Read (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) (.field k :: R)
          (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
        Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrK₁⟩
      have hwfK₁ := Value.WellFormed.read_at_spine hrKK₁ hwfK hKR
      simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hwfK₁
      refine ih hwfK₁ (fun η hη => hHL η (hrKK₁.hidden_subset η hη)) ?_
      have hg' : BC.Ty.DeadGood_m256A D Δ.toBC Γh (.adt T (αs.map BC.LftVar.ofOpt) τs') := hg
      exact hg'.along (.adt hT (by simpa using hηl) hok (List.getElem?_eq_getElem hk')
        (BC.Ty.StructAt.gpath_m409B hnode))

end Value.RDPrefix_m479B

end BorrowCheck.LLBCA

end
