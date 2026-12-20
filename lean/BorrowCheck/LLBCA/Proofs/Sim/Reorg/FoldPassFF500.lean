module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFStep490

@[expose] public section

/-! # The fold pass under R10.3: the DEAD-RIGHT-F ∅-alternative (round m500A)

Proof-only (`reports/bc3-wA-m500.md`, `reports/bc3-wA-m498.md` cp. 2). A fold-pass move inside the
field `k` of a folded value takes its field re-check at the fold's VALUE index; under R10.3
(`Env.FoldedFieldsAtEmpty`) the same field is typed at `∅`, where a mutable borrow crossed by the
move's path may be related to the field type ONLY by Subtype-MutableBorrow-Dead-Right
(`BC.SubtypeTF.DeadRightAlong` at `∅`) while the value index relates it by the congruence (m498A's
counter-shape for WRAP). There the move may break R10.3, and the **∅-alternative** is
DEAD-RIGHT-F of the first such crossing, read off R10.3's own `∅` typing: the dead borrow's BC view
is exactly the field type's node, so the rebuild re-checks the new field at `∅` and R10.3 is kept;
the step lowers `openMbCount` like every DEAD-RIGHT-F (`fold_pass_deadRightF`).

* `Env.DRAtEmptyAt_m500A`: the ∅-Dead-Right witness at a folded field of a binding;
* `Env.FoldDeadRightAt.of_deadRightAlongFF_m500A`: DEAD-RIGHT-F from the witness, with its R10.3
  data (`Env.StepFF_m490B`);
* `Env.FoldPassStep.ff_m500A`: R10.3 across a pass step carrying its R10.3 data;
* `fold_pass_deadRightFF_m500A` (`FoldPassRunFF500.lean`): the alternative as a current-frame step of
  the pass, keeping R10.3.
-/

namespace BorrowCheck.LLBCA

/-- Proof-only (round m500A): **a Dead-Right crossing at `∅`** in the binding `i`: inside the field
    `k` of the unanchored folded value read at `Q` along a folded spine, the structural path `P` of
    the field crosses a mutable borrow related to the field type only by
    Subtype-MutableBorrow-Dead-Right, AT THE EMPTY INDEX (`BC.SubtypeTF.DeadRightAlong` at `∅`). -/
def Env.DRAtEmptyAt_m500A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat) :
    Prop :=
  ∃ (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems)
    (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k].StructAlong P ∧
    BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) ∅ vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)

/-- **DEAD-RIGHT-F from a Dead-Right crossing at `∅`, with its R10.3 data** (the ∅-alternative):
    as `Env.FoldDeadRightAt.of_deadRightAlong`, the field typing being R10.3's at `∅` instead of
    the well-formedness one at the fold's value index. The first crossing (`first_fdr` at `∅`) is
    rewritten into the dead borrow whose BC view is the field type's node; the rebuild above it
    re-checks the new field at `∅` (R10.3's data, `Env.StepFF_m490B`), hence at the value index
    (`BC.Subtype.of_empty_alpha`, what `Env.FoldDeadRightAt` stores); the forgettability of the
    crossed borrow, read at the `∅`-tracked index, retargets to its LLBCα index (`∅` retargets to
    every index). -/
theorem Env.FoldDeadRightAt.of_deadRightAlongFF_m500A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat} (hd : Env.DRAtEmptyAt_m500A D Δ Γ Ω i) :
    ∃ out, Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) ∧
      Env.StepFF_m490B D Δ Γ Ω (Ω.update i out) := by
  obtain ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, T_d, hT, hk', hget, hQ, hrK, hP,
    hdr⟩ := hd
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  -- the field typing at `∅`, from R10.3
  have hsub0 : BC.Subtype D Δ.toBC Γh ∅ vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    have hroot := (Value.FFAR_iff_children.mp (hff.read_m487A hget hrK)).1
    have h := hroot αs θ₀ T_d rfl rfl hT k hk hk'
    rwa [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at h
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQe, hσ₁, hτ₁, hodr, hfB, hcomp, hreb⟩ :=
    BC.SubtypeTF.DeadRightAlong.first_fdr hfwf (hsub0.toTransFree hD hfwf) hdr
  obtain ⟨P₁, P₂, ℓ, α₀, α', τ_p_0, τ_p', w, rfl, rfl, hrC⟩ := hP.mutBorrow_of_toBC_drr hQe hσ₁
  have hP₁ : vs[k].StructAlong P₁ := Value.StructAlong.prefix_fdr hP hrC
  have hCto : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC = .mutBorrow α τ_p τ_c :=
    (Read.structAt_toBC hrC hP₁).det hσ₁
  -- the node's well-formedness, validity, hidden liveness and anchors
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P₁ hP₁⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrC⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) := .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.StructAlong.foldedSpine P₁ hP₁).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  -- the forgettability, at the LLBCα index (`∅` retargets to it)
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := ∅) (Α := ΑK) (f := vs[k]) P₁ hwfk hP₁
    (fun β hβ => absurd hβ (Finset.notMem_empty β))
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh ΑK vs[k] P₁) false
      (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC := hCto ▸ hfB.change_alpha hret
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node
  have hwτ₁ := hτ₁.wellFormed hτkwf
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτ₁
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hτ₁.allValid_wvs hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  -- the new node
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P₁) := by
    unfold Value.WellFormed
    exact ⟨hpc, hodr.1, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrC (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwP
  rw [hCto] at hrep
  -- the re-check at `∅` (R10.3's data), and at the value index
  have hre0 : BC.Subtype D Δ.toBC Γh ∅ f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh ΑK f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    exact hre0.of_empty_alpha
  have hhard : ∀ P' S y, P₁ = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅ := by
    intro P' S y hPS hy
    by_cases hS : S = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrC
      rfl
    · exact Value.StructAlong.hardInit_strict P' (hPS ▸ hP₁) hS hy
  refine ⟨out, ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁, f', ℓ, α₀, α', τ_p_0,
    τ_p', w, β, τ'_p, τ'_c, hget, hQ, hrK, hwK, Value.StructAlong.loanSpine P₁ hP₁, hrC, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hodr.1 (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl⟩, ?_⟩
  refine .inl ⟨i, .named x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P₁,
    .mutBorrow ℓ α₀ α' τ_p_0 τ_p' w, .deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)), f', hget, hrK, hwK,
    Value.StructAlong.loanSpine P₁ hP₁, hrC, hwP, fun h => by simpa only [Value.FFAR] using h,
    fun T_d' hT' hk'' => ?_, rfl⟩
  cases hT.unique hT'
  rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)]
  exact hre0

/-- **R10.3 across a step of the pass carrying its R10.3 data**: the step keeps the hidden
    lifetimes and the anchor pairs, hence `Γ^Ω`. -/
theorem Env.FoldPassStep.ff_m500A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' : Env} (hs : Env.FoldPassStep D Δ Γ₀ A Ω Ω')
    (hd : Env.StepFF_m490B D Δ Γ₀ Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω' := by
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    rcases hd with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · rfl
    · rfl
  exact hd.ff hff (Env.hctx_congr (fun a => by rw [hs.2.2.2.2.1]) hs.2.2.2.2.2.1 hu)

end BorrowCheck.LLBCA

end
