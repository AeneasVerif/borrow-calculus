module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF503

@[expose] public section

/-! # The fold pass under R10.3: DEAD-RIGHT-F of a forgettable crossing (round m503A)

Proof-only (`reports/bc3-wA-m503.md`). A move inside the current of a mutable borrow `C` crossed
along a structural path of a folded field may break R10.3 although `C` is related to the field
type's dead node `&β mut (τ'_p | τ'_c)` by the congruence at `∅`: after the move the field re-checks
at the fold's value index only by Subtype-MutableBorrow-Dead-Right at `C` (the moved node is no longer
below the field type's node at `∅`). Then `C` itself is forgettable and compatible with the dead
node, and DEAD-RIGHT-F of `C` — whose dead borrow's image IS the field type's node — keeps R10.3:
`Env.altOfForgetStruct_m503A` returns the alternative (`Env.PassAltFF_m503A`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **DEAD-RIGHT-F of a forgettable structural crossing is an alternative under R10.3**
    (round m503A): the mutable borrow `C` at the structural path `P₁` of the field `k` of the
    unanchored folded value at `Q` (binding `i`, current frame), the field type's node there a
    dead mutable borrow `&β mut (τ'_p | τ'_c)`, `C` forgettable at its index tracked from the fold's
    value index and compatible with the node. Under R10.3 the field typing at `∅` decomposes by
    congruences down to `C` (the field type is structural there): DEAD-RIGHT-F of `C` re-checks
    the new field at `∅` by the rebuild with the reflexive leaf (its R10.3 data); or a crossing
    above `C` is a Dead-Right crossing at `∅` (itself an alternative). -/
theorem Env.altOfForgetStruct_m503A {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat}
    (hcur : i < Ω.curFrame.bindings.length) {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α' : Option Lifetime} {τ_p_0 τ_p' : BC.Ty}
    {w : Value} (hP₁ : vs[k].StructAlong P₁)
    (hrC : Read vs[k] P₁ (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hτ₁ : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
      (.mutBorrow β τ'_p τ'_c))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P₁)) false (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC)
    (hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC (.mutBorrow β τ'_p τ'_c)) :
    Env.PassAltFF_m503A D Δ Γ Ω := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  set C : Value := .mutBorrow ℓ α₀ α' τ_p_0 τ_p' w
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  -- the field typing at `∅`, decomposed along `P₁`
  have hsub0 := hff.fieldTy_m503A hget hrK hT hk hk'
  have hσP := Read.structAt_toBC hrC hP₁
  rcases BC.SubtypeTF.structPath_inv hσP hfwf (hsub0.toTransFree hD hfwf) with
    ⟨τu, hst, -, hreb⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₁, hn⟩ | hdr
  rotate_left
  · have hfull := hτ₁
    rw [hQe] at hfull
    exact absurd (hfull.prefix_structHead hst₁) hn
  · exact Env.DRAtEmptyAt_m500A.alt_m503A hwf hhw hff hcur
      ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁, T_d, hT, hk', hget, hQ, hrK, hP₁, hdr⟩
  cases hst.det hτ₁
  rw [BC.Ty.alphaS_empty] at hreb
  -- the node's well-formedness, validity, hidden liveness and anchors
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P₁ hP₁⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrC⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P₁) C :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ C := .base hl hrAll
  have halN : C.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : C.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.StructAlong.foldedSpine P₁ hP₁).var_bot_not_mem.2⟩
  have hancN : C.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  -- the forgettability, at the LLBCα index
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := ΑK) (f := vs[k]) P₁ hwfk hP₁
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh ΑK vs[k] P₁) false C.toBC :=
    hfB.change_alpha hret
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
  have hcompT : CompatType D C (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    exact hcomp
  -- the new node
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P₁) := by
    unfold Value.WellFormed
    exact ⟨hpc, hβ, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrC (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwP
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
  have hdrs : Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) :=
    ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁, f', ℓ, α₀, α', τ_p_0,
      τ_p', w, β, τ'_p, τ'_c, hget, hQ, hrK, hwK, Value.StructAlong.loanSpine P₁ hP₁, hrC, hwP,
      hhard, fun _ => .mutBorrowDeadRight rfl hβ (.refl rfl) hforg hpc hcompT, hxwf,
      ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
        hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl⟩
  refine ⟨_, .inl ⟨i, .named x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, P₁, C,
    .deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C), f', hget, hrK, hwK,
    Value.StructAlong.loanSpine P₁ hP₁, hrC, hwP, fun h => by simpa only [Value.FFAR] using h,
    fun T_d' hT' hk'' => ?_, rfl⟩, .inl (hdrs.toStep hcur)⟩
  cases hT.unique hT'
  rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)]
  exact hre0

end BorrowCheck.LLBCA

end
