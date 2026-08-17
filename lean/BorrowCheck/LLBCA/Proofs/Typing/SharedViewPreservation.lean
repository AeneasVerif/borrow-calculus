import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
import BorrowCheck.LLBCA.Proofs.Typing.ToBC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem ctxLe_refl (Γ : LftCtx) : BC.Ctx.Le Γ Γ :=
  ⟨subset_rfl, fun _ hdead => BC.LftDead.mem hdead⟩

private theorem ctxLe_trans {Γ Γ' Γ'' : LftCtx}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ'' : BC.Ctx.Le Γ' Γ'') :
    BC.Ctx.Le Γ Γ'' :=
  ⟨Set.Subset.trans hΓΓ'.1 hΓ'Γ''.1,
    fun x hdead => hΓ'Γ''.lftDead (hΓΓ'.2 x hdead)⟩
private theorem Values.WellFormed.of_get {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ) :
    Values.WellFormed D Δ Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨by
          convert h 0 (by simp) using 1
          simp only [List.getElem_cons_zero],
        ih (fun i hi => by
          convert h (i + 1)
            (by simpa using Nat.succ_lt_succ hi) using 1
          simp only [List.getElem_cons_succ])⟩

theorem Value.WellFormed.subtype_of_le {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hwf : v.WellFormed D Δ Γ')
    (hsub : Subtype D Δ Γ Λ v v') :
    v'.WellFormed D Δ Γ' := by
  revert hwf
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ v v' _ =>
      v.WellFormed D Δ Γ' → v'.WellFormed D Δ Γ')
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hwf
    exact ih₁₂ (ih₀₁ hwf)
  case mutBorrow =>
    intro Λ v v' ℓ α₀ α β τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hsubInner ih hwf
    subst v
    subst v'
    rcases hwf with ⟨hlft, hcompat, hwfInner, hwfP⟩
    have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
      (BC.Subtype.wellFormed_compat hD hpromise).1.mpr hwfP
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hlft,
      (hcompat.subtype hD hsubInner hwfInner (ih hwfInner)
        (by consdeep)).compat
        (BC.Compat.symm (hpromise.toCompat hD hwfP')),
      ih hwfInner, hwfP'⟩
  case deadMutBorrow =>
    intro Λ v v' α β τ_p τ'_p τ_c τ'_c v_inner
      hv hv' hα hpromise hcurrent hwf
    subst v
    subst v'
    cases v_inner with
    | none =>
        have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
          (BC.Subtype.wellFormed_compat hD hpromise).1.mpr hwf.2.2.1
        have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
          (BC.Subtype.wellFormed_compat hD hcurrent).1.mp hwf.2.2.2
        exact ⟨BC.Compat.trans (hpromise.toCompat hD hwfP')
            (BC.Compat.trans hwf.1 (hcurrent.toCompat hD hwf.2.2.2)),
          BC.LftDead.leDead hwf.2.1 (hΓΓ'.lftLe hα), hwfP', hwfC'⟩
    | some v_inner =>
        have hbc : BC.Subtype D Δ.toBC Γ'
            (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
          .mutBorrow rfl rfl (hΓΓ'.lftLe hα)
            (hpromise.mono hΓΓ') (hcurrent.mono hΓΓ')
        have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
          (BC.Subtype.wellFormed_compat hD hpromise).1.mpr
            hwf.2.2.2.2.2.1
        have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
          (BC.Subtype.wellFormed_compat hD hcurrent).1.mp
            hwf.2.2.2.2.2.2
        exact ⟨BC.Compat.trans (hpromise.toCompat hD hwfP')
            (BC.Compat.trans hwf.1
              (hcurrent.toCompat hD hwf.2.2.2.2.2.2)),
          BC.LftDead.leDead hwf.2.1 (hΓΓ'.lftLe hα),
          hwf.2.2.1.compat (hbc.toCompat hD
            (BC.Value.WellFormed.mutBorrow_iff.mpr
              ⟨hwf.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩)),
          hwf.2.2.2.1, hwf.2.2.2.2.1, hwfP', hwfC'⟩
  case shrBorrow =>
    intro Λ v v' ℓ P α₀ τ₀ α β τ τ'
      hv hv' hα hshared hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hwf.1,
      BC.SharedSubtype.trans hD hwf.2.2.1 hwf.2.1 (hshared.mono hΓΓ'),
      hwf.2.2.1,
      (BC.SharedSubtype.wellFormed_compat hD hshared).1.mp hwf.2.2.2⟩
  case deadShrBorrow =>
    intro Λ v v' α β τ τ' v_inner hv hv' hα hshared hwf
    subst v
    subst v'
    cases v_inner with
    | none =>
        exact ⟨BC.LftDead.leDead hwf.1 (hΓΓ'.lftLe hα),
          (BC.SharedSubtype.wellFormed_compat hD hshared).1.mp hwf.2⟩
    | some v_inner =>
        exact ⟨BC.LftDead.leDead hwf.1 (hΓΓ'.lftLe hα),
          hwf.2.1.compat
            (BC.Compat.shrBorrow rfl rfl
              (hshared.toCompat hD hwf.2.2.2.2)),
          hwf.2.2.1, hwf.2.2.2.1,
          (BC.SharedSubtype.wellFormed_compat hD hshared).1.mp
            hwf.2.2.2.2⟩
  case mutLoan =>
    intro Λ v v' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe hα),
      hseq.mono hΓΓ', hwf.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.1⟩
  case virtualMutLoan =>
    intro Λ v v' v_inner v'_inner α₀ α β τ_f τ_v
      τs τs' hv hv' hα hprefix hsubInner hseq hto hbase
      hforget ih _ hwf
    subst v
    subst v'
    exact ⟨ih hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hα),
      ⟨τ_v, hto, hbase.mono (hΓΓ'.kill (some α₀))⟩,
      hseq.mono hΓΓ', hforget.mono hΓΓ', hwf.2.2.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.2.2.1⟩
  case fakeMutLoan =>
    intro Λ v v' v_inner v'_inner α β
      hv hv' hα hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case fakeMutLoanDeadLeft =>
    intro Λ v v' v_inner α hv hdead hsubInner ih hwf
    subst v
    exact ih hwf
  case shrLoan =>
    intro Λ v v' v_inner v'_inner ℓ α β
      hv hv' hα hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case shrLoanDeadLeft =>
    intro Λ v v' v_inner ℓ α hv hdead hsubInner ih hwf
    subst v
    exact ih hwf
  case box =>
    intro Λ v v' v_inner v'_inner hv hv' hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case tuple =>
    intro Λ v v' vs vs' hv hv' hlen hsubs ih hwf
    subst v
    subst v'
    exact Values.WellFormed.of_get (fun i hi =>
      ih i (by grind) (Values.WellFormed.get hwf i (by grind)))
  case bot =>
    intro Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
      hforget hcompat ih _ hwf
    subst v
    subst v'
    exact ⟨hforget.mono hΓΓ', hcompat, ih hwf,
      CompatType.wellFormed_target hD (ih hwf) hcompat⟩
  case botBotEmpty =>
    intros
    subst_vars
    rename_i hcompat hwf
    exact (BC.Compat.wellFormed_iff hD hcompat).mp hwf
  case botBotValue =>
    intro Λ v v' v_inner w_inner τ τ' hv hv' hcompat hsubInner
      hforget hinnerCompat ih _ hwf
    subst v
    subst v'
    exact ⟨hforget.mono hΓΓ', hinnerCompat, ih hwf.2.2.1,
      (BC.Compat.wellFormed_iff hD hcompat).mp hwf.2.2.2⟩
  case mutBorrowDeadRight =>
    intro Λ v v' α τ_p τ_c hv' hdead
      hforget hpc hcompat _ hwf
    subst v'
    have hwfB : BC.Value.WellFormed D Δ.toBC (BC.Value.mutBorrow α τ_p τ_c) :=
      CompatType.wellFormed_target hD hwf hcompat
    exact ⟨hpc, hΓΓ'.lftDead hdead, hcompat,
      hforget.mono hΓΓ', hwf,
      (BC.Value.WellFormed.mutBorrow_iff.mp hwfB).2.1,
      (BC.Value.WellFormed.mutBorrow_iff.mp hwfB).2.2⟩
  case shrBorrowDeadRight =>
    intro Λ v v' α τ hv' hdead
      hforget hcompat _ hwf
    subst v'
    exact ⟨hΓΓ'.lftDead hdead, hcompat,
      hforget.mono hΓΓ', hwf,
      BC.Value.WellFormed.shrBorrow_iff.mp
        (CompatType.wellFormed_target hD hwf hcompat)⟩
  case virtualMutLoanRight =>
    intro Λ v v' v_inner v'_inner α τ_f τ_v τs
      hv hv' hlive hsubInner hforget hto hbase hseq ih _ hwf
    subst v
    subst v'
    have hwfF : BC.Value.WellFormed D Δ.toBC τ_f :=
      (BC.Subtype.wellFormed_compat hD hbase).1.mp
        (hto.toBC_eq ▸ (ih hwf).toBC)
    exact ⟨ih hwf, BC.LftLe.refl rfl,
      ⟨τ_v, hto, hbase.mono (hΓΓ'.kill (some α))⟩,
      hseq.mono hΓΓ', hforget.mono hΓΓ', hwfF,
      subtypeSequence.wellFormed hD hseq hwfF⟩
  case fakeMutLoanRight =>
    intro Λ v v' v_inner v'_inner α hv hv' hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case shrLoanRight =>
    intro Λ v v' v_inner v'_inner ℓ α hv hv' hfresh
      _hvalueFresh hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case virtualMutLoanDeadLeft =>
    intro Λ v v' v_inner α₀ α τ_f τ_seq vl
      hv hdead hlen hfirst hlast hsubs htos ih hwf
    subst v
    have hchain : ∀ i, (hi : i ≤ (τ_f :: τ_seq).length) →
        (vl.get ⟨i, by rw [hlen]; omega⟩).WellFormed D Δ Γ' := by
      intro i hi
      induction i with
      | zero =>
          simpa [hfirst] using hwf.1
      | succ i ihIndex =>
          exact ih i (Nat.lt_of_succ_le hi)
            (ihIndex (Nat.le_of_succ_le hi))
    have hlastWf :=
      hchain (τ_f :: τ_seq).length (Nat.le_refl _)
    simpa only [List.get_eq_getElem, hlast] using hlastWf
  case adt =>
    intro Λ v v' T n? cons cons' αs τs βs βs' τs' τs'' vs vs'
      hv hv' hbcsub hlen hfieldsub hfieldTypes hconsSome ih hwf
    subst v
    subst v'
    obtain ⟨⟨hlookup', hlenβ, hlenτ', hshared, n, hn, hnlt, hctor⟩, hvsWf⟩ := hwf
    have hbcsub' := hbcsub.mono hΓΓ'
    -- the target arity is recovered from `hbcsub`: transitivity is a derived
    -- theorem, not a constructor, so only `Subtype-Refl` and `Subtype-Adt` can
    -- conclude an ADT-to-ADT step and both preserve the argument lengths
    obtain ⟨_, hlenββ', hlenτττ''⟩ := BC.Subtype.adt_arity hbcsub
    -- the type arguments also have the same shapes, since subtyping implies
    -- compatibility
    have hwfAdt' : BC.Value.WellFormed D Δ.toBC (BC.Value.adt T βs' τs'') :=
      (BC.Subtype.wellFormed_compat hD hbcsub).1.mp hvsWf.2.2
    have hshapes : τs'.map BC.Value.shape = τs''.map BC.Value.shape := by
      have hc := (hbcsub.toCompat hD hvsWf.2.2).toShape
      simp only [BC.Value.shape, BC.Shape.adt.injEq] at hc
      exact hc.2
    have hvs'Wf : Values.WellFormed D Δ Γ' vs' :=
      Values.WellFormed.of_get (fun k hk =>
        ih k (by omega) (Values.WellFormed.get hvsWf.1 k (by omega)))
    simp only [Value.WellFormed]
    refine ⟨⟨hlookup', hlenββ'.symm.trans hlenβ,
      hlenτττ''.symm.trans hlenτ',
      BC.Subtype.trans hD hvsWf.2.1 hshared hbcsub', ?_⟩,
      hvs'Wf, hvsWf.2.1, hwfAdt'⟩
    refine ⟨n, hn, hnlt, fun τf' hτf' => ?_⟩
    -- the declared field types at the source arguments have the same shapes
    -- as those at the target arguments
    set τf := (D.lookup T).fieldTypes n βs τs' with hτfDef
    have hshapesf :=
      BC.TypeDecl.fieldTypes_shape (T_d := D.lookup T) (n := n)
        (αs := βs) hshapes hτf'
    obtain ⟨hlenvs, hcompat, _⟩ := hctor τf hτfDef.symm
    have hlenf : τf.length = τf'.length :=
      BC.Values.shape_map_length hshapesf
    refine ⟨by omega, fun k hk hk' => ?_, fun hconsFalse k hk hk' => ?_⟩
    · -- `CompatType` only constrains shapes, and both steps preserve them
      have hkSource : k < vs.length := by omega
      have hkf : k < τf.length := by omega
      have hcompatSource : CompatType D vs[k] τf[k] :=
        hcompat k hkSource hkf
      have hwfSource := Values.WellFormed.get hvsWf.1 k hkSource
      have hcompatTarget : CompatType D vs'[k] τf[k] :=
        hcompatSource.subtype hD (hfieldsub k hkSource) hwfSource
          (Values.WellFormed.get hvs'Wf k (by omega))
          (Value.WellFormed.consIndexedDeep _ hwfSource)
      have hwfτf' : ∀ k (hk : k < τf'.length),
          BC.Value.WellFormed D Δ.toBC τf'[k] := by
        subst hτf'
        exact BC.TypeDecl.fieldTypes_wellFormed hD hwfAdt' (n := n)
      exact hcompatTarget.compat
        (BC.Compat.ofShape
          (CompatType.wellFormed_target hD hwfSource hcompatSource)
          (hwfτf' k hk')
          (BC.Values.shape_map_getElem hshapesf k hkf hk'))
    · obtain ⟨μ, hto, hsub⟩ :=
        hfieldTypes n hconsFalse hn hnlt τf' hτf' k hk hk'
      exact ⟨μ, hto, hsub.mono hΓΓ'⟩
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case mutBorrowEndable => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial

theorem Value.WellFormed.subtype {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} (hwf : v.WellFormed D Δ Γ)
    (hsub : Subtype D Δ Γ Λ v v') :
    v'.WellFormed D Δ Γ :=
  Value.WellFormed.subtype_of_le hD (ctxLe_refl Γ) hwf hsub

private theorem sizeOf_lt_rightWrapper {v out : Value}
    (h :
      (∃ τ, out = .bot (some v) τ) ∨
      (∃ α₀ α τ_f τs, out = .virtualMutLoan α₀ α v τ_f τs) ∨
      (∃ α, out = .fakeMutLoan α v) ∨
      (∃ ℓ α, out = .shrLoan ℓ α v)) :
    sizeOf v < sizeOf out := by
  rcases h with ⟨τ, rfl⟩ | ⟨α₀, α, τ_f, τs, rfl⟩ |
      ⟨α, rfl⟩ | ⟨ℓ, α, rfl⟩
  · simp_wf
    omega
  · simp_wf
    omega
  · simp_wf
    omega
  · simp_wf
    omega

theorem SharedSubtypeVT.chain_from_stored_view {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Γwf : LftCtx}
    {Λ : Finset LoanId} {views : List BC.Value}
    {vl : List Value} {v₀ v_f : Value}
    {τ_view τ : BC.Value}
    (hlen : vl.length = views.length + 1)
    (hfirst : vl[0] = v₀)
    (hlast : vl[views.length] = v_f)
    (hsubs : ∀ i, (hi : i < views.length) →
      Subtype D Δ Γ (accumulatedLoanSet Λ vl i)
        (vl.get ⟨i, by rw [hlen]; omega⟩)
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩))
    (htos : ∀ i, (hi : i < views.length) →
      ToBC
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩)
        (views.get ⟨i, hi⟩))
    (hsteps : ∀ i, (hi : i < views.length) →
      Value.WellFormed D Δ Γwf
        (vl.get ⟨i, by rw [hlen]; omega⟩) →
      SharedSubtypeVT D Δ Γ'
        (vl.get ⟨i, by rw [hlen]; omega⟩) τ →
      SharedSubtypeVT D Δ Γ'
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩) τ)
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hwf₀ : v₀.WellFormed D Δ Γwf)
    (hmem : τ_view ∈ views)
    (hanchor : ∀ {w : Value}, w.WellFormed D Δ Γwf →
      ToBC w τ_view → SharedSubtypeVT D Δ Γ' w τ) :
    SharedSubtypeVT D Δ Γ' v_f τ := by
  have hwfs : ∀ i, (hi : i ≤ views.length) →
      Value.WellFormed D Δ Γwf
        (vl.get ⟨i, by rw [hlen]; omega⟩) := by
    intro i hi
    induction i with
    | zero =>
        simpa [hfirst] using hwf₀
    | succ i ih =>
        exact Value.WellFormed.subtype_of_le hD hΓwf
          (ih (Nat.le_of_succ_le hi))
          (hsubs i (Nat.lt_of_succ_le hi))
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have hto := htos j hj
  have hviewEq : views[j] = τ_view := hget
  have htoView : ToBC
      (vl.get ⟨j + 1, by rw [hlen]; omega⟩) τ_view := by
    simpa only [List.get_eq_getElem, hviewEq] using hto
  have hanchor : SharedSubtypeVT D Δ Γ'
      (vl.get ⟨j + 1, by rw [hlen]; omega⟩) τ :=
    hanchor (hwfs (j + 1) (by omega)) htoView
  have hafter : ∀ k, (hjk : j + 1 ≤ k) →
      (hk : k ≤ views.length) →
      SharedSubtypeVT D Δ Γ'
        (vl.get ⟨k, by rw [hlen]; omega⟩) τ := by
    intro k hjk hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases heq : k + 1 = j + 1
        · simpa [heq] using hanchor
        · exact hsteps k (by omega)
            (hwfs k (by omega))
            (ih (by omega) (by omega))
  have hfinal := hafter views.length (by omega) (Nat.le_refl _)
  simpa only [List.get_eq_getElem, hlast] using hfinal
/-- `CompatType.subtype` specialised to the shape used throughout the
    structural lemma below: the target's well-formedness and the source's
    deep constructor-indexing are both derivable from the source's. -/
private theorem CompatType.subtype_of_le {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΓwf : BC.Ctx.Le Γ Γwf)
    {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hsub : Subtype D Δ Γ Λ v v')
    (hwf : v.WellFormed D Δ Γwf) :
    CompatType D v' τ :=
  hcompat.subtype hD hsub hwf
    (Value.WellFormed.subtype_of_le hD hΓwf hwf hsub)
    (Value.WellFormed.consIndexedDeep _ hwf)

private theorem SharedSubtypeVT.subtype_structural {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx}
    {Λ : Finset LoanId} {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : v.WellFormed D Δ Γwf)
    (hshared : SharedSubtypeVT D Δ Γ' v τ)
    (hsub : Subtype D Δ Γ Λ v v') :
    SharedSubtypeVT D Δ Γ' v' τ := by
  have key : ∀ fuel, ∀ {Γ Γ' Γwf : LftCtx} {Λ : Finset LoanId}
      {v v' : Value} {τ : BC.Value},
      sizeOf τ < fuel →
      BC.Ctx.Le Γ Γ' →
      BC.Ctx.Le Γ Γwf →
      BC.Ctx.Le Γwf Γ' →
      v.WellFormed D Δ Γwf →
      SharedSubtypeVT D Δ Γ' v τ →
      Subtype D Δ Γ Λ v v' →
      SharedSubtypeVT D Δ Γ' v' τ := by
    intro fuel
    induction fuel with
    | zero =>
        intro Γ Γ' Γwf Λ v v' τ hsize
        omega
    | succ fuel ihFuel =>
      intro Γ Γ' Γwf Λ v v' τ hsize hΓΓ' hΓwf hWfΓ'
        hwf hshared hsub
      revert Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      apply Subtype.rec (t := hsub)
        (motive_1 := fun _ v v' _ =>
          ∀ Γ' τ, sizeOf τ < fuel + 1 →
            BC.Ctx.Le Γ Γ' →
            BC.Ctx.Le Γwf Γ' →
            v.WellFormed D Δ Γwf →
            SharedSubtypeVT D Δ Γ' v τ → SharedSubtypeVT D Δ Γ' v' τ)
        (motive_2 := fun _ _ _ => True)
      case refl =>
        intro Λ v v' hv Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v'
        exact hshared
      case transRule =>
        intro Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        have hshared₁ :=
          ih₀₁ Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        have hwf₁ :=
          Value.WellFormed.subtype_of_le hD hΓwf hwf h₀₁
        exact ih₁₂ Γ' τ hsize hΓΓ' hWfΓ' hwf₁ hshared₁
      case mutBorrow =>
        intro Λ v v' ℓ α₀ α β τ_p τ'_p v_c v'_c
          hv hv' hα hpromise hsubInner ih
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        cases hshared with
        | var hv hτ hcontains => cases hv
        | mutBorrow hsource hτ hge hcompat hinner =>
            injection hsource
            subst_vars
            refine .mutBorrow rfl rfl hge
              (BC.Compat.trans
                (hpromise.toCompat hD
                  ((BC.Subtype.wellFormed_compat hD hpromise).1.mpr
                    hwf.2.2.2))
                hcompat)
              ?_
            exact ih Γ' _ (by
              simp only [BC.Value.mutBorrow.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ' hwf.2.2.1 hinner
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype_of_le hD hΓwf
                (.mutBorrow rfl rfl hα hpromise hsubInner) hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner
                (.mutBorrow rfl rfl hα hpromise hsubInner)
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner
                (.mutBorrow rfl rfl hα hpromise hsubInner)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf
                (.mutBorrow rfl rfl hα hpromise hsubInner) hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf
                (.mutBorrow rfl rfl hα hpromise hsubInner) hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case deadMutBorrow =>
        intro Λ v v' α β τ_p τ'_p τ_c τ'_c v_inner hv hv' hα
          hpromise hcurrent Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype D Δ Γ Λ
            (.deadMutBorrow α τ_p τ_c v_inner)
            (.deadMutBorrow β τ'_p τ'_c v_inner) :=
          .deadMutBorrow rfl rfl hα hpromise hcurrent
        have hsourceDead : BC.LftDead Γ' α := by
          cases v_inner with
          | none => exact hWfΓ'.lftDead hwf.2.1
          | some v_inner => exact hWfΓ'.lftDead hwf.2.1
        cases hshared with
        | var hv hτ hcontains => cases hv
        | deadMutBorrow hsource hτ hge hcompat hinner =>
            injection hsource
            subst_vars
            exact .mutBorrowDeadRight rfl
              (BC.LftDead.leDead hsourceDead hge)
              ((SharedSubtypeVT.toCompat hD hwf
                (.deadMutBorrow rfl rfl hge hcompat
                  hinner)).subtype_of_le hD hΓwf hsubSelf hwf)
        | deadMutBorrowSkip hsource hinner =>
            cases v_inner with
            | none => simp at hsource
            | some v_inner =>
                injection hsource with _ _ _ hopt
                injection hopt with hinnerEq
                subst hinnerEq
                exact .deadMutBorrowSkip rfl hinner
        | bot hτ hcompat => exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner hsubSelf
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case shrBorrow =>
        intro Λ v v' ℓ P α₀ τ₀ α β τ_b τ'_b hv hv' hα hstored
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        cases hshared with
        | var hv hτ hcontains => cases hv
        | shrBorrow hsource hτ hge hview =>
            injection hsource
            subst_vars
            exact .shrBorrow rfl rfl hge hview
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype_of_le hD hΓwf
                (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored) hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner
              (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored)
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner
                (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf
                (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored) hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf
                (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored) hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case deadShrBorrow =>
        intro Λ v v' α β τ_b τ'_b v_inner hv hv' hα hstored
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype D Δ Γ Λ
            (.deadShrBorrow α τ_b v_inner)
            (.deadShrBorrow β τ'_b v_inner) :=
          .deadShrBorrow rfl rfl hα hstored
        have hdeadSource : BC.LftDead Γ' α :=
          match v_inner with
          | none => hWfΓ'.lftDead hwf.1
          | some _ => hWfΓ'.lftDead hwf.1
        cases hshared with
        | var hv hτ hcontains => cases hv
        | deadShrBorrow hsource hτ hge hview =>
            injection hsource
            subst_vars
            exact .shrBorrowDeadRight rfl
              (BC.LftDead.leDead hdeadSource hge)
              ((SharedSubtypeVT.toCompat hD hwf
                (.deadShrBorrow rfl rfl hge
                  hview)).subtype_of_le hD hΓwf hsubSelf hwf)
        | deadShrBorrowSkip hsource hinner =>
            cases v_inner with
            | none => simp at hsource
            | some v_inner =>
                injection hsource with _ _ hopt
                injection hopt with hinnerEq
                subst hinnerEq
                exact .deadShrBorrowSkip rfl hinner
        | bot hτ hcompat =>
            exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner hsubSelf
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case mutLoan =>
        intro Λ v v' ℓ α₀ α β τ_f τs τs' hv hv' hα hprefix
          hseq Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype D Δ Γ Λ
            (.mutLoan ℓ α₀ α τ_f τs)
            (.mutLoan ℓ α₀ β τ_f τs') :=
          .mutLoan rfl rfl hα hprefix hseq
        cases hshared with
        | var hv hτ hcontains => cases hv
        | mutLoan hsource hge hmem hview =>
            injection hsource
            subst_vars
            obtain ⟨suffix, rfl⟩ := hprefix
            exact .mutLoan rfl hge
              (by
                simp only [List.mem_cons, List.mem_append] at hmem ⊢
                rcases hmem with hmem | hmem
                · exact Or.inl hmem
                · exact Or.inr (Or.inl hmem))
              hview
        | bot hτ hcompat =>
            exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner hsubSelf
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case virtualMutLoan =>
        intro Λ v v' v_inner v'_inner α₀ α β τ_f τ_v τs τs'
          hv hv' hα hprefix hsubInner hseq hto hbase hforget ih _
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        cases hshared with
        | var hv hτ hcontains => cases hv
        | virtualMutLoan hsource hge hmem hview =>
            injection hsource
            subst_vars
            obtain ⟨suffix, rfl⟩ := hprefix
            exact .virtualMutLoan rfl hge
              (by
                simp only [List.mem_cons, List.mem_append] at hmem ⊢
                rcases hmem with hmem | hmem
                · exact Or.inl hmem
                · exact Or.inr (Or.inl hmem))
              hview
        | virtualMutLoanSkip hsource hinner =>
            injection hsource
            subst_vars
            exact .virtualMutLoanSkip rfl
              (ih Γ' τ hsize hΓΓ' hWfΓ' hwf.1 hinner)
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype_of_le hD hΓwf
                (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                  hto hbase hforget) hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner
                (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                  hto hbase hforget)
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner
                (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                  hto hbase hforget)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf
                (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                  hto hbase hforget) hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf
                (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                  hto hbase hforget) hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case fakeMutLoan =>
        intro Λ v v' v_inner v'_inner α β hv hv' hα hsubInner ih
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        cases hshared with
        | var hv hτ hcontains => cases hv
        | fakeMutLoan hsource hτ hge hinner =>
            injection hsource
            subst_vars
            exact .mutLoanRight rfl (.fakeMutLoanSkip rfl
              (ih (Γ'.kill _) _ (by
                simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                omega)
                (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
                (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
                hwf
                (hinner.mono (BC.Ctx.Le.kill_self Γ' _))))
        | fakeMutLoanSkip hsource hinner =>
            injection hsource
            subst_vars
            exact .fakeMutLoanSkip rfl
              (ih Γ' τ hsize hΓΓ' hWfΓ' hwf hinner)
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype_of_le hD hΓwf (.fakeMutLoan rfl rfl hα hsubInner) hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner
              (.fakeMutLoan rfl rfl hα hsubInner)
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner
              (.fakeMutLoan rfl rfl hα hsubInner)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf (.fakeMutLoan rfl rfl hα hsubInner) hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf (.fakeMutLoan rfl rfl hα hsubInner) hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case virtualMutLoanDeadLeft =>
        intro Λ v v' v_inner α₀ α τ_f τs vl
          hv hdead hlen hfirst hlast hsubs htos ih
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        have hsubSelf : Subtype D Δ Γ Λ
            (.virtualMutLoan α₀ α v_inner τ_f τs) v' :=
          .virtualMutLoanDeadLeft vl rfl hdead
            hlen hfirst hlast hsubs htos
        have hwfs : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
            Value.WellFormed D Δ Γwf
              (vl.get ⟨i, by rw [hlen]; omega⟩) := by
          intro i hi
          induction i with
          | zero =>
              simpa [hfirst] using hwf.1
          | succ i ihIndex =>
              exact Value.WellFormed.subtype_of_le hD hΓwf
                (ihIndex (Nat.le_of_succ_le hi))
                (hsubs i (Nat.lt_of_succ_le hi))
        cases hshared with
        | var hv hτ hcontains => cases hv
        | virtualMutLoan hsource hge hmem hview =>
            injection hsource with heqα₀ heqα heqv heqτ heqτs
            cases heqα₀
            cases heqα
            cases heqv
            cases heqτ
            cases heqτs
            have hsharedMid := SharedSubtypeVT.chain_from_stored_view hD
              hlen hfirst hlast hsubs htos
              (fun i hi _ hsharedi =>
                ih i hi Γ' τ hsize hΓΓ' hWfΓ'
                  (hwfs i (Nat.le_of_lt hi)) hsharedi)
              hΓwf hwf.1 hmem
              (fun hwfa htoa => by
                have hexact := hwfa.shared_toBC hD
                rw [htoa.toBC_eq] at hexact
                exact SharedSubtypeVT.trans hD hwfa
                  (.mutLoanRight rfl
                    (hexact.mono (BC.Ctx.Le.trans hWfΓ'
                      (BC.Ctx.Le.kill_self Γ' _))))
                  hview)
            exact hsharedMid
        | virtualMutLoanSkip hsource hinner =>
            injection hsource with heqα₀ heqα heqv heqτ heqτs
            cases heqv
            have hsharedChain : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
                SharedSubtypeVT D Δ Γ'
                  (vl.get ⟨i, by rw [hlen]; omega⟩) τ := by
              intro i hi
              induction i with
              | zero =>
                  simpa [hfirst] using hinner
              | succ i ihIndex =>
                  exact ih i (Nat.lt_of_succ_le hi)
                    Γ' τ hsize hΓΓ' hWfΓ'
                    (hwfs i (Nat.le_of_succ_le hi))
                    (ihIndex (Nat.le_of_succ_le hi))
            have hfinal :=
              hsharedChain (τ_f :: τs).length (Nat.le_refl _)
            simpa only [List.get_eq_getElem, hlast] using hfinal
        | bot hτ hcompat =>
            exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner hsubSelf
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case fakeMutLoanDeadLeft =>
        intro Λ v v' v_inner α hv hdead hsubInner ih
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        cases hshared with
        | var hv hτ hcontains => cases hv
        | fakeMutLoan hsource hτ hge hinner =>
            injection hsource
            subst_vars
            exact .mutLoanRight rfl
              (ih (Γ'.kill _) _ (by
                simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
                omega)
                (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
                (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
                hwf
                (hinner.mono (BC.Ctx.Le.kill_self Γ' _)))
        | fakeMutLoanSkip hsource hinner =>
            injection hsource
            subst_vars
            exact ih Γ' τ hsize hΓΓ' hWfΓ' hwf hinner
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype_of_le hD hΓwf
                (.fakeMutLoanDeadLeft rfl hdead hsubInner) hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner
                (.fakeMutLoanDeadLeft rfl hdead hsubInner)
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner
                (.fakeMutLoanDeadLeft rfl hdead hsubInner)
        | mutBorrowDeadRight hτ hdeadTarget hcompat =>
            exact .mutBorrowDeadRight hτ hdeadTarget
              (hcompat.subtype_of_le hD hΓwf
                (.fakeMutLoanDeadLeft rfl hdead hsubInner) hwf)
        | shrBorrowDeadRight hτ hdeadTarget hcompat =>
            exact .shrBorrowDeadRight hτ hdeadTarget
              (hcompat.subtype_of_le hD hΓwf
                (.fakeMutLoanDeadLeft rfl hdead hsubInner) hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case shrLoan =>
        intro Λ v v' v_inner v'_inner ℓ α β hv hv' hα hsubInner ih
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        cases hshared with
        | var hv hτ hcontains => cases hv
        | shrLoan hsource hτ hinner =>
            injection hsource
            subst_vars
            exact .shrLoan rfl rfl
              (ih Γ' _ (by
                simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                omega) hΓΓ' hWfΓ' hwf hinner)
        | shrLoanLeft hsource hinner =>
            injection hsource
            subst_vars
            exact .shrLoanLeft rfl
              (ih Γ' τ hsize hΓΓ' hWfΓ' hwf hinner)
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype_of_le hD hΓwf (.shrLoan rfl rfl hα hsubInner) hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner
              (.shrLoan rfl rfl hα hsubInner)
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner
              (.shrLoan rfl rfl hα hsubInner)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf (.shrLoan rfl rfl hα hsubInner) hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf (.shrLoan rfl rfl hα hsubInner) hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case shrLoanDeadLeft =>
        intro Λ v v' v_inner ℓ α hv hdead hsubInner ih
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        cases hshared with
        | var hv hτ hcontains => cases hv
        | shrLoan hsource hτ hinner =>
            injection hsource
            subst_vars
            exact .shrLoanRight rfl
              (ih Γ' _ (by
                simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
                omega) hΓΓ' hWfΓ' hwf hinner)
        | shrLoanLeft hsource hinner =>
            injection hsource
            subst_vars
            exact ih Γ' τ hsize hΓΓ' hWfΓ' hwf hinner
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype_of_le hD hΓwf
                (.shrLoanDeadLeft rfl hdead hsubInner) hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner
                (.shrLoanDeadLeft rfl hdead hsubInner)
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner
                (.shrLoanDeadLeft rfl hdead hsubInner)
        | mutBorrowDeadRight hτ hdeadTarget hcompat =>
            exact .mutBorrowDeadRight hτ hdeadTarget
              (hcompat.subtype_of_le hD hΓwf
                (.shrLoanDeadLeft rfl hdead hsubInner) hwf)
        | shrBorrowDeadRight hτ hdeadTarget hcompat =>
            exact .shrBorrowDeadRight hτ hdeadTarget
              (hcompat.subtype_of_le hD hΓwf
                (.shrLoanDeadLeft rfl hdead hsubInner) hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case box =>
        intro Λ v v' v_inner v'_inner hv hv' hsubInner ih
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        cases hshared with
        | var hv hτ hcontains => cases hv
        | box hsource hτ hinner =>
            injection hsource
            subst_vars
            refine .box rfl rfl ?_
            exact ih Γ' _ (by
              simp only [BC.Value.box.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ' hwf hinner
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype_of_le hD hΓwf (.box rfl rfl hsubInner) hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner
              (.box rfl rfl hsubInner)
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner
                (.box rfl rfl hsubInner)
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf (.box rfl rfl hsubInner) hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf (.box rfl rfl hsubInner) hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case tuple =>
        intro Λ v v' vs vs' hv hv' hlen hsubs
          ih Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        have hsubTuple : Subtype D Δ Γ Λ (.tuple vs) (.tuple vs') :=
          .tuple rfl rfl hlen hsubs
        cases hshared with
        | var hv hτ hcontains => cases hv
        | tuple hsource hτ hlenShared hshareds =>
            injection hsource
            subst_vars
            rename_i sourceVs τs
            refine .tuple rfl rfl (hlen.symm.trans hlenShared)
              (fun i hi => ?_)
            have hiSource : i < sourceVs.length := by omega
            exact ih i hiSource Γ' _ (by
              have hcomponent :=
                BC.Value.getElem_size_lt τs i (by omega)
              omega) hΓΓ'
                hWfΓ'
                (Values.WellFormed.get hwf i hiSource)
                (hshareds i hiSource)
        | bot hτ hcompat =>
            exact .bot hτ
              (hcompat.subtype_of_le hD hΓwf hsubTuple hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner
              hsubTuple
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner
              hsubTuple
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf hsubTuple hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf hsubTuple hwf)
        | lit hv _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case bot =>
        intro Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
          hforget hcompat ih _ Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        exact .botEnter rfl
          (ih Γ' τ hsize hΓΓ' hWfΓ' hwf hshared)
      case botBotEmpty =>
        intro Λ v v' τ₀ τ₁ hv hv' hcompat
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype D Δ Γ Λ
            (.bot none τ₀) (.bot none τ₁) :=
          .botBotEmpty rfl rfl hcompat
        cases hshared with
        | var hv hτ hcontains => cases hv
        | botBot hsource hτ hview =>
            injection hsource
            subst_vars
            exact .botBot rfl rfl
              (BC.Compat.trans (BC.Compat.symm hcompat) hview)
        | bot hτ hview =>
            exact .bot hτ (hview.subtype_of_le hD hΓwf hsubSelf hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner hsubSelf
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hview =>
            exact .mutBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
        | shrBorrowDeadRight hτ hdead hview =>
            exact .shrBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
        | botEnter hsource _ => simp at hsource
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case botBotValue =>
        intro Λ v v' v_inner w_inner τ₀ τ₁ hv hv' hcompat
          hsubInner hforget hinnerCompat ih _
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        have hsubSelf : Subtype D Δ Γ Λ
            (.bot (some v_inner) τ₀) (.bot (some w_inner) τ₁) :=
          .botBotValue rfl rfl hcompat hsubInner hforget hinnerCompat
        cases hshared with
        | var hv hτ hcontains => cases hv
        | botBot hsource hτ hview =>
            injection hsource
            subst_vars
            exact .botBot rfl rfl
              (BC.Compat.trans (BC.Compat.symm hcompat) hview)
        | botEnter hsource hinner =>
            injection hsource with heqv heqτ
            injection heqv
            subst_vars
            exact .botEnter rfl
              (ih Γ' τ hsize hΓΓ' hWfΓ' hwf.2.2.1 hinner)
        | bot hτ hview =>
            exact .bot hτ (hview.subtype_of_le hD hΓwf hsubSelf hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner hsubSelf
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner hsubSelf
        | mutBorrowDeadRight hτ hdead hview =>
            exact .mutBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
        | shrBorrowDeadRight hτ hdead hview =>
            exact .shrBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
        | adt hv _ _ => simp at hv
        | cons hv _ _ _ _ => simp at hv
      case mutBorrowDeadRight =>
        intro Λ v v' α τ_p τ_c hv' hdead
          hforget hpc hcompat _
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        exact .deadMutBorrowSkip hv'
          hshared
      case shrBorrowDeadRight =>
        intro Λ v v' α τ_b hv' hdead
          hforget hcompat _
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        exact .deadShrBorrowSkip hv'
          hshared
      case virtualMutLoanRight =>
        intro Λ v v' v_inner v'_inner α τ_f τ_v τs hv hv'
          hlive hsubInner hforget hto hbase hseq ih _
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        exact .virtualMutLoanSkip rfl
          (ih Γ' τ hsize hΓΓ' hWfΓ' hwf hshared)
      case fakeMutLoanRight =>
        intro Λ v v' v_inner v'_inner α hv hv' hsubInner ih
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        exact .fakeMutLoanSkip rfl
          (ih Γ' τ hsize hΓΓ' hWfΓ' hwf hshared)
      case shrLoanRight =>
        intro Λ v v' v_inner v'_inner ℓ α hv hv' hfresh
          _hvalueFresh hsubInner ih Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        exact .shrLoanLeft rfl
          (ih Γ' τ hsize hΓΓ' hWfΓ' hwf hshared)
      case adt =>
        intro Λ v v' T n? cons cons' αs τs βs βs' τs' τs'' vs vs'
          hv hv' hbcsub hlen hfieldsub hfieldTypes hconsSome ih
          Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
        subst v
        subst v'
        have hsubAdt :
            Subtype D Δ Γ Λ
              (.adt T n? cons αs τs βs τs' vs)
              (.adt T n? cons' αs τs βs' τs'' vs') :=
          .adt rfl rfl hbcsub hlen hfieldsub hfieldTypes hconsSome
        cases hshared with
        | var hv hτ hcontains => cases hv
        | adt hsource hτ hbcshared =>
            -- `SharedSubtype-Adt` only constrains the *current* view arguments
            -- `ᾱ?, τ̄`, which `Subtype-Adt` leaves untouched.
            injection hsource
            subst_vars
            exact .adt rfl rfl hbcshared
        | cons hsource hτ hbcshared hlenμ hfieldsv =>
            injection hsource
            subst_vars
            rename_i sourceVs μs
            refine .cons rfl rfl hbcshared (hlen.symm.trans hlenμ)
              (fun k hk => ?_)
            have hkSource : k < sourceVs.length := by omega
            exact ih k hkSource Γ' _ (by
              have hcomponent :=
                BC.Values.getElem_sizeOf_lt μs k (by omega)
              simp only [BC.Value.cons.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ'
              (Values.WellFormed.get hwf.2.1 k hkSource)
              (hfieldsv k hkSource)
        | bot hτ hcompat =>
            exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubAdt hwf)
        | mutLoanRight hτ hinner =>
            refine .mutLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (ctxLe_trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              hΓwf
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf hinner hsubAdt
        | shrLoanRight hτ hinner =>
            refine .shrLoanRight hτ ?_
            exact ihFuel (by
              rw [hτ] at hsize
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hΓwf hWfΓ' hwf hinner hsubAdt
        | mutBorrowDeadRight hτ hdead hcompat =>
            exact .mutBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf hsubAdt hwf)
        | shrBorrowDeadRight hτ hdead hcompat =>
            exact .shrBorrowDeadRight hτ hdead
              (hcompat.subtype_of_le hD hΓwf hsubAdt hwf)
        | lit hv _ => simp at hv
        | tuple hv _ _ _ => simp at hv
        | mutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrow hv _ _ _ _ => simp at hv
        | deadMutBorrowSkip hv _ => simp at hv
        | shrBorrow hv _ _ _ => simp at hv
        | deadShrBorrow hv _ _ _ => simp at hv
        | deadShrBorrowSkip hv _ => simp at hv
        | mutLoan hv _ _ _ => simp at hv
        | virtualMutLoan hv _ _ _ => simp at hv
        | fakeMutLoan hv _ _ _ => simp at hv
        | virtualMutLoanSkip hv _ => simp at hv
        | fakeMutLoanSkip hv _ => simp at hv
        | shrLoan hv _ _ => simp at hv
        | box hv _ _ => simp at hv
        | botBot hv _ _ => simp at hv
        | botEnter hv _ => simp at hv
        | shrLoanLeft hv _ => simp at hv
      case lit => intros; trivial
      case var => intros; trivial
      case tuple => intros; trivial
      case mutBorrow => intros; trivial
      case mutBorrowEndable => intros; trivial
      case deadMutBorrow => intros; trivial
      case mutLoan => intros; trivial
      case virtualMutLoan => intros; trivial
      case fakeMutLoan => intros; trivial
      case shrLoan => intros; trivial
      case shrBorrow => intros; trivial
      case deadShrBorrow => intros; trivial
      case box => intros; trivial
      case bot => intros; trivial
      case adt => intros; trivial
  exact key (sizeOf τ + 1) (by omega)
    hΓΓ' hΓwf hWfΓ' hwf hshared hsub

/-- Ordinary LLBCα subtyping preserves every shared view of a well-formed value.

This is one of the the key theorems to prove that ending a (virtual) mutable loan is sound:
when doing so we have to make sure the shared views over the mutable loan are preserved.
The idea (and it is actually used in the proof of the theorem itself) is that when ending
the (virtual) mutable loan, we can update the hidden/given back value through subtyping
by making it go through the chain of future views stored in the loan. As subtyping preserves
shared views, we know that the final value we derive will respect all the intermediate shared
views we saved in the snapshot. -/
theorem SharedSubtypeVT.subtype {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
    {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ)
    (hshared : SharedSubtypeVT D Δ Γ v τ)
    (hsub : Subtype D Δ Γ Λ v v') :
    SharedSubtypeVT D Δ Γ v' τ :=
  SharedSubtypeVT.subtype_structural hD
    (ctxLe_refl Γ) (ctxLe_refl Γ) (ctxLe_refl Γ)
    hwf hshared hsub

theorem SharedSubtypeVT.subtype_of_le {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx}
    {Λ : Finset LoanId} {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : v.WellFormed D Δ Γwf)
    (hshared : SharedSubtypeVT D Δ Γ' v τ)
    (hsub : Subtype D Δ Γ Λ v v') :
    SharedSubtypeVT D Δ Γ' v' τ :=
  SharedSubtypeVT.subtype_structural hD
    hΓΓ' hΓwf hWfΓ' hwf hshared hsub
end BorrowCheck.LLBCA
