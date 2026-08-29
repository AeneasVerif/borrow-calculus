/-
  BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype — LLBCα well-formedness is
  preserved by LLBCα subtyping.

  `Value.WellFormed.subtype_of_le` transports `Value.WellFormed` along a
  `Subtype` step together with a lifetime-context weakening `BC.Ctx.Le`, and
  `Value.WellFormed.subtype` is its ambient-context specialisation. This is a
  statement about well-formedness only; the shared-view preservation theorems
  that also travel along `Subtype` live in
  `Typing/SharedViewPreservation.lean`, which imports this module.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem BC.Ctx.Le.trans {Γ Γ' Γ'' : LftCtx}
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
        obtain ⟨τ_v, htoV, hsubV⟩ := hwf.2.2.1
        exact ⟨BC.Compat.trans (hpromise.toCompat hD hwfP')
            (BC.Compat.trans hwf.1
              (hcurrent.toCompat hD hwf.2.2.2.2.2.2)),
          BC.LftDead.leDead hwf.2.1 (hΓΓ'.lftLe hα),
          ⟨τ_v, htoV, hsubV.trans hbc⟩,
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
    intro Λ v v' vis vis' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe hα),
      fun hvis => hΓΓ'.lftDead (hdead hvis),
      hseq.mono hΓΓ', hwf.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.1⟩
  case cyclicMutLoan =>
    /- Subtype-CyclicMutableLoan mirrors Subtype-MutableLoan, minus the initial
       lifetime: a cyclic loan has none, so there is no `LftLe` conjunct to
       transport. -/
    intro Λ v v' vis vis' ℓ α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead hwf
    subst v
    subst v'
    exact ⟨fun hvis => hΓΓ'.lftDead (hdead hvis),
      hseq.mono hΓΓ', hwf.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.1⟩
  case cyclicMutBorrow =>
    /- Subtype-CyclicMutableBorrow mirrors Subtype-DeadMutableBorrow: the
       promise moves contravariantly, the current type covariantly, and the
       retained value is left fixed, so `v_c ≤ τ_c ≤ τ'_c` survives. -/
    intro Λ v v' ℓ α β τ_p τ_c τ'_p τ'_c v_c
      hv hv' hα hpromise hcurrent hwf
    subst v
    subst v'
    have hwfInner : v_c.WellFormed D Δ Γ' := hwf.2.2.2.1
    have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
      (BC.Subtype.wellFormed_compat hD hpromise).1.mpr hwf.2.2.2.2.1
    have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
      (BC.Subtype.wellFormed_compat hD hcurrent).1.mp hwf.2.2.2.2.2
    obtain ⟨τ_v, htoV, hsubV⟩ := hwf.2.2.1
    exact ⟨BC.Compat.trans (hpromise.toCompat hD hwfP')
        (BC.Compat.trans hwf.1
          (hcurrent.toCompat hD hwf.2.2.2.2.2)),
      BC.LftDead.leDead hwf.2.1 (hΓΓ'.lftLe hα),
      ⟨τ_v, htoV, hsubV.trans (hcurrent.mono hΓΓ')⟩,
      hwfInner, hwfP', hwfC'⟩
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
    have hforget' : Forgettable D Δ Γ' false v := hforget.mono hΓΓ'
    obtain ⟨τ_v, htoV, hcompatV⟩ := hcompat
    /- The premise only gives compatibility, but BC's own
       `Subtype-MutableBorrow-Dead-Right` turns it into subtyping: the borrow's
       lifetime is dead and the value is forgettable, which is exactly what that
       rule asks for. -/
    have htype : HasType D Δ Γ' v (.mutBorrow α τ_p τ_c) :=
      ⟨τ_v, htoV, .mutBorrowDeadRight rfl (hΓΓ'.lftDead hdead)
        (htoV.toBC_eq ▸ hforget'.toBC) hpc hcompatV⟩
    exact ⟨hpc, hΓΓ'.lftDead hdead, htype,
      hforget', hwf,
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
    intro Λ v v' T n? cons cons' αs αs' τs τs' vs vs'
      hv hv' hbcsub hlen hfieldsub hfieldTypes hconsSome ih hwf
    subst v
    subst v'
    obtain ⟨⟨hlookup', hlenα, hlenτ, n, hn, hnlt, hctor⟩, hvsWf, hwfBCadt⟩ := hwf
    -- the target arity is recovered from `hbcsub`: transitivity is a derived
    -- theorem, not a constructor, so only `Subtype-Refl` and `Subtype-Adt` can
    -- conclude an ADT-to-ADT step and both preserve the argument lengths
    obtain ⟨_, hlenαα', hlenτττ'⟩ := BC.Subtype.adt_arity hbcsub
    -- the type arguments also have the same shapes, since subtyping implies
    -- compatibility
    have hwfAdt' : BC.Value.WellFormed D Δ.toBC (BC.Value.adt T αs' τs') :=
      (BC.Subtype.wellFormed_compat hD hbcsub).1.mp hwfBCadt
    have hshapes : τs.map BC.Value.shape = τs'.map BC.Value.shape := by
      have hc := (hbcsub.toCompat hD hwfBCadt).toShape
      simp only [BC.Value.shape, BC.Shape.adt.injEq] at hc
      exact hc.2
    have hvs'Wf : Values.WellFormed D Δ Γ' vs' :=
      Values.WellFormed.of_get (fun k hk =>
        ih k (by omega) (Values.WellFormed.get hvsWf k (by omega)))
    simp only [Value.WellFormed]
    refine ⟨⟨hlookup', hlenαα'.symm.trans hlenα,
      hlenτττ'.symm.trans hlenτ, ?_⟩,
      hvs'Wf, hwfAdt'⟩
    refine ⟨n, hn, hnlt, fun τf' hτf' => ?_⟩
    -- the declared field types at the source arguments have the same shapes
    -- as those at the target arguments
    set τf := (D.lookup T).fieldTypes n αs τs with hτfDef
    have hshapesf :=
      BC.TypeDecl.fieldTypes_shape (T_d := D.lookup T) (n := n)
        (αs := αs) hshapes hτf'
    obtain ⟨hlenvs, hcompat, _⟩ := hctor τf hτfDef.symm
    have hlenf : τf.length = τf'.length :=
      BC.Values.shape_map_length hshapesf
    refine ⟨by omega, fun k hk hk' => ?_, fun hconsFalse k hk hk' => ?_⟩
    · -- `CompatType` only constrains shapes, and both steps preserve them
      have hkSource : k < vs.length := by omega
      have hkf : k < τf.length := by omega
      have hcompatSource : CompatType D vs[k] τf[k] :=
        hcompat k hkSource hkf
      have hwfSource := Values.WellFormed.get hvsWf k hkSource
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
        (hfieldTypes n hconsFalse hn).2 τf' hτf' k hk hk'
      exact ⟨μ, hto, hsub.mono hΓΓ'⟩
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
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
  Value.WellFormed.subtype_of_le hD (BC.Ctx.Le.refl Γ) hwf hsub

end BorrowCheck.LLBCA

end
