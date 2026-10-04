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
  ⟨fun c hc => hΓ'Γ''.lftLe (hΓΓ'.1 c hc),
    fun x hdead => hΓ'Γ''.lftDead (hΓΓ'.2 x hdead)⟩
private theorem Values.WellFormed.of_get {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts} {Α : BC.LftSet}
    {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ S Α allowDead) :
    Values.WellFormed D Δ Γ S Α vs allowDead := by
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

/-- **LLBCα subtyping preserves well-formedness, in the permissive mode.**

    The conclusion is pinned at `allowDead = true` and cannot be stated at the
    default mode: `Subtype-SharedLoan` may hide a shared loan justified by
    `LftDead Γ β` alone, and `Subtype-SharedLoan-Dead-Left` drops a *visible*
    enclosing shared loan of a dead lifetime, moving the payload from
    `insert α Α` back to `Α`. Both steps destroy an `∃ γ ∈ Α` justification and
    replace it by deadness, which is exactly what `allowDead = false` forbids.
    The hypothesis is left generic in the mode, since the permissive mode is
    implied by either (`Value.WellFormed.to_allowDead`). -/
theorem Value.WellFormed.subtype_of_le {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' : LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hwf : v.WellFormed D Δ Γ' S Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ S v v') :
    v'.WellFormed D Δ Γ' S Α true := by
  have hwf : v.WellFormed D Δ Γ' S Α true := hwf.to_allowDead
  revert hwf
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Α _ S₀ v v' _ =>
      v.WellFormed D Δ Γ' S₀ Α true → v'.WellFormed D Δ Γ' S₀ Α true)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Α Λ S₀ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hwf
    exact ih₁₂ (ih₀₁ hwf)
  case literalValue | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    trivial
  case ifThenElse =>
    intro Α Λ S₀ source target v v' s b τ τ' hv hv' hinner ht ih hwf
    subst source; subst target
    have hinnerWf := ih hwf.1
    exact ⟨hinnerWf, (ht.wellFormed_iff hD).mp hwf.2.1,
      (hwf.2.2.subtype hD hinner hwf.1 hinnerWf).compat
        (ht.toCompat hD hwf.2.1)⟩
  case ifThenElseElim =>
    intro Α Λ S₀ source v v' s b τ hv hinner ht ih hwf
    subst source
    exact ih hwf.1
  case ifThenElseKnownElim =>
    intro Α Λ S₀ source v v' s b τ hv _ _ ih hwf
    subst source
    exact ih hwf.1
  case ifThenElseKnownIntro =>
    intro Α Λ S₀ v v' target s b τ' ht _ _ hc hw _ ih hwf
    subst target
    exact ⟨ih hwf, hw, hc⟩
  case mutBorrow =>
    intro Α Λ S₀ v v' ℓ α₀ α β τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hsubInner ih hwf
    subst v
    subst v'
    rcases hwf with ⟨hlft, hcompat, hwfInner, hwfP⟩
    have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
      (BC.Subtype.wellFormed_compat hD hpromise).1.mpr hwfP
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hlft,
      (hcompat.subtype hD hsubInner hwfInner (ih hwfInner)).compat
        (BC.Compat.symm (hpromise.toCompat hD hwfP')),
      ih hwfInner, hwfP'⟩
  case deadMutBorrow =>
    intro Α Λ S₀ v v' α β τ_p τ'_p τ_c τ'_c v_inner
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
        have hbc : BC.Subtype D Δ.toBC Γ' Α
            (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
          .mutBorrow rfl rfl (hΓΓ'.lftLe hα)
            (hpromise.mono hΓΓ') (hcurrent.mono hΓΓ')
        have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
          (BC.Subtype.wellFormed_compat hD hpromise).1.mpr
            hwf.2.2.2.2.2.1
        have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
          (BC.Subtype.wellFormed_compat hD hcurrent).1.mp
            hwf.2.2.2.2.2.2
        have hsubV := hwf.2.2.1
        exact ⟨BC.Compat.trans (hpromise.toCompat hD hwfP')
            (BC.Compat.trans hwf.1
              (hcurrent.toCompat hD hwf.2.2.2.2.2.2)),
          BC.LftDead.leDead hwf.2.1 (hΓΓ'.lftLe hα),
          BC.Subtype.trans hsubV hbc,
          hwf.2.2.2.1, hwf.2.2.2.2.1, hwfP', hwfC'⟩
  case shrBorrow =>
    intro Α Λ S₀ v v' ℓ P α₀ τ₀ α β τ τ'
      hv hv' hα hshared hwf
    subst v
    subst v'
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hα) hwf.1,
      BC.SharedSubtype.trans hD (SymbolFacts.wellFormed_resolve hD S₀ hwf.2.2.1) hwf.2.1
        (ResolvedSharedSubtype.of_sharedSubtype hD S₀ (hshared.mono hΓΓ') hwf.2.2.2),
      hwf.2.2.1,
      (BC.SharedSubtype.wellFormed_compat hD hshared).1.mp hwf.2.2.2⟩
  case deadShrBorrow =>
    intro Α Λ S₀ v v' α β τ τ' v_inner hv hv' hα hshared hwf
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
    intro Α Λ S₀ v v' vis vis' ℓ α₀ α β τ_f τs τs'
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
    intro Α Λ S₀ v v' vis vis' ℓ α β τ_f τs τs'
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
    intro Α Λ S₀ v v' ℓ α β τ_p τ_c τ'_p τ'_c v_c
      hv hv' hα hpromise hcurrent hwf
    subst v
    subst v'
    have hwfInner : v_c.WellFormed D Δ Γ' S₀ ∅ true := hwf.2.2.2.1
    have hwfP' : BC.Value.WellFormed D Δ.toBC τ'_p :=
      (BC.Subtype.wellFormed_compat hD hpromise).1.mpr hwf.2.2.2.2.1
    have hwfC' : BC.Value.WellFormed D Δ.toBC τ'_c :=
      (BC.Subtype.wellFormed_compat hD hcurrent).1.mp hwf.2.2.2.2.2
    have hsubV := hwf.2.2.1
    exact ⟨BC.Compat.trans (hpromise.toCompat hD hwfP')
        (BC.Compat.trans hwf.1
          (hcurrent.toCompat hD hwf.2.2.2.2.2)),
      BC.LftDead.leDead hwf.2.1 (hΓΓ'.lftLe hα),
      BC.Subtype.trans hsubV (hcurrent.mono hΓΓ'),
      hwfInner, hwfP', hwfC'⟩
  case virtualMutLoan =>
    intro Α Λ S₀ v v' v_inner v'_inner α₀ α β τ_f
      τs τs' hv hv' hα hprefix hsubInner hseq hbase
      hforget ih _ hwf
    subst v
    subst v'
    exact ⟨ih hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hα),
      hbase.mono (hΓΓ'.kill (some α₀)),
      hseq.mono hΓΓ', (hforget.mono hΓΓ').change_alpha (fun _ _ => Or.inl rfl),
      hwf.2.2.2.2.2.1,
      subtypeSequence.wellFormed hD hseq hwf.2.2.2.2.2.1⟩
  case fakeMutLoan =>
    intro Α Λ S₀ v v' v_inner v'_inner α β
      hv hv' hα hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case fakeMutLoanDeadLeft =>
    intro Α Λ S₀ v v' v_inner α hv hdead hsubInner ih hwf
    subst v
    exact ih hwf
  case shrLoan =>
    intro Α Λ S₀ v v' v_inner v'_inner vis vis' ℓ α β
      hv hv' hα hhidden hsubInner ih hwf
    subst v
    subst v'
    /- The source's own hiding justification is never needed: the rule states
       its side condition on the target alone, so `hhidden` supplies the
       target's obligation verbatim whenever `vis' = false`. -/
    obtain ⟨-, hwfInner⟩ := hwf
    cases vis with
    | true =>
        cases vis' with
        | true =>
            refine ⟨by simp, ih (hwfInner.relax_alpha (fun γ hγ => ?_))⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact ⟨β, Finset.mem_insert_self _ _, hΓΓ'.lftLe hα⟩
            · exact ⟨γ, Finset.mem_insert_of_mem hγ, BC.LftLe.refl rfl⟩
        | false =>
            refine ⟨fun _ => hiddenJustify rfl
                ((hhidden rfl).imp hΓΓ'.lftDead
                  (fun ⟨γ, hγ, hle⟩ => ⟨γ, hγ, hΓΓ'.lftLe hle⟩)),
              ih (hwfInner.change_alpha (fun γ hγ => ?_))⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · rcases hhidden rfl with hdead | ⟨γ₀, hγ₀, hle₀⟩
              · exact Or.inl (hΓΓ'.lftDead (hdead.leDead hα))
              · exact Or.inr ⟨γ₀, hγ₀, hΓΓ'.lftLe (BC.LftLe.trans hα hle₀)⟩
            · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩
    | false =>
        cases vis' with
        | true =>
            exact ⟨by simp,
              ih (hwfInner.mono_alpha (Finset.subset_insert _ _))⟩
        | false =>
            exact ⟨fun _ => hiddenJustify rfl
                ((hhidden rfl).imp hΓΓ'.lftDead
                  (fun ⟨γ, hγ, hle⟩ => ⟨γ, hγ, hΓΓ'.lftLe hle⟩)),
              ih hwfInner⟩
  case shrLoanDeadLeft =>
    intro Α Λ S₀ v v' v_inner vis ℓ α hv hdead hsubInner ih hwf
    subst v
    refine ih ?_
    obtain ⟨-, hwfInner⟩ := hwf
    cases vis with
    | false => exact hwfInner
    | true =>
        refine hwfInner.change_alpha (fun γ hγ => ?_)
        rcases Finset.mem_insert.mp hγ with rfl | hγ
        · exact Or.inl (hΓΓ'.lftDead hdead)
        · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩
  case box =>
    intro Α Λ S₀ v v' v_inner v'_inner hv hv' hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case tuple =>
    intro Α Λ S₀ v v' vs vs' hv hv' hlen hsubs ih hwf
    subst v
    subst v'
    exact Values.WellFormed.of_get (fun i hi =>
      ih i (by grind) (Values.WellFormed.get hwf i (by grind)))
  case bot =>
    intro Α Λ S₀ v v' v_inner v'_inner τ_b hv hv' hsubInner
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
    intro Α Λ S₀ v v' v_inner w_inner τ τ' hv hv' hcompat hsubInner
      hforget hinnerCompat ih _ hwf
    subst v
    subst v'
    exact ⟨hforget.mono hΓΓ', hinnerCompat, ih hwf.2.2.1,
      (BC.Compat.wellFormed_iff hD hcompat).mp hwf.2.2.2⟩
  case mutBorrowDeadRight =>
    intro Α Λ S₀ v v' α τ_p τ_c hv' hdead
      hforget hpc hcompat _ hwf
    subst v'
    have hwfB : BC.Value.WellFormed D Δ.toBC (BC.Value.mutBorrow α τ_p τ_c) :=
      CompatType.wellFormed_target hD hwf hcompat
    have hforget' : Forgettable D Δ Γ' Α false v := hforget.mono hΓΓ'
    /- The premise only gives compatibility, but BC's own
       `Subtype-MutableBorrow-Dead-Right` turns it into subtyping: the borrow's
       lifetime is dead and the value is forgettable, which is exactly what that
       rule asks for. -/
    have htype : HasType D Δ Γ' Α v (.mutBorrow α τ_p τ_c) :=
      BC.Subtype.mutBorrowDeadRight rfl (hΓΓ'.lftDead hdead)
        (hforget'.toBC hwf) hpc hcompat
    exact ⟨hpc, hΓΓ'.lftDead hdead, htype,
      hforget', hwf,
      (BC.Value.WellFormed.mutBorrow_iff.mp hwfB).2.1,
      (BC.Value.WellFormed.mutBorrow_iff.mp hwfB).2.2⟩
  case shrBorrowDeadRight =>
    intro Α Λ S₀ v v' α τ hv' hdead
      hforget hcompat _ hwf
    subst v'
    exact ⟨hΓΓ'.lftDead hdead, hcompat,
      hforget.mono hΓΓ', hwf,
      BC.Value.WellFormed.shrBorrow_iff.mp
        (CompatType.wellFormed_target hD hwf hcompat)⟩
  case virtualMutLoanRight =>
    intro Α Λ S₀ v v' v_inner v'_inner α τ_f τs
      hv hv' hlive hsubInner hforget hbase hseq ih _ hwf
    subst v
    subst v'
    have hwfF : BC.Value.WellFormed D Δ.toBC τ_f :=
      (BC.Subtype.wellFormed_compat hD hbase).1.mp
        (ih hwf).toBC
    exact ⟨ih hwf, BC.LftLe.refl rfl,
      hbase.mono (hΓΓ'.kill (some α)),
      hseq.mono hΓΓ', (hforget.mono hΓΓ').change_alpha (fun _ _ => Or.inl rfl),
      hwfF,
      subtypeSequence.wellFormed hD hseq hwfF⟩
  case fakeMutLoanRight =>
    intro Α Λ S₀ v v' v_inner v'_inner α hv hv' hsubInner ih hwf
    subst v
    subst v'
    exact ih hwf
  case shrLoanRight =>
    intro Α Λ S₀ v v' v_inner v'_inner vis ℓ α hv hv' hfresh
      _hvalueFresh hhidden hsubInner ih hwf
    subst v
    subst v'
    refine ⟨fun hvis => ?_, ih ?_⟩
    · obtain ⟨β, hβ, hle⟩ := hhidden hvis
      exact hiddenJustify rfl (Or.inr ⟨β, hβ, hΓΓ'.lftLe hle⟩)
    · cases vis with
      | false => exact hwf
      | true => exact hwf.mono_alpha (Finset.subset_insert _ _)
  case virtualMutLoanDeadLeft =>
    intro Α Λ S₀ v v' v_inner α₀ α τ_f τ_seq vl
      hv hdead hlen hfirst hlast hsubs htos ih hwf
    subst v
    have hchain : ∀ i, (hi : i ≤ (τ_f :: τ_seq).length) →
        (vl.get ⟨i, by rw [hlen]; omega⟩).WellFormed D Δ Γ' S₀ Α true := by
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
    intro Α Λ S₀ v v' T n cons cons' αs αs' τs τs' vs vs'
      hv hv' hshape hshape' hlenττ' hcompatτ hbcsub hlen hfieldsub hfieldTypes ih hwf
    subst v
    subst v'
    obtain ⟨⟨T_d, hd, _, hlenα, hlenτ, hnlt, hctor⟩, hvsWf, hargs⟩ := hwf
    have hlenα' : ∀ lfts, αs' = some lfts → lfts.length = T_d.lifetimes.length := by
      intro lfts he
      have hc : cons' = false := by
        cases cons' with
        | false => rfl
        | true => simp [he] at hshape'
      obtain ⟨Td, lfts', he', hd', hl, _⟩ := hfieldTypes hc
      obtain rfl := hd.unique hd'
      have hh : lfts = lfts' := Option.some.inj (he.symm.trans he')
      simpa only [hh] using hl
    have hargs' : ∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ := by
      intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact (BC.Compat.wellFormed_iff hD (hcompatτ j (by omega))).mp
        (hargs _ (List.getElem_mem (by omega)))
    have hwfAdt' : BC.Value.WellFormed D Δ.toBC
        (.adt T (αs'.getD (List.replicate T_d.lifetimes.length none)) τs') := by
      refine BC.Value.WellFormed.adt_iff.mpr
        ⟨⟨T_d, hd, ?_, hlenτ.symm.trans hlenττ'⟩, hargs'⟩
      cases αs' with
      | none => simp
      | some lfts => exact (hlenα' lfts rfl).symm
    have hshapes : τs.map BC.Value.shape = τs'.map BC.Value.shape := by
      apply List.ext_getElem
      · simpa only [List.length_map] using hlenττ'
      · intro j hj hj'
        simpa only [List.getElem_map] using (hcompatτ j (by simpa using hj)).toShape
    have hvs'Wf : Values.WellFormed D Δ Γ' S₀ Α vs' true :=
      Values.WellFormed.of_get (fun k hk =>
        ih k (by omega) (Values.WellFormed.get hvsWf k (by omega)))
    simp only [Value.WellFormed]
    refine ⟨⟨T_d, hd, hshape', hlenα',
      hlenττ'.symm.trans hlenτ, ?_⟩,
      hvs'Wf, hargs'⟩
    refine ⟨hnlt, fun τf' hτf' => ?_⟩
    -- the declared field types at the source arguments have the same shapes
    -- as those at the target arguments
    set τf := T_d.fieldTypes n (αs.getD (List.replicate T_d.lifetimes.length none)) τs with hτfDef
    have hshapesf :=
      BC.TypeDecl.fieldTypes_shape (T_d := T_d) (n := n)
        (αs := αs.getD (List.replicate T_d.lifetimes.length none)) hshapes hτf'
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
      have hwfτf' : ∀ k (hk : k < τf'.length),
          BC.Value.WellFormed D Δ.toBC τf'[k] := by
        subst hτf'
        exact BC.TypeDecl.fieldTypes_wellFormed hD hd hwfAdt' (n := n)
      exact hcompatTarget.compat
        (BC.Compat.ofShape
          (CompatType.wellFormed_target hD hwfSource hcompatSource)
          (hwfτf' k hk')
          (BC.Values.shape_map_getElem hshapesf k hkf hk'))
    · obtain ⟨T_d', lfts, he, hd', _, _, hhas⟩ := hfieldTypes hconsFalse
      obtain rfl := hd.unique hd'
      subst αs'
      simp only [Option.getD_some] at hτf'
      exact BC.Subtype.mono hΓΓ' (hhas τf' hτf' k hk hk')
  case lit => intros; trivial
  case resLoan =>
    intro Α Λ S₀ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hs hd hf ht hvis ih ihf hwf
    subst v; subst v'
    have hstep : Subtype D Δ Γ Α Λ S₀
        (.resLoan res ℓ α₀ α p c vis β₀ β f ts)
        (.resLoan res' ℓ α₀ α' p' c' vis' β₀ β' f ts') :=
      .resLoan rfl rfl ha hb hp hi hpre hs hd hf ht hvis
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe ha) hwf.1,
      BC.LftLe.trans hwf.2.1 (hΓΓ'.lftLe hb), hwf.2.2.1,
      ih hwf.2.2.2.1, hstatic.2.1, hstatic.2.2.1, hs.mono hΓΓ',
      fun hv => ⟨hΓΓ'.lftDead (hd hv), (ht hv).mono hΓΓ', (hf hv).mono hΓΓ'⟩,
      fun hv => hΓΓ'.lftDead (hvis hv),
      hstatic.2.2.2.1, hstatic.2.2.2.2.1, fun τ hτ => (hstatic.2.2.2.2.2 τ hτ).1⟩
  case resBorrow =>
    intro Α Λ S₀ v v' res res' ℓ α₀ α α' β₀ β β' p f f' ts ts' hv hv' ha hb hpre hs hf hres hwf
    subst v; subst v'
    have hstep : Subtype D Δ Γ Α Λ S₀
        (.resBorrow res ℓ α₀ α p ts β₀ β f) (.resBorrow res' ℓ α₀ α' p ts' β₀ β' f') :=
      .resBorrow rfl rfl ha hb hpre hs hf hres
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    have hcurrent := (weak_latestFuture hstatic.2.1 hstatic.2.2.2).2
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe ha),
      BC.LftLe.trans (hΓΓ'.lftLe hb) hwf.2.1, hwf.2.2.1,
      fun hr => hΓΓ'.lftDead (hres hr), hs.mono hΓΓ',
      hcurrent.symm.trans hstatic.1, hstatic.2.1, hstatic.2.2.1,
      fun τ hτ => (hstatic.2.2.2 τ hτ).1⟩
  case cyclicResLoan =>
    intro Α Λ S₀ v v' c vis vis' ℓ β₀ β β' f ts ts' hv hv' hb hpre hs hd hwf
    subst v; subst v'
    exact ⟨BC.LftLe.trans hwf.1 (hΓΓ'.lftLe hb),
      fun hv => hΓΓ'.lftDead (hd hv), hs.mono hΓΓ', hwf.2.2.2.1,
      hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hs.wellFormed hD hwf.2.2.2.2.2.1⟩
  case cyclicResBorrow =>
    intro Α Λ S₀ v v' ℓ β₀ β β' f f' p ts ts' hv hv' hb hpre hf hs hwf
    subst v; subst v'
    have hstep : Subtype D Δ Γ Α Λ S₀
        (.cyclicResBorrow ℓ β₀ β f p ts) (.cyclicResBorrow ℓ β₀ β' f' p ts') :=
      .cyclicResBorrow rfl rfl hb hpre hf hs
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    have himage := hstatic.toBC
    simp only [Value.toBC, BC.Value.WellFormed] at himage
    exact ⟨BC.LftLe.trans (hΓΓ'.lftLe hb) hwf.1, himage.1, hs.mono hΓΓ',
      hstatic.2.1, hstatic.2.2.1, fun τ hτ => (hstatic.2.2.2 τ hτ).1⟩
  case activatedResLoan =>
    intro Α Λ S₀ v v' l l' α α' β β' p p' c c' f f' hv hv' hs hd hi ht ih hwf
    subst v; subst v'
    exact ⟨hΓΓ'.lftDead hd, (hs.wellFormed_iff hD).mp hwf.2.1,
      ih hwf.2.2.1, ht.mono hΓΓ'⟩
  case activatedResBorrow =>
    intro Α Λ S₀ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih hwf
    subst v; subst v'
    exact ⟨(hs.wellFormed_iff hD).mp hwf.1, ih hwf.2.1, ht.mono hΓΓ'⟩
  case activatedResLoanLeft =>
    intro Α Λ S₀ v v' l α β p c f hv hf hd hi ht ih hwf
    subst v
    exact ih hwf.2.2.1
  case activatedResBorrowLeft =>
    intro Α Λ S₀ v v' b α β p f hv hd hi ht ih hwf
    subst v
    exact ih hwf.2.1
  case activatedResLoanRight =>
    intro Α Λ S₀ v v' α β p c f hv hd hpc hcf ht hwf
    subst v'
    have hstep : Subtype D Δ Γ Α Λ S v (.activatedResLoan α p c β f v) :=
      .activatedResLoanRight rfl hd hpc hcf ht
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨hΓΓ'.lftDead hd, hstatic.1, hwf, ht.mono hΓΓ'⟩
  case activatedResBorrowRight =>
    intro Α Λ S₀ v v' α β p f hv hd ht hwf
    subst v'
    have hstep : Subtype D Δ Γ Α Λ S v (.activatedResBorrow α p β f v) :=
      .activatedResBorrowRight rfl hd ht
    have hstatic := (hstep.weak_compat hD (hwf.weak hD)).1
    exact ⟨hstatic.1, hwf, ht.mono hΓΓ'⟩
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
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
  case ifThenElse => intros; trivial

/-- The ambient-context specialisation of `Value.WellFormed.subtype_of_le`; like
    it, its conclusion is in the permissive mode. -/
theorem Value.WellFormed.subtype {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} (hwf : v.WellFormed D Δ Γ S Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ S v v') :
    v'.WellFormed D Δ Γ S Α true :=
  Value.WellFormed.subtype_of_le hD (BC.Ctx.Le.refl Γ) hwf hsub

end BorrowCheck.LLBCA

end
