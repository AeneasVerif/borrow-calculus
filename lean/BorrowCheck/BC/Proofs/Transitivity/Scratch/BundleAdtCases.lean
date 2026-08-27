import BorrowCheck.BC.Proofs.Transitivity.Scratch.BundleCasesRest

/-! # FAMILY A — the three ADT rows

`adt`, `consAdt` and `adtStruct`, transcribed from `SharedSubtype.trans`'s own
three cases (`BC/Proofs/SharedTransitivity.lean:937`, `:1153`, `:1260`).

Three instruments carry them, and all three were already shipped or proved:

| obligation | instrument |
|---|---|
| the header comparison, `adt ∘ adtStruct` and `adt ∘ consAdt` | ⭐ the **inner fuel induction** with `TransPortInfra.sizeOf_adt_lt_cons` |
| the per-field transport across the header | ⭐ `AdtStructStep.fieldStep` / `.targetStep`, header from `HdrFromIH.hdrOfComp` |
| a partner `adt` premise pushed to the declared field types | ⭐ `TypeDecl.fieldTypes_subtype` (shipped, clean) |

⛔ Nothing here consumes `Subtype.trans`, `Forgettable.of_subtype`,
`Forgettable.ofSubtypeT`, `ComposeRec.ofFuel` or `Subtype.forgettable_left`, and
⭐ **none of the three needs `BundleCasesRest.PartnerForget`** — every partner rule
that carries a `Forgettable` premise on its source is excluded by the target's
shape in the `.2` half, and supplied by *our own* `ForgetBack` in the `.1` half.
-/

namespace BorrowCheck.BC
namespace BundleAdtCases

open TransPortInfra BundleElim AdtHeaderFromIH HdrFromIH

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §0 — `motive_2` composed against a variance-indexed partner

The `Subtype` transcription of `SharedSubtypeV.Comp.compL` / `.compR`
(`BC/Proofs/SharedTransitivity.lean:66`, `:78`). -/

/-- Compose the `motive_2` package on the **left** of a variance-indexed partner. -/
theorem compL {q : Variance} {a b c : Value} {Γ' : LftCtx}
    (h : SubtypeVComp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ')
    (g : SubtypeV D Δ Γ' q b c) : SubtypeV D Δ Γ' q a c := by
  cases g with
  | covariant g => exact .covariant (h.1 Variance.le_refl hΓ g)
  | contravariant g => exact .contravariant (h.2.2.2 Variance.le_refl hΓ g)
  | invariant g g' =>
      exact .invariant (h.1 Variance.le_invariant hΓ g)
        (h.2.2.2 Variance.le_invariant hΓ g')

/-- Compose the `motive_2` package on the **right** of a variance-indexed partner. -/
theorem compR {q : Variance} {a b c : Value} {Γ' : LftCtx}
    (h : SubtypeVComp D Δ Γ q a b) (hΓ : Ctx.Le Γ Γ')
    (g : SubtypeV D Δ Γ' q c a) : SubtypeV D Δ Γ' q c b := by
  cases g with
  | covariant g => exact .covariant (h.2.1 Variance.le_refl hΓ g)
  | contravariant g => exact .contravariant (h.2.2.1 Variance.le_refl hΓ g)
  | invariant g g' =>
      exact .invariant (h.2.1 Variance.le_invariant hΓ g)
        (h.2.2.1 Variance.le_invariant hΓ g')

/-! ## §1 — `Subtype-Adt` -/

/-- **`Subtype-Adt`, family A.**

    ⭐ Both halves spend the **inner fuel induction** exactly once on an
    ADT-unfolding partner — `adtStruct` in `.1`, `consAdt` in `.2` — via
    `TransPortInfra.sizeOf_adt_lt_cons`, and once each on the three loan-right
    partners.  ⭐⭐ The per-field transport is `AdtStructStep.fieldStep` /
    `.targetStep`, whose header is `hdrOfComp` — built here from `comp`/`fcomp`,
    i.e. from `motive_2` at this rule's own type-argument premises. -/
theorem bundle_adt (hD : D.WellFormed) {v₀ v₁ : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (he₀ : v₀ = .adt T αs τs) (he₁ : v₁ = .adt T αs' τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ ((D.lookup T).lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeV D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] τs'[j])
    (comp : ∀ j (hj : j < τs.length),
      SubtypeVComp D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (fcomp : ∀ j (hj : j < τs.length),
      ForgetComp D Δ Γ ((D.lookup T).tyVarVariance j) τs[j] (τs'[j]'(by omega)))
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  have hbase : Subtype D Δ Γ (.adt T αs τs) (.adt T αs' τs') :=
    .adt rfl rfl hlenα hα hlenτ hτ
  have hwf' : (Value.adt T αs' τs').WellFormed D Δ :=
    (hbase.wellFormed_iff hD).mp hwf
  obtain ⟨hndl, hndt⟩ := hD.lookup_nodup T
  have hwfa := Value.WellFormed.adt_iff.mp hwf
  have hwfa' := Value.WellFormed.adt_iff.mp hwf'
  have hsubwf : SubstWfOk D (D.lookup T) Δ τs τs' :=
    ⟨hD, hwfa.1.2.2, hwfa'.1.2.2, hwfa.2, hwfa'.2,
      List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
        simp only [List.length_map] at h₀ h₁
        simp only [List.getElem_map]
        exact (hτ i h₀).toShape)⟩
  have hdr : SubstHdrT D Δ Γ (D.lookup T) αs αs' τs τs' :=
    hdrOfComp hD hndl hndt hsubwf hlenα hα hlenτ hτ comp fcomp
  have ihForget : ForgetBack D Δ Γ (.adt T αs τs) (.adt T αs' τs') :=
    ForgetBackCases.fb_adt rfl rfl hlenα hα hlenτ hτ comp fcomp hD hwf hwf'
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro n
    induction n with
    | zero =>
        intro Γ' z hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' z hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | adt he he' hlenα' hα' hlenτ' hτ' =>
            injection he with eT eαs eτs
            subst eT
            subst eαs
            subst eτs
            subst he'
            exact .adt rfl rfl (by omega)
              (fun i hi => (LftComp.mono hΓ (hα i hi)).trans (hα' i (by omega)))
              (by omega)
              (fun j hj => compL (comp j hj) hΓ (hτ' j (by omega)))
        | adtStruct he he' hone hadt' hfields' hlenυ' hυ' =>
            injection he with eT eαs eτs
            subst eT
            subst eαs
            subst eτs
            subst he'
            subst hfields'
            refine .adtStruct rfl rfl hone
              (ihn hΓ (sizeOf_adt_lt_cons hsz) hadt') rfl ?_ ?_
            · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ'
            · intro k hk
              have hk' : k < ((D.lookup T).ctor 0).fields.length := by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk
              have hf : WfDeclTy D false .covariant (D.lookup T)
                  ((D.lookup T).ctor 0).fields[k] :=
                ⟨hD.ctor_wfVariance T 0 (List.getElem_mem hk'),
                  hD.ctor_wellFormed T 0 (List.getElem_mem hk')⟩
              have hd := hυ' k (by
                simpa only [TypeDecl.fieldTypes, List.length_map] using hk')
              simp only [TypeDecl.fieldTypes, List.getElem_map]
              refine AdtStructStep.fieldStep hD hdr hd hΓ hf Variance.le_refl ?_
              simp only [TypeDecl.fieldTypes, List.getElem_map]
        | bot he he' hf hcompat =>
            subst he
            subst he'
            exact .bot rfl rfl (ihForget hΓ hf)
              (Compat.trans hcompat
                (Compat.symm ((hbase.mono hΓ).toCompat hD hwf)))
        | mutBorrowDeadRight he' hdead hf hpc hcompat =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead (ihForget hΓ hf) hpc
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | shrBorrowDeadRight he' hdead hf hcompat =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead (ihForget hΓ hf)
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr) (ihForget hΓ hf)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | mutLoanSame he he' hr =>
            subst he
            subst he'
            refine .mutLoanSame rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanRight he he' hr =>
            subst he
            subst he'
            refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow he he' hlft' hp' hc' => exact nomatch he
        | shrBorrow he he' hlft' hs => exact nomatch he
        | mutLoan he he' hlft' hs => exact nomatch he
        | shrLoan he he' hlft' hs => exact nomatch he
        | box he he' hs => exact nomatch he
        | tuple he he' hlen hsub => exact nomatch he
        | mutLoanDeadLeft he he' hdead hs => exact nomatch he
        | shrLoanDeadLeft he he' hdead hs => exact nomatch he
        | cons he he' hadt' hlen hsub => exact nomatch he
        | consAdt he he' hadt' hm hfields' hlen hsub => exact nomatch he
  case refine_2 =>
    intro n
    induction n with
    | zero =>
        intro Γ' w hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' w hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | adt he he' hlenα' hα' hlenτ' hτ' =>
            injection he' with eT eαs eτs
            subst eT
            subst eαs
            subst eτs
            subst he
            exact .adt rfl rfl (by omega)
              (fun i hi => (hα' i hi).trans (LftComp.mono hΓ (hα i (by omega))))
              (by omega)
              (fun j hj => compR (comp j (by omega)) hΓ (hτ' j hj))
        | consAdt he he' hadt' hm hfields' hlenυ' hυ' =>
            injection he' with eT eαs eτs
            subst eT
            subst eαs
            subst eτs
            subst he
            subst hfields'
            refine .consAdt rfl rfl
              (ihn hΓ (sizeOf_adt_lt_cons hsz) hadt') hm rfl ?_ ?_
            · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ'
            · intro k hk
              have hl := hlenυ'
              simp only [TypeDecl.fieldTypes, List.length_map] at hl
              have hk' := hl ▸ hk
              have hf : WfDeclTy D false .covariant (D.lookup T) _ :=
                ⟨hD.ctor_wfVariance T _ (List.getElem_mem hk'),
                  hD.ctor_wellFormed T _ (List.getElem_mem hk')⟩
              have hd := hυ' k hk
              simp only [TypeDecl.fieldTypes, List.getElem_map]
              refine AdtStructStep.targetStep hD hdr hd hΓ hf Variance.le_refl ?_
              simp only [TypeDecl.fieldTypes, List.getElem_map]
        | mutLoanDeadLeft he he' hdead hs =>
            subst he
            subst he'
            refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanDeadLeft he he' hdead hs =>
            subst he
            subst he'
            refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow he he' hlft' hp' hc' => exact nomatch he'
        | shrBorrow he he' hlft' hs => exact nomatch he'
        | mutLoan he he' hlft' hs => exact nomatch he'
        | shrLoan he he' hlft' hs => exact nomatch he'
        | box he he' hs => exact nomatch he'
        | tuple he he' hlen hsub => exact nomatch he'
        | bot he he' hf hcompat => exact nomatch he'
        | mutBorrowDeadRight he' hdead hf hpc hcompat => exact nomatch he'
        | shrBorrowDeadRight he' hdead hf hcompat => exact nomatch he'
        | mutLoanRight he he' hr hf => exact nomatch he'
        | mutLoanSame he he' hr => exact nomatch he'
        | shrLoanRight he he' hr => exact nomatch he'
        | cons he he' hadt' hlen hsub => exact nomatch he'
        | adtStruct he he' hone hadt' hfields' hlen hsub => exact nomatch he'

/-! ## §2 — `Subtype-Cons-Adt` and `Subtype-Adt-Struct`

⭐ Both spend the inner fuel induction only on the loan-right partners: their
ADT-unfolding partners hand over an `adt ≤ adt` premise **directly**, so
`ihadt` closes them at `Nat.lt_succ_self`.  ⭐⭐ The genuinely new instrument is
`TypeDecl.fieldTypes_subtype`, which turns the *partner's* `Subtype-Adt` premises
into a per-field subtyping at the declared field types — the declaration-level
fact `SharedSubtype.trans` uses in exactly the same two places. -/

/-- The shape equality `SubstWfOk` needs, from variance-indexed premises.
    ⚠ `SharedSubtypeV.map_shape` exists (`BC/Proofs/VarianceTransport.lean:790`);
    ⛔ its `Subtype` counterpart does not, so it is written out here. -/
theorem map_shape {ps : Nat → Variance} {τs τs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), SubtypeV D Δ Γ (ps j) τs[j] τs'[j]) :
    τs.map Value.shape = τs'.map Value.shape :=
  List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
    simp only [List.length_map] at h₀ h₁
    simp only [List.getElem_map]
    exact (hτ i h₀).toShape)

/-- **`Subtype-Cons-Adt`, family A.** -/
theorem bundle_consAdt (hD : D.WellFormed) {v₀ v₁ : Value} {T : String} {m : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value}
    (he₀ : v₀ = .cons T m αs τs υs) (he₁ : v₁ = .adt T αs' τs')
    (hadt : Subtype D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hm : m < (D.lookup T).constructors.length)
    (hfields : (D.lookup T).fieldTypes m αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hυ : ∀ k (hk : k < υs.length), Subtype D Δ Γ υs[k] τf[k])
    (ihadt : Bundle D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (ihυ : ∀ k (hk : k < υs.length), Bundle D Δ Γ υs[k] τf[k])
    (ihυForget : ∀ k (hk : k < υs.length), ForgetBack D Δ Γ υs[k] τf[k])
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  have hbase : Subtype D Δ Γ (.cons T m αs τs υs) (.adt T αs' τs') :=
    .consAdt rfl rfl hadt hm hfields hlenυ hυ
  have hwf' : (Value.adt T αs' τs').WellFormed D Δ :=
    (hbase.wellFormed_iff hD).mp hwf
  have hwfc := Value.WellFormed.cons_iff.mp hwf
  have ihForget : ForgetBack D Δ Γ (.cons T m αs τs υs) (.adt T αs' τs') :=
    ForgetBackCases.fb_consAdt rfl rfl hm hfields hlenυ ihυForget hD hwf hwf'
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro n
    induction n with
    | zero =>
        intro Γ' z hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' z hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | adt he he' hlenα' hα' hlenτ' hτ' =>
            injection he with eT eαs eτs
            subst eT
            subst eαs
            subst eτs
            subst he'
            subst hfields
            refine .consAdt rfl rfl
              (ihadt.1 _ hΓ (Nat.lt_succ_self _)
                (.adt rfl rfl hlenα' hα' hlenτ' hτ')) hm rfl ?_ ?_
            · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ
            · intro k hk
              have hgadt : Subtype D Δ Γ' _ _ :=
                Subtype.adt rfl rfl hlenα' hα' hlenτ' hτ'
              have hwf1 := Value.WellFormed.adt_iff.mp hwf'
              have hwf2 := Value.WellFormed.adt_iff.mp
                ((hgadt.wellFormed_iff hD).mp hwf')
              exact (ihυ k hk).1 _ hΓ (Nat.lt_succ_self _)
                (TypeDecl.fieldTypes_subtype (hD.consistent T)
                  (hD.wfVarianceCond T) (hD.wellFormedCtors T)
                  ⟨hD, hwf1.1.2.2, hwf2.1.2.2, hwf1.2, hwf2.2,
                    map_shape hlenτ' hτ'⟩
                  hlenα' hα' hlenτ' hτ' k (hlenυ ▸ hk))
        | adtStruct he he' hone hadt' hfields' hlenυ' hυ' =>
            injection he with eT eαs eτs
            subst eT
            subst eαs
            subst eτs
            subst he'
            have hm0 : m = 0 := by omega
            subst hm0
            rw [hfields'] at hfields
            subst hfields
            exact .cons rfl rfl (ihadt.1 _ hΓ (Nat.lt_succ_self _) hadt')
              (by omega)
              (fun k hk =>
                (ihυ k hk).1 _ hΓ (Nat.lt_succ_self _) (hυ' k (by omega)))
        | bot he he' hf hcompat =>
            subst he
            subst he'
            exact .bot rfl rfl (ihForget hΓ hf)
              (Compat.trans hcompat
                (Compat.symm ((hbase.mono hΓ).toCompat hD hwf)))
        | mutBorrowDeadRight he' hdead hf hpc hcompat =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead (ihForget hΓ hf) hpc
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | shrBorrowDeadRight he' hdead hf hcompat =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead (ihForget hΓ hf)
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr) (ihForget hΓ hf)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | mutLoanSame he he' hr =>
            subst he
            subst he'
            refine .mutLoanSame rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanRight he he' hr =>
            subst he
            subst he'
            refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow he he' hlft' hp' hc' => exact nomatch he
        | shrBorrow he he' hlft' hs => exact nomatch he
        | mutLoan he he' hlft' hs => exact nomatch he
        | shrLoan he he' hlft' hs => exact nomatch he
        | box he he' hs => exact nomatch he
        | tuple he he' hlen hsub => exact nomatch he
        | mutLoanDeadLeft he he' hdead hs => exact nomatch he
        | shrLoanDeadLeft he he' hdead hs => exact nomatch he
        | cons he he' hadt' hlen hsub => exact nomatch he
        | consAdt he he' hadt' hm' hfields' hlen hsub => exact nomatch he
  case refine_2 =>
    intro n
    induction n with
    | zero =>
        intro Γ' w hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' w hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | cons he he' hadt' hlenυ' hυ' =>
            injection he' with eT em eαs eτs eυs
            subst eT
            subst em
            subst eαs
            subst eτs
            subst eυs
            subst he
            exact .consAdt rfl rfl (ihadt.2 _ hΓ (Nat.lt_succ_self _) hadt')
              hm hfields (by omega)
              (fun k hk =>
                (ihυ k (by omega)).2 _ hΓ (Nat.lt_succ_self _) (hυ' k hk))
        | adtStruct he he' hone hadt' hfields' hlenυ' hυ' =>
            injection he' with eT em eαs eτs eυs
            subst eT
            subst em
            subst eαs
            subst eτs
            subst eυs
            subst he
            exact ihadt.2 _ hΓ (Nat.lt_succ_self _) hadt'
        | mutLoanDeadLeft he he' hdead hs =>
            subst he
            subst he'
            refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanDeadLeft he he' hdead hs =>
            subst he
            subst he'
            refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow he he' hlft' hp' hc' => exact nomatch he'
        | shrBorrow he he' hlft' hs => exact nomatch he'
        | mutLoan he he' hlft' hs => exact nomatch he'
        | shrLoan he he' hlft' hs => exact nomatch he'
        | box he he' hs => exact nomatch he'
        | tuple he he' hlen hsub => exact nomatch he'
        | bot he he' hf hcompat => exact nomatch he'
        | mutBorrowDeadRight he' hdead hf hpc hcompat => exact nomatch he'
        | shrBorrowDeadRight he' hdead hf hcompat => exact nomatch he'
        | mutLoanRight he he' hr hf => exact nomatch he'
        | mutLoanSame he he' hr => exact nomatch he'
        | shrLoanRight he he' hr => exact nomatch he'
        | adt he he' hlenα' hα' hlenτ' hτ' => exact nomatch he'
        | consAdt he he' hadt' hm' hfields' hlen hsub => exact nomatch he'

/-- **`Subtype-Adt-Struct`, family A.** -/
theorem bundle_adtStruct (hD : D.WellFormed) {v₀ v₁ : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' υs τf : List Value}
    (he₀ : v₀ = .adt T αs τs) (he₁ : v₁ = .cons T 0 αs' τs' υs)
    (hone : (D.lookup T).constructors.length = 1)
    (hadt : Subtype D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hfields : (D.lookup T).fieldTypes 0 αs τs = τf)
    (hlenυ : τf.length = υs.length)
    (hυ : ∀ k (hk : k < τf.length), Subtype D Δ Γ τf[k] υs[k])
    (ihadt : Bundle D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (ihυ : ∀ k (hk : k < τf.length), Bundle D Δ Γ τf[k] υs[k])
    (ihυForget : ∀ k (hk : k < τf.length), ForgetBack D Δ Γ τf[k] υs[k])
    (hwf : v₀.WellFormed D Δ) : Bundle D Δ Γ v₀ v₁ := by
  subst he₀
  subst he₁
  have hbase : Subtype D Δ Γ (.adt T αs τs) (.cons T 0 αs' τs' υs) :=
    .adtStruct rfl rfl hone hadt hfields hlenυ hυ
  have ihForget : ForgetBack D Δ Γ (.adt T αs τs) (.cons T 0 αs' τs' υs) :=
    ForgetBackCases.fb_adtStruct rfl rfl hone hfields hlenυ ihυForget hwf
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro n
    induction n with
    | zero =>
        intro Γ' z hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' z hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | cons he he' hadt' hlenυ' hυ' =>
            injection he with eT em eαs eτs eυs
            subst eT
            subst em
            subst eαs
            subst eτs
            subst eυs
            subst he'
            exact .adtStruct rfl rfl hone
              (ihadt.1 _ hΓ (Nat.lt_succ_self _) hadt') hfields (by omega)
              (fun k hk =>
                (ihυ k hk).1 _ hΓ (Nat.lt_succ_self _) (hυ' k (by omega)))
        | consAdt he he' hadt' hm' hfields' hlen hsub =>
            injection he with eT em eαs eτs eυs
            subst eT
            subst em
            subst eαs
            subst eτs
            subst eυs
            subst he'
            exact ihadt.1 _ hΓ (Nat.lt_succ_self _) hadt'
        | bot he he' hf hcompat =>
            subst he
            subst he'
            exact .bot rfl rfl (ihForget hΓ hf)
              (Compat.trans hcompat
                (Compat.symm ((hbase.mono hΓ).toCompat hD hwf)))
        | mutBorrowDeadRight he' hdead hf hpc hcompat =>
            subst he'
            exact .mutBorrowDeadRight rfl hdead (ihForget hΓ hf) hpc
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | shrBorrowDeadRight he' hdead hf hcompat =>
            subst he'
            exact .shrBorrowDeadRight rfl hdead (ihForget hΓ hf)
              (Compat.trans ((hbase.mono hΓ).toCompat hD hwf) hcompat)
        | mutLoanRight he he' hr hf =>
            subst he
            subst he'
            refine .mutLoanRight rfl rfl
              (ihn (hΓ.trans (Ctx.Le.kill_self Γ' _)) ?_ hr) (ihForget hΓ hf)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | mutLoanSame he he' hr =>
            subst he
            subst he'
            refine .mutLoanSame rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanRight he he' hr =>
            subst he
            subst he'
            refine .shrLoanRight rfl rfl (ihn hΓ ?_ hr)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow he he' hlft' hp' hc' => exact nomatch he
        | shrBorrow he he' hlft' hs => exact nomatch he
        | mutLoan he he' hlft' hs => exact nomatch he
        | shrLoan he he' hlft' hs => exact nomatch he
        | box he he' hs => exact nomatch he
        | tuple he he' hlen hsub => exact nomatch he
        | mutLoanDeadLeft he he' hdead hs => exact nomatch he
        | shrLoanDeadLeft he he' hdead hs => exact nomatch he
        | adt he he' hlenα' hα' hlenτ' hτ' => exact nomatch he
        | adtStruct he he' hone' hadt' hfields' hlen hsub => exact nomatch he
  case refine_2 =>
    intro n
    induction n with
    | zero =>
        intro Γ' w hΓ hsz g
        exact absurd hsz (Nat.not_lt_zero _)
    | succ n ihn =>
        intro Γ' w hΓ hsz g
        cases g with
        | refl he =>
            subst he
            exact hbase.mono hΓ
        | adt he he' hlenα' hα' hlenτ' hτ' =>
            injection he' with eT eαs eτs
            subst eT
            subst eαs
            subst eτs
            subst he
            subst hfields
            refine .adtStruct rfl rfl hone
              (ihadt.2 _ hΓ (Nat.lt_succ_self _)
                (.adt rfl rfl hlenα' hα' hlenτ' hτ')) rfl ?_ ?_
            · simpa only [TypeDecl.fieldTypes, List.length_map] using hlenυ
            · intro k hk
              refine (ihυ k (by
                  simpa only [TypeDecl.fieldTypes, List.length_map]
                    using hk)).2 _ hΓ (Nat.lt_succ_self _) ?_
              have hgadt : Subtype D Δ Γ' _ _ :=
                Subtype.adt rfl rfl hlenα' hα' hlenτ' hτ'
              have hwf1 := Value.WellFormed.adt_iff.mp hwf
              have hwf2 := Value.WellFormed.adt_iff.mp
                ((hgadt.wellFormed_iff hD).mpr hwf)
              exact TypeDecl.fieldTypes_subtype (hD.consistent T)
                (hD.wfVarianceCond T) (hD.wellFormedCtors T)
                ⟨hD, hwf2.1.2.2, hwf1.1.2.2, hwf2.2, hwf1.2,
                  map_shape hlenτ' hτ'⟩
                hlenα' hα' hlenτ' hτ' k hk
        | consAdt he he' hadt' hm' hfields' hlenυ' hυ' =>
            injection he' with eT eαs eτs
            subst eT
            subst eαs
            subst eτs
            subst he
            rw [hone] at hm'
            have hm0 := Nat.lt_one_iff.mp hm'
            subst hm0
            rw [hfields] at hfields'
            subst hfields'
            exact .cons rfl rfl (ihadt.2 _ hΓ (Nat.lt_succ_self _) hadt')
              (by omega)
              (fun k hk =>
                (ihυ k (by omega)).2 _ hΓ (Nat.lt_succ_self _) (hυ' k hk))
        | mutLoanDeadLeft he he' hdead hs =>
            subst he
            subst he'
            refine .mutLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs)
            simp only [Value.mutLoan.sizeOf_spec] at hsz
            omega
        | shrLoanDeadLeft he he' hdead hs =>
            subst he
            subst he'
            refine .shrLoanDeadLeft rfl rfl hdead (ihn hΓ ?_ hs)
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            omega
        | mutBorrow he he' hlft' hp' hc' => exact nomatch he'
        | shrBorrow he he' hlft' hs => exact nomatch he'
        | mutLoan he he' hlft' hs => exact nomatch he'
        | shrLoan he he' hlft' hs => exact nomatch he'
        | box he he' hs => exact nomatch he'
        | tuple he he' hlen hsub => exact nomatch he'
        | bot he he' hf hcompat => exact nomatch he'
        | mutBorrowDeadRight he' hdead hf hpc hcompat => exact nomatch he'
        | shrBorrowDeadRight he' hdead hf hcompat => exact nomatch he'
        | mutLoanRight he he' hr hf => exact nomatch he'
        | mutLoanSame he he' hr => exact nomatch he'
        | shrLoanRight he he' hr => exact nomatch he'
        | cons he he' hadt' hlen hsub => exact nomatch he'
        | adtStruct he he' hone' hadt' hfields' hlen hsub => exact nomatch he'

end BundleAdtCases
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.BundleAdtCases.compL
#print axioms BorrowCheck.BC.BundleAdtCases.compR
#print axioms BorrowCheck.BC.BundleAdtCases.map_shape
#print axioms BorrowCheck.BC.BundleAdtCases.bundle_adt
#print axioms BorrowCheck.BC.BundleAdtCases.bundle_consAdt
#print axioms BorrowCheck.BC.BundleAdtCases.bundle_adtStruct
end Audit
