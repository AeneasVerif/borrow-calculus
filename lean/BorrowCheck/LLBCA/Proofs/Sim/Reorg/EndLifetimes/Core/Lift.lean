module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Basic
public import BorrowCheck.LLBCA.Proofs.Typing.HasTypeEndLifetimes
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.EndCongr

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem bc_end (hD : D.WellFormed) (Ξ : BC.LftCtx) {Δ : BC.TyVarCtx} {t : BC.Ty}
    (h : t.WellFormed D Δ) : ∃ t', BC.Ty.EndLifetimes D Ξ t t' :=
  BC.Ty.existsEndLifetimes hD Ξ t h

private theorem bc_endings (hD : D.WellFormed) (Ξ : BC.LftCtx) {Δ : BC.TyVarCtx} (ts : List BC.Ty)
    (h : ∀ t ∈ ts, t.WellFormed D Δ) :
    ∃ ss, List.Forall₂ (BC.Ty.EndLifetimes D Ξ) ts ss := by
  induction ts with
  | nil => exact ⟨[], .nil⟩
  | cons t ts ih =>
      obtain ⟨t', ht⟩ := bc_end hD Ξ (h t (by simp))
      obtain ⟨ss, hs⟩ := ih (fun t' ht' => h t' (by simp [ht']))
      exact ⟨t' :: ss, .cons ht hs⟩

mutual

theorem Value.EndLifetimes.exists {Δ : TyVarCtx} (hD : D.WellFormed)
    (Ξ : BC.LftCtx) (v : Value) (hwf : v.WeakWellFormed D Δ) :
    ∃ v', v.EndLifetimes D Ξ v' := by
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      obtain ⟨-, hwfn, -, -, -, -, -, hwfn0⟩ := hwf
      obtain ⟨τ', hτ⟩ := bc_end hD Ξ hwfn
      obtain ⟨τ'₀, hτ₀⟩ := bc_end hD Ξ hwfn0
      exact ⟨.fnPtr f (τs.map (BC.Ty.endDeadLifetimes Ξ)) τ' τ'₀,
        .fnPtr rfl rfl (by simp) (fun j hj => by simp) hτ hτ₀⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      obtain ⟨hwc, -, -, hwp, hwf', hwts⟩ := hwf
      obtain ⟨p', hp⟩ := bc_end hD Ξ hwp
      obtain ⟨c', hc⟩ := Value.EndLifetimes.exists hD Ξ c hwc
      obtain ⟨f', hf⟩ := bc_end hD Ξ hwf'
      obtain ⟨ts', hs⟩ := bc_endings hD Ξ ts (fun t ht => (hwts t ht).1)
      exact ⟨.resLoan res ℓ α₀ α p' c' vis β₀ β f' ts',
        .resLoan rfl rfl hp hc hf hs.length_eq
          (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi))⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      obtain ⟨-, hwp, hwf', -, hwf₀, hwts⟩ := hwf
      obtain ⟨p', hp⟩ := bc_end hD Ξ hwp
      obtain ⟨f₀', hf₀⟩ := bc_end hD Ξ hwf₀
      obtain ⟨f', hf⟩ := bc_end hD Ξ hwf'
      obtain ⟨ts', hs⟩ := bc_endings hD Ξ ts (fun t ht => (hwts t ht).1)
      exact ⟨.resBorrow res_b ℓ α₀ α p' ts' β₀ β f₀' f',
        .resBorrow rfl rfl hp hs.length_eq
          (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)) hf₀ hf⟩
  | activatedResLoan α p c β f v =>
      have hl := BC.Ty.WellFormed.resLoan_iff.mp hwf.1
      obtain ⟨p', hp⟩ := bc_end hD Ξ hl.2.2.1
      obtain ⟨c', hc⟩ := bc_end hD Ξ hl.2.2.2.1
      obtain ⟨f', hf⟩ := bc_end hD Ξ hl.2.2.2.2.1
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf.2.1
      exact ⟨.activatedResLoan α p' c' β f' v',
        .activatedResLoan rfl rfl hp hc hf hv⟩
  | activatedResBorrow α p β f v =>
      have hl := BC.Ty.WellFormed.resBorrow_iff.mp hwf.1
      obtain ⟨p', hp⟩ := bc_end hD Ξ hl.2.1
      obtain ⟨f', hf⟩ := bc_end hD Ξ hl.2.2.1
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf.2.1
      exact ⟨.activatedResBorrow α p' β f' v', .activatedResBorrow rfl rfl hp hf hv⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      obtain ⟨hwc, hwf', hwts⟩ := hwf
      obtain ⟨c', hc⟩ := Value.EndLifetimes.exists hD Ξ c hwc
      obtain ⟨f', hf⟩ := bc_end hD Ξ hwf'
      obtain ⟨ts', hs⟩ := bc_endings hD Ξ ts (fun t ht => (hwts t ht).1)
      exact ⟨.cyclicResLoan vis ℓ (BC.LftSet.validIn Ξ Α_c) β₀ β f' ts' c',
        .cyclicResLoan rfl rfl hf hs.length_eq
          (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)) hc⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      obtain ⟨-, hwf', -, hwf₀, hwp, hwts⟩ := hwf
      obtain ⟨p', hp⟩ := bc_end hD Ξ hwp
      obtain ⟨f₀', hf₀⟩ := bc_end hD Ξ hwf₀
      obtain ⟨f', hf⟩ := bc_end hD Ξ hwf'
      obtain ⟨ts', hs⟩ := bc_endings hD Ξ ts (fun t ht => (hwts t ht).1)
      exact ⟨.cyclicResBorrow ℓ (BC.LftSet.validIn Ξ Α_c) β₀ β f₀' f' p' ts',
        .cyclicResBorrow rfl rfl hp hs.length_eq
        (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)) hf₀ hf⟩
  | lit q l => exact ⟨.lit q l, .lit rfl rfl⟩
  | ifThenElse s b inner τ_i_0 τ =>
      obtain ⟨hwi, hwτ, -, -, hwτ₀⟩ := hwf
      obtain ⟨inner', hi⟩ := Value.EndLifetimes.exists hD Ξ inner hwi
      obtain ⟨τ'_i_0, hi₀⟩ := bc_end hD Ξ hwτ₀
      obtain ⟨τ', ht⟩ := bc_end hD Ξ hwτ
      exact ⟨.ifThenElse s b inner' τ'_i_0 τ', .ifThenElse rfl rfl hi hi₀ ht⟩
  | var name v =>
      obtain ⟨τ, hl, ht, hc, hv⟩ := hwf
      obtain ⟨v', he⟩ := Value.EndLifetimes.exists hD Ξ v hv
      exact ⟨.var name v', .var rfl rfl he⟩
  | tuple vs =>
      obtain ⟨vs', he⟩ := Values.EndLifetimes.existsList hD Ξ vs hwf
      exact ⟨.tuple vs', .tuple rfl rfl he.length_eq
        (fun i hi => he.get hi (by simpa only [← he.length_eq] using hi))⟩
  | adt T tag cons αs ts vs ηs ζ φ =>
      obtain ⟨Td, hd, hshape, hα, -, -, hcons, -⟩ := hwf.1
      obtain ⟨vs', he⟩ := Values.EndLifetimes.existsList hD Ξ vs hwf.2.1
      cases cons with
      | true =>
          have hn := hshape.mp rfl
          subst αs
          obtain ⟨rfl, rfl, rfl⟩ := hcons rfl
          exact ⟨.adt T tag true none ts vs' [] none false,
            .cons rfl rfl rfl (fun _ _ => .refl) he.length_eq
              (fun i hi => he.get hi (by simpa only [← he.length_eq] using hi))⟩
      | false =>
          cases αs with
          | none => simp at hshape
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              obtain ⟨ts', ht⟩ := bc_endings hD Ξ ts hwf.2.2
              obtain ⟨θ'₀, hθ⟩ := bc_end hD Ξ (hα αs θ₀ rfl).2.2.1
              exact ⟨.adt T tag false (some (αs.map Ξ.endLft, θ'₀)) ts' vs' ηs (Ξ.endLft ζ) φ,
                .adt rfl rfl (by simp) (fun i hi => by simp)
                  ht.length_eq
                  (fun j hj => ht.get hj (by simpa only [← ht.length_eq] using hj))
                  hθ he.length_eq (fun i hi => he.get hi (by simpa only [← he.length_eq] using hi))
                  rfl⟩
  | variants T tag ts vs V =>
      obtain ⟨hnone, ⟨T_d, -, -, hV, -⟩, hvs⟩ := hwf
      obtain ⟨vs', he⟩ := Values.EndLifetimes.existsList hD Ξ vs hvs
      obtain ⟨τ', hτ⟩ := bc_end hD Ξ hV
      obtain ⟨ts', V', rfl, -⟩ := BC.Ty.EndLifetimes.variants_inv hτ
      have hτ' := hτ.variants_set_none tag
      rw [List.set_set, BC.Variants.set_none_of_lookup_none hnone] at hτ'
      exact ⟨.variants T tag ts' vs' (V'.set tag none), .variants rfl rfl he.length_eq
        (fun i hi => he.get hi (by simpa only [← he.length_eq] using hi)) hτ'⟩
  | mutLoan vis ℓ α₀ α tf ts =>
      obtain ⟨hwtf, hwts⟩ := hwf
      obtain ⟨tf', hf⟩ := bc_end hD Ξ hwtf
      obtain ⟨ts', hs⟩ := bc_endings hD Ξ ts (fun t ht => (hwts t ht).1)
      exact ⟨.mutLoan vis ℓ α₀ α tf' ts', .mutLoan rfl rfl hf hs.length_eq
        (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi))⟩
  | mutBorrow ℓ α₀ α tp₀ tp v =>
      obtain ⟨-, hwv, hwp, -, hwp₀⟩ := hwf
      obtain ⟨tp₀', hp₀⟩ := bc_end hD Ξ hwp₀
      obtain ⟨tp', hp⟩ := bc_end hD Ξ hwp
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwv
      exact ⟨.mutBorrow ℓ α₀ α tp₀' tp' v', .mutBorrow rfl rfl hp₀ hp hv⟩
  | deadMutBorrow α tp₀ tp tc₀ tc ov =>
      cases ov with
      | none =>
          obtain ⟨-, hwp, hwc, -, hwp₀, -, hwc₀⟩ := hwf
          obtain ⟨tp₀', hp₀⟩ := bc_end hD Ξ hwp₀
          obtain ⟨tp', hp⟩ := bc_end hD Ξ hwp
          obtain ⟨tc₀', hc₀⟩ := bc_end hD Ξ hwc₀
          obtain ⟨tc', hc⟩ := bc_end hD Ξ hwc
          exact ⟨.deadMutBorrow α tp₀' tp' tc₀' tc' none,
            .deadMutBorrowNone rfl rfl hp₀ hp hc₀ hc⟩
      | some v =>
          obtain ⟨-, hwp, hwc, -, hwp₀, -, hwc₀, -, hwv⟩ := hwf
          obtain ⟨tp₀', hp₀⟩ := bc_end hD Ξ hwp₀
          obtain ⟨tp', hp⟩ := bc_end hD Ξ hwp
          obtain ⟨tc₀', hc₀⟩ := bc_end hD Ξ hwc₀
          obtain ⟨tc', hc⟩ := bc_end hD Ξ hwc
          obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwv
          exact ⟨.deadMutBorrow α tp₀' tp' tc₀' tc' (some v'),
            .deadMutBorrowSome rfl rfl hp₀ hp hc₀ hc hv⟩
  | cyclicMutLoan vis ℓ Α_c α tf ts =>
      obtain ⟨hwtf, hwts⟩ := hwf
      obtain ⟨tf', hf⟩ := bc_end hD Ξ hwtf
      obtain ⟨ts', hs⟩ := bc_endings hD Ξ ts (fun t ht => (hwts t ht).1)
      exact ⟨.cyclicMutLoan vis ℓ (BC.LftSet.validIn Ξ Α_c) α tf' ts',
        .cyclicMutLoan rfl rfl hf hs.length_eq
        (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi))⟩
  | cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc v =>
      obtain ⟨-, -, hwv, hwp, hwc, -, hwp₀, -, hwc₀⟩ := hwf
      obtain ⟨tp₀', hp₀⟩ := bc_end hD Ξ hwp₀
      obtain ⟨tp', hp⟩ := bc_end hD Ξ hwp
      obtain ⟨tc₀', hc₀⟩ := bc_end hD Ξ hwc₀
      obtain ⟨tc', hc⟩ := bc_end hD Ξ hwc
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwv
      exact ⟨.cyclicMutBorrow ℓ (BC.LftSet.validIn Ξ Α_c) α tp₀' tp' tc₀' tc' v',
        .cyclicMutBorrow rfl rfl hp₀ hp hc₀ hc hv⟩
  | pinnedMutBorrow ℓ α₀ β_c tp₀ tp tc v =>
      obtain ⟨-, -, hwv, hwp, hwc, -, hwp₀⟩ := hwf
      obtain ⟨tp₀', hp₀⟩ := bc_end hD Ξ hwp₀
      obtain ⟨tp', hp⟩ := bc_end hD Ξ hwp
      obtain ⟨tc', hc⟩ := bc_end hD Ξ hwc
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwv
      exact ⟨.pinnedMutBorrow ℓ α₀ β_c tp₀' tp' tc' v',
        .pinnedMutBorrow rfl rfl hp₀ hp hc hv⟩
  | virtualMutLoan α₀ α v tf ts =>
      obtain ⟨hwv, -, hwtf, hwts⟩ := hwf
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwv
      obtain ⟨tf', hf⟩ := bc_end hD Ξ hwtf
      obtain ⟨ts', hs⟩ := bc_endings hD Ξ ts (fun t ht => (hwts t ht).1)
      exact ⟨.virtualMutLoan α₀ α v' tf' ts', .virtualMutLoan rfl rfl hv hf hs.length_eq
        (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi))⟩
  | fakeMutLoan α v =>
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf
      exact ⟨.fakeMutLoan α v', .fakeMutLoan rfl rfl hv⟩
  | shrLoan vis ℓ α v =>
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf
      exact ⟨.shrLoan vis ℓ α v', .shrLoan rfl rfl hv⟩
  | shrBorrow ℓ α₀ t₀ α t =>
      obtain ⟨-, hw₀, hwt⟩ := hwf
      obtain ⟨t₀', h₀⟩ := bc_end hD Ξ hw₀
      obtain ⟨t', ht⟩ := bc_end hD Ξ hwt
      exact ⟨.shrBorrow ℓ α₀ t₀' α t', .shrBorrow rfl rfl h₀ ht⟩
  | deadShrBorrow α t₀ t ov =>
      cases ov with
      | none =>
          obtain ⟨hwt, -, hw₀⟩ := hwf
          obtain ⟨t₀', h₀⟩ := bc_end hD Ξ hw₀
          obtain ⟨t', ht⟩ := bc_end hD Ξ hwt
          exact ⟨.deadShrBorrow α t₀' t' none, .deadShrBorrowNone rfl rfl h₀ ht⟩
      | some v =>
          obtain ⟨hwt, -, hw₀, -, hwv⟩ := hwf
          obtain ⟨t₀', h₀⟩ := bc_end hD Ξ hw₀
          obtain ⟨t', ht⟩ := bc_end hD Ξ hwt
          obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwv
          exact ⟨.deadShrBorrow α t₀' t' (some v'), .deadShrBorrowSome rfl rfl h₀ ht hv⟩
  | box v =>
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf
      exact ⟨.box v', .box rfl rfl hv⟩
  | bot ov t =>
      cases ov with
      | none => exact ⟨.bot none t, .botNone rfl rfl (.refl)⟩
      | some v =>
          obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf.2.1
          exact ⟨.bot (some v') t, .botSome rfl rfl hv (.refl)⟩
termination_by sizeOf v

private theorem Values.EndLifetimes.existsList {Δ : TyVarCtx} (hD : D.WellFormed)
    (Ξ : BC.LftCtx) (xs : List Value) (hwf : Values.WeakWellFormed D Δ xs) :
    ∃ ys, List.Forall₂ (Value.EndLifetimes D Ξ) xs ys := by
  cases xs with
  | nil => exact ⟨[], .nil⟩
  | cons v vs =>
      obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf.1
      obtain ⟨vs', hvs⟩ := Values.EndLifetimes.existsList hD Ξ vs hwf.2
      exact ⟨v' :: vs', .cons hv hvs⟩
termination_by sizeOf xs

end

private theorem Values.noLifetimeFor_get
    {Ξ : BC.LftCtx} {vs : List Value}
    (h : Values.noLifetimeFor Ξ vs) (i : Nat)
    (hi : i < vs.length) :
    vs[i].noLifetimeFor Ξ := by
  simp only [Values.noLifetimeFor] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Value.EndLifetimes.toBCAux
    {Ξ : BC.LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v')
    (hnone : v.noLifetimeFor Ξ) :
    BC.Ty.EndLifetimes D Ξ v.toBC v'.toBC := by
  induction hend with
  | fnPtr hs ho _ _ hτ =>
      subst hs; subst ho
      simpa only [Value.toBC] using hτ
  | ifThenElse hs ho hi hi₀ ht ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      split
      case isTrue hb => exact .ifThenElse rfl rfl (ih hnone) ht
      case isFalse hb => exact .ifThenElse rfl rfl ht (ih hnone)
  | @resLoan _ _ _ _ res vis _ _ _ _ _ _ _ _ _ _ _ hs ho hp hc hf hlen hts ih =>
      subst hs; subst ho
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hts
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hlatest
          | true =>
              simp only [Value.toBC]
              exact .mutLoan_valid hnone.2.2.2.1 hlatest
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl rfl (BC.LftCtx.endLft_eq_self hnone.2.1).symm
            (BC.LftCtx.endLft_eq_self hnone.2.2.2.1).symm
            hp (ih hnone.2.2.2.2) hlatest
  | resBorrow hs ho hp hlen hts hf₀ hf =>
      subst hs; subst ho
      rename_i res ℓ α₀ α β₀ β p p' f₀ f₀' f f' ts ts'
      simp only [Value.noLifetimeFor] at hnone
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow_valid hnone.2.2.2 hf (latestFuture.endLifetimes hp hlen hts)
      | true =>
          simp only [Value.toBC]
          exact .resBorrow rfl rfl (BC.LftCtx.endLft_eq_self (α := some _) (BC.LftValid_some.mpr hnone.2.1)).symm
            (BC.LftCtx.endLft_eq_self hnone.2.2.2).symm
            (latestFuture.endLifetimes hp hlen hts) hf
  | activatedResLoan hs ho hp hc hf hv ih =>
      subst hs; subst ho
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .resLoan rfl rfl (BC.LftCtx.endLft_eq_self hnone.1).symm
        (BC.LftCtx.endLft_eq_self hnone.2.1).symm hp hc hf
  | activatedResBorrow hs ho hp hf hv ih =>
      subst hs; subst ho
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (BC.LftCtx.endLft_eq_self hnone.1).symm
        (BC.LftCtx.endLft_eq_self hnone.2.1).symm hp hf
  | @cyclicResLoan _ _ _ _ vis _ _ _ _ _ _ _ _ hs ho hf hlen hts hc ih =>
      subst hs; subst ho
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hts
      cases vis with
      | false => simpa only [Value.toBC] using hlatest
      | true =>
          simp only [Value.toBC]
          exact .mutLoan_valid (α := some _) (BC.LftValid_some.mpr hnone.2.1) hlatest
  | cyclicResBorrow hs ho hp hlen hts hf₀ hf =>
      subst hs; subst ho
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutBorrow_valid hnone.2 hf (latestFuture.endLifetimes hp hlen hts)
  | lit hsource htarget =>
      subst_vars
      rename_i q lv
      cases q with
      | none =>
          simp only [Value.toBC]
          exact .lit rfl rfl
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false =>
              simp only [Value.toBC]
              exact .lit rfl rfl
          | true =>
              simp only [Value.toBC]
              exact .symbolic rfl rfl
  | var hsource htarget hinner ih =>
      subst_vars
      simp only [Value.toBC]
      exact .var rfl rfl
  | tuple hsource htarget hlen hends ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .tuple rfl rfl (by simpa) (fun i hi => by
        have hcomponent := ih i
          (by simpa only [List.length_map] using hi)
          (Values.noLifetimeFor_get hnone i
            (by simpa only [List.length_map] using hi))
        simpa only [List.getElem_map] using hcomponent)
  | @mutLoan _ _ vis ℓ α₀ α τ_f τ'_f τs τs' hsource htarget hf hlen hs =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hs
      cases vis with
      | true =>
          /- `toBC`'s visible-ML case: both images keep the BC mutable-loan wrapper,
             and its current lifetime survives because it is not being ended. -/
          simp only [Value.toBC]
          exact .mutLoan_valid (α := some _) (BC.LftValid_some.mpr hnone.2) hlatest
      | false =>
          /- `toBC`'s hidden-ML case: both images are the latest future view itself,
             so the wrapper never appears. -/
          simp only [Value.toBC]
          exact hlatest
  | mutBorrow hsource htarget hp₀ hp hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutBorrow_valid hnone.2.1 hp
        (ih hnone.2.2)
  | deadMutBorrowNone hsource htarget _ hp _ hc =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutBorrow_valid hnone hp hc
  | deadMutBorrowSome hsource htarget _ hp _ hc _ _ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutBorrow_valid hnone.1 hp hc
  | @cyclicMutLoan _ _ vis ℓ Α_c α τ_f τ'_f τs τs' hsource htarget hf hlen hs =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hs
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .mutLoan_valid hnone hlatest
      | false =>
          simp only [Value.toBC]
          exact hlatest
  | cyclicMutBorrow hsource htarget _ hp _ hc hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutBorrow_valid hnone.1 hp hc
  | pinnedMutBorrow hsource htarget _ hp hc hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutBorrow_valid hnone.2.1 hp hc
  | virtualMutLoan hsource htarget hcurrent hf hlen hs ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      have hlatest := latestFuture.endLifetimes hf hlen hs
      simp only [Value.toBC]
      exact .mutLoan_valid (α := some _) (BC.LftValid_some.mpr hnone.2.1) hlatest
  | fakeMutLoan hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .mutLoan_valid hnone.1 (ih hnone.2)
  | @shrLoan _ _ _ _ vis ℓ α hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      cases vis with
      | true =>
          /- `toBC`'s visible-SL case: both images keep the BC shared-loan
             wrapper, and its lifetime survives because it is not being ended. -/
          simp only [Value.toBC]
          exact .shrLoan_valid hnone.1 (ih hnone.2)
      | false =>
          /- `toBC`'s hidden-SL case: BC does not see the loan on either side,
             so the images are those of the inner values. -/
          simp only [Value.toBC]
          exact ih hnone.2
  | shrBorrow hsource htarget h₀ hτ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .shrBorrow_valid hnone.2 hτ
  | deadShrBorrowNone hsource htarget _ hτ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .shrBorrow_valid hnone hτ
  | deadShrBorrowSome hsource htarget _ hτ _ _ =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .shrBorrow_valid hnone.1 hτ
  | box hsource htarget hcurrent ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .box rfl rfl (ih hnone)
  | botNone hsource htarget hc =>
      subst_vars
      simp only [Value.toBC]
      exact .bot rfl rfl hc
  | botSome hsource htarget hcurrent hc ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .bot rfl rfl hc
  | adt hsource htarget hlenα hendsα hlenτ hendsτ hlenυ hendsυ ih =>
      subst_vars
      simp only [Value.toBC, coeLft_eq_map]
      exact .adt rfl rfl hlenα hendsα hlenτ hendsτ
  | cons hsource htarget hlenτ hcompτ hlenυ hendsυ ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact .cons rfl rfl hlenτ hcompτ (by simpa using hlenυ)
        (fun i hi => by
          have hcomponent := ih i (by simpa only [List.length_map] using hi)
            (Values.noLifetimeFor_get hnone i (by simpa only [List.length_map] using hi))
          simpa only [List.getElem_map] using hcomponent)
  | variants hsource htarget hlenυ hendsυ hbc ih =>
      subst_vars
      simp only [Value.noLifetimeFor] at hnone
      simp only [Value.toBC]
      exact hbc.variants_set (by simpa using hlenυ) (fun i hi hi' => by
        have hcomponent := ih i (by simpa only [List.length_map] using hi)
          (Values.noLifetimeFor_get hnone i (by simpa only [List.length_map] using hi))
        simpa only [List.getElem_map] using hcomponent)

private theorem bc_bot_end_inv {Γ : BC.LftCtx} {τ out : BC.Ty}
    (h : (BC.Ty.bot τ).EndLifetimes D Γ out) :
    ∃ τ', out = .bot τ' ∧ BC.Compat D τ τ' := by
  cases h with
  | bot hsource hout hcompat =>
      injection hsource with hτ
      subst_vars
      exact ⟨_, rfl, hcompat⟩
  | _ => simp only [reduceCtorEq] at *

private theorem wls {Δ : BC.TyVarCtx} {P : BC.Ty → Prop} {τs : List BC.Ty}
    (h : ∀ τ ∈ τs, τ.WellFormed D Δ ∧ P τ) : ∀ τ ∈ τs, τ.WellFormed D Δ :=
  fun τ hτ => (h τ hτ).1

private theorem List.EndLifetimes.liftLatest (hD : D.WellFormed)
    (Ξ : BC.LftCtx) :
    ∀ (τ_f : BC.Ty) (τs : List BC.Ty) (τ' : BC.Ty),
      τ_f.WellFormed D Δ → (∀ τ ∈ τs, τ.WellFormed D Δ) →
      BC.Ty.EndLifetimes D Ξ
        (latestFuture τ_f τs) τ' →
      ∃ τ'_f τs',
        BC.Ty.EndLifetimes D Ξ τ_f τ'_f ∧
        List.Forall₂ (BC.Ty.EndLifetimes D Ξ) τs τs' ∧
        latestFuture τ'_f τs' = τ' := by
  intro τ_f τs
  induction τs generalizing τ_f with
  | nil =>
      intro τ' _ _ hend
      exact ⟨τ', [], hend, .nil, rfl⟩
  | cons τ τs ih =>
      intro τ' hlf hls hend
      obtain ⟨τ'', τs', hτ, hs, hlatest⟩ :=
        ih τ τ' (hls τ (by simp)) (fun x hx => hls x (by simp [hx])) hend
      obtain ⟨τ'_f, hf⟩ :=
        bc_end hD Ξ hlf
      exact ⟨τ'_f, τ'' :: τs', hf, .cons hτ hs,
        hlatest⟩

private theorem resLoan_ending_inv {Ξ : BC.LftCtx}
    {α β : Option BC.Lifetime} {p c f out : BC.Ty}
    (h : (BC.Ty.resLoan α p c β f).EndLifetimes D Ξ out) :
    ∃ p' c' f', out = .resLoan (BC.LftCtx.endLft Ξ α) p' c' (BC.LftCtx.endLft Ξ β) f' ∧
      p.EndLifetimes D Ξ p' ∧ c.EndLifetimes D Ξ c' ∧ f.EndLifetimes D Ξ f' := by
  cases h with
  | resLoan hs ho hα hβ hp hc hf =>
      injection hs with h1 h2 h3 h4 h5
      rw [BC.LftVar.monadLift_inj] at h1 h4
      subst_vars
      exact ⟨_, _, _, rfl, hp, hc, hf⟩
  | lit hs | var hs | tuple hs | adt hs | cons hs | mutBorrowDead hs
  | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs | mutLoanDead hs
  | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs | resBorrow hs
  | box hs | bot hs | symbolic hs | ifThenElse hs | fnPtr hs | variants hs => cases hs

private theorem resBorrow_ending_inv {Ξ : BC.LftCtx}
    {α β : Option BC.Lifetime} {p f out : BC.Ty}
    (h : (BC.Ty.resBorrow α p β f).EndLifetimes D Ξ out) :
    ∃ p' f', out = .resBorrow (BC.LftCtx.endLft Ξ α) p' (BC.LftCtx.endLft Ξ β) f' ∧
      p.EndLifetimes D Ξ p' ∧ f.EndLifetimes D Ξ f' := by
  cases h with
  | resBorrow hs ho hα hβ hp hf =>
      injection hs with h1 h2 h3 h4
      rw [BC.LftVar.monadLift_inj] at h1 h3
      subst_vars
      exact ⟨_, _, rfl, hp, hf⟩
  | lit hs | var hs | tuple hs | adt hs | cons hs | mutBorrowDead hs
  | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs | mutLoanDead hs
  | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs | resLoan hs
  | box hs | bot hs | symbolic hs | ifThenElse hs | fnPtr hs | variants hs => cases hs

private theorem symbolic_ending_inv {Ξ : BC.LftCtx}
    {s : SymbolicId} {l : BC.Literal.Ty} {out : BC.Ty}
    (h : (BC.Ty.symbolic s l).EndLifetimes D Ξ out) :
    out = .symbolic s l := by
  cases h with
  | symbolic hs ho => cases hs; exact ho
  | lit hs | var hs | tuple hs | adt hs | cons hs | mutBorrowDead hs
  | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs | mutLoanDead hs
  | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs | resLoan hs | resBorrow hs
  | box hs | bot hs | ifThenElse hs | fnPtr hs | variants hs => cases hs

private theorem conditional_ending_inv {Ξ : BC.LftCtx}
    {s : SymbolicId} {τ₀ τ₁ out : BC.Ty}
    (h : (BC.Ty.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ τ'₀ τ'₁, out = .ifThenElse s τ'₀ τ'₁ ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ₁.EndLifetimes D Ξ τ'₁ := by
  cases h with
  | ifThenElse hs ho h₀ h₁ =>
      injection hs
      subst_vars
      exact ⟨_, _, rfl, h₀, h₁⟩
  | lit hs | var hs | tuple hs | adt hs | cons hs | mutBorrowDead hs
  | mutBorrowLive hs | shrBorrowDead hs | shrBorrowLive hs | mutLoanDead hs
  | mutLoanLive hs | shrLoanDead hs | shrLoanLive hs | resLoan hs | resBorrow hs
  | box hs | bot hs | symbolic hs | fnPtr hs | variants hs => cases hs

set_option maxHeartbeats 1000000 in
/-- A *directed* version of `Value.EndLifetimes.exists`: given a BC ending
    `τ'` of `v.toBC`, build an LLBCα ending of `v` that converts to exactly
    `τ'`.

    `End-Bottom` and the `EndValue-Bottom` rules may replace a bottom
    annotation by any compatible type, so lifetime ending is not deterministic
    and an arbitrary LLBCα ending need not convert to the given `τ'`. The
    construction is still available — the bottom rules let the LLBCα ending
    store exactly the annotation the BC ending chose — but it has to be
    directed by `τ'`. -/
private theorem Value.EndLifetimes.existsToBC {Δ : TyVarCtx} (hD : D.WellFormed)
    (Ξ : BC.LftCtx) :
    ∀ (v : Value) (τ' : BC.Ty),
      v.WeakWellFormed D Δ → v.noLifetimeFor Ξ →
      BC.Ty.EndLifetimes D Ξ v.toBC τ' →
      ∃ v', v.EndLifetimes D Ξ v' ∧ v'.toBC = τ' := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    have keyVals : ∀ (xs : List Value) (ys : List BC.Ty),
        Values.WeakWellFormed D Δ xs →
        (∀ w ∈ xs, sizeOf w < n) →
        (∀ w ∈ xs, w.noLifetimeFor Ξ) →
        xs.length = ys.length →
        (∀ i (hi : i < xs.length) (hi' : i < ys.length),
          BC.Ty.EndLifetimes D Ξ xs[i].toBC ys[i]) →
        ∃ zs : List Value, xs.length = zs.length ∧
          (∀ i (hi : i < xs.length) (hi' : i < zs.length),
            Value.EndLifetimes D Ξ xs[i] zs[i]) ∧
          zs.map Value.toBC = ys := by
      intro xs
      induction xs with
      | nil =>
          intro ys _ _ _ hlen _
          cases ys with
          | nil => exact ⟨[], rfl, (fun i hi _ => absurd hi (by simp)), rfl⟩
          | cons => simp at hlen
      | cons w ws ihList =>
          intro ys hwxs hsmall hnones hlen hends
          cases ys with
          | nil => simp at hlen
          | cons σ σs =>
              simp only [List.length_cons, Nat.succ.injEq] at hlen
              obtain ⟨w', hw', hweq⟩ :=
                ih (sizeOf w) (hsmall w (by simp)) (v := w) rfl σ hwxs.1
                  (hnones w (by simp)) (hends 0 (by simp) (by simp))
              obtain ⟨zs, hzslen, hzs, hzseq⟩ :=
                ihList σs hwxs.2 (fun x hx => hsmall x (by simp [hx]))
                  (fun x hx => hnones x (by simp [hx])) hlen
                  (fun i hi hi' =>
                    hends (i + 1) (by simpa using hi) (by simpa using hi'))
              refine ⟨w' :: zs, by simp [hzslen], ?_,
                by simp [hweq, hzseq]⟩
              intro i hi hi'
              cases i with
              | zero => exact hw'
              | succ i =>
                  exact hzs i (by simpa using hi) (by simpa using hi')
    intro τ' hwf hnone hend
    cases v with
    | fnPtr f τs τ_fn τ_fn_0 =>
        simp only [Value.toBC] at hend
        obtain ⟨τ'₀, hτ₀⟩ := bc_end hD Ξ (t := τ_fn_0) (by obtain ⟨-, -, -, -, -, -, -, h0⟩ := hwf; exact h0)
        exact ⟨.fnPtr f (τs.map (BC.Ty.endDeadLifetimes Ξ)) τ' τ'₀,
          .fnPtr rfl rfl (by simp) (fun j hj => by simp) hend hτ₀,
          by simp only [Value.toBC]⟩
    | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
        simp only [Value.noLifetimeFor] at hnone
        cases res with
        | false =>
            cases vis with
            | false =>
                simp only [Value.toBC] at hend
                obtain ⟨f', ts', hf, hs, hlatest⟩ := List.EndLifetimes.liftLatest hD Ξ f ts τ' hwf.2.2.2.2.1 (wls hwf.2.2.2.2.2) hend
                obtain ⟨p', hp⟩ := bc_end hD Ξ hwf.2.2.2.1
                obtain ⟨c', hc⟩ := Value.EndLifetimes.exists hD Ξ c hwf.1
                exact ⟨.resLoan false ℓ α₀ α p' c' false β₀ β f' ts',
                  .resLoan rfl rfl hp hc hf hs.length_eq
                    (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)),
                  by simp [Value.toBC, hlatest]⟩
            | true =>
                simp only [Value.toBC] at hend
                obtain ⟨f'', hout, he⟩ := BC.Ty.EndLifetimes.mutLoan_inv hend
                rw [BC.LftCtx.endLft_eq_self (α := β) hnone.2.2.2.1] at hout
                subst hout
                obtain ⟨f', ts', hf, hs, hlatest⟩ := List.EndLifetimes.liftLatest hD Ξ f ts f'' hwf.2.2.2.2.1 (wls hwf.2.2.2.2.2) he
                obtain ⟨p', hp⟩ := bc_end hD Ξ hwf.2.2.2.1
                obtain ⟨c', hc⟩ := Value.EndLifetimes.exists hD Ξ c hwf.1
                exact ⟨.resLoan false ℓ α₀ α p' c' true β₀ β f' ts',
                  .resLoan rfl rfl hp hc hf hs.length_eq
                    (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)),
                  by simp [Value.toBC, hlatest]⟩
        | true =>
            simp only [Value.toBC] at hend
            obtain ⟨p', c'', f'', hout, hp, hc, hf⟩ := resLoan_ending_inv hend
            rw [BC.LftCtx.endLft_eq_self hnone.2.1,
              BC.LftCtx.endLft_eq_self (α := β) hnone.2.2.2.1] at hout
            subst hout
            obtain ⟨c', hc', heq⟩ := ih (sizeOf c) (by
              simp only [Value.resLoan.sizeOf_spec] at hsize; omega)
              (v := c) rfl c'' hwf.1 hnone.2.2.2.2 hc
            obtain ⟨f', ts', hf', hs, hlatest⟩ := List.EndLifetimes.liftLatest hD Ξ f ts f'' hwf.2.2.2.2.1 (wls hwf.2.2.2.2.2) hf
            exact ⟨.resLoan true ℓ α₀ α p' c' vis β₀ β f' ts',
              .resLoan rfl rfl hp hc' hf' hs.length_eq
                (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)),
              by simp [Value.toBC, heq, hlatest]⟩
    | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
        simp only [Value.noLifetimeFor] at hnone
        obtain ⟨f₀', hf₀⟩ := bc_end hD Ξ hwf.2.2.2.2.1
        cases res_b with
        | false =>
            simp only [Value.toBC] at hend
            obtain ⟨f', p'', hout, hf, hp⟩ := BC.Ty.EndLifetimes.mutBorrow_inv hend
            rw [BC.LftCtx.endLft_eq_self hnone.2.2.2] at hout
            subst hout
            obtain ⟨p', ts', hp', hs, hlatest⟩ := List.EndLifetimes.liftLatest hD Ξ p ts p'' hwf.2.1 (wls hwf.2.2.2.2.2) hp
            exact ⟨.resBorrow false ℓ α₀ α p' ts' β₀ β f₀' f',
              .resBorrow rfl rfl hp' hs.length_eq
                (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)) hf₀ hf,
              by simp [Value.toBC, hlatest]⟩
        | true =>
            simp only [Value.toBC] at hend
            obtain ⟨p'', f', hout, hp, hf⟩ := resBorrow_ending_inv (α := some _) hend
            rw [BC.LftCtx.endLft_eq_self (α := some α) (BC.LftValid_some.mpr hnone.2.1),
              BC.LftCtx.endLft_eq_self hnone.2.2.2] at hout
            subst hout
            obtain ⟨p', ts', hp', hs, hlatest⟩ := List.EndLifetimes.liftLatest hD Ξ p ts p'' hwf.2.1 (wls hwf.2.2.2.2.2) hp
            exact ⟨.resBorrow true ℓ α₀ α p' ts' β₀ β f₀' f',
              .resBorrow rfl rfl hp' hs.length_eq
                (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)) hf₀ hf,
              by simp [Value.toBC, hlatest]⟩
    | activatedResLoan α p c β f v =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨p', c', f', hout, hp, hc, hf⟩ := resLoan_ending_inv hend
        rw [BC.LftCtx.endLft_eq_self hnone.1, BC.LftCtx.endLft_eq_self hnone.2.1] at hout
        subst hout
        obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf.2.1
        exact ⟨.activatedResLoan α p' c' β f' v',
          .activatedResLoan rfl rfl hp hc hf hv, by simp [Value.toBC]⟩
    | activatedResBorrow α p β f v =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨p', f', hout, hp, hf⟩ := resBorrow_ending_inv hend
        rw [BC.LftCtx.endLft_eq_self hnone.1, BC.LftCtx.endLft_eq_self hnone.2.1] at hout
        subst hout
        obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf.2.1
        exact ⟨.activatedResBorrow α p' β f' v',
          .activatedResBorrow rfl rfl hp hf hv, by simp [Value.toBC]⟩
    | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
        simp only [Value.noLifetimeFor] at hnone
        obtain ⟨c', hc⟩ := Value.EndLifetimes.exists hD Ξ c hwf.1
        cases vis with
        | false =>
            simp only [Value.toBC] at hend
            obtain ⟨f', ts', hf, hs, hlatest⟩ := List.EndLifetimes.liftLatest hD Ξ f ts τ' hwf.2.1 (wls hwf.2.2) hend
            exact ⟨.cyclicResLoan false ℓ (BC.LftSet.validIn Ξ Α_c) β₀ β f' ts' c',
              .cyclicResLoan rfl rfl hf hs.length_eq
                (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)) hc,
              by simp [Value.toBC, hlatest]⟩
        | true =>
            simp only [Value.toBC] at hend
            obtain ⟨f'', hout, he⟩ := BC.Ty.EndLifetimes.mutLoan_inv (α := some _) hend
            rw [BC.LftCtx.endLft_eq_self (α := some β) (BC.LftValid_some.mpr hnone.2.1)] at hout
            subst hout
            obtain ⟨f', ts', hf, hs, hlatest⟩ := List.EndLifetimes.liftLatest hD Ξ f ts f'' hwf.2.1 (wls hwf.2.2) he
            exact ⟨.cyclicResLoan true ℓ (BC.LftSet.validIn Ξ Α_c) β₀ β f' ts' c',
              .cyclicResLoan rfl rfl hf hs.length_eq
                (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)) hc,
              by simp [Value.toBC, hlatest]⟩
    | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
        simp only [Value.noLifetimeFor] at hnone
        obtain ⟨f₀', hf₀⟩ := bc_end hD Ξ hwf.2.2.2.1
        simp only [Value.toBC] at hend
        obtain ⟨f', p'', hout, hf, hp⟩ := BC.Ty.EndLifetimes.mutBorrow_inv hend
        rw [BC.LftCtx.endLft_eq_self hnone.2] at hout
        subst hout
        obtain ⟨p', ts', hp', hs, hlatest⟩ := List.EndLifetimes.liftLatest hD Ξ p ts p'' hwf.2.2.2.2.1 (wls hwf.2.2.2.2.2) hp
        exact ⟨.cyclicResBorrow ℓ (BC.LftSet.validIn Ξ Α_c) β₀ β f₀' f' p' ts',
          .cyclicResBorrow rfl rfl hp' hs.length_eq
            (fun i hi => hs.get hi (by simpa only [← hs.length_eq] using hi)) hf₀ hf,
          by simp [Value.toBC, hlatest]⟩
    | lit q lv =>
        refine ⟨.lit q lv, .lit rfl rfl, ?_⟩
        cases q with
        | none =>
            simp only [Value.toBC] at hend ⊢
            exact (BC.Ty.EndLifetimes.lit_inv hend).symm
        | some tag =>
            rcases tag with ⟨s, vis⟩
            cases vis with
            | false =>
                simp only [Value.toBC] at hend ⊢
                exact (BC.Ty.EndLifetimes.lit_inv hend).symm
            | true =>
                simp only [Value.toBC] at hend ⊢
                exact (symbolic_ending_inv hend).symm
    | ifThenElse s b inner τ_i_0 τ =>
        simp only [Value.noLifetimeFor] at hnone
        have hsz : sizeOf inner < n := by
          simp only [Value.ifThenElse.sizeOf_spec] at hsize
          omega
        cases b with
        | true =>
            simp only [Value.toBC, ↓reduceIte] at hend
            obtain ⟨τ'₀, τ'₁, hout, h₀, h₁⟩ := conditional_ending_inv hend
            obtain ⟨inner', hi, he⟩ :=
              ih (sizeOf inner) hsz (v := inner) rfl τ'₀ hwf.1 hnone h₀
            obtain ⟨τ'_i_0, hpin⟩ := bc_end hD Ξ hwf.2.2.2.2
            refine ⟨.ifThenElse s true inner' τ'_i_0 τ'₁, .ifThenElse rfl rfl hi hpin h₁, ?_⟩
            simp only [Value.toBC, ↓reduceIte, he, hout]
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hend
            obtain ⟨τ'₀, τ'₁, hout, h₀, h₁⟩ := conditional_ending_inv hend
            obtain ⟨inner', hi, he⟩ :=
              ih (sizeOf inner) hsz (v := inner) rfl τ'₁ hwf.1 hnone h₁
            obtain ⟨τ'_i_0, hpin⟩ := bc_end hD Ξ hwf.2.2.2.2
            refine ⟨.ifThenElse s false inner' τ'_i_0 τ'₀, .ifThenElse rfl rfl hi hpin h₀, ?_⟩
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, he, hout]
    | var name inner =>
        simp only [Value.toBC] at hend
        obtain ⟨ty, hl, ht, hc, hwInner⟩ := hwf
        obtain ⟨w, hw⟩ := Value.EndLifetimes.exists hD Ξ inner hwInner
        exact ⟨.var name w, .var rfl rfl hw,
          by simp [Value.toBC, BC.Ty.EndLifetimes.var_inv hend]⟩
    | tuple vs =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨τe, hout, hlen, hends⟩ :=
          BC.Ty.EndLifetimes.tuple_inv hend
        subst hout
        obtain ⟨zs, hzslen, hzs, hzseq⟩ :=
          keyVals vs τe hwf
            (fun w hw => by
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
              have hlt := Value.getElem_size_lt vs i hi
              omega)
            hnone (by simpa using hlen)
            (fun i hi hi' => by
              have := hends i (by simpa using hi)
              simpa only [List.getElem_map] using this)
        exact ⟨.tuple zs,
          .tuple rfl rfl hzslen (fun i hi => hzs i hi (by omega)),
          by simp [Value.toBC, hzseq]⟩
    | mutLoan vis ℓ α₀ α τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        cases vis with
        | true =>
            /- `toBC`'s visible-ML case: the BC image is the loan wrapper, so the BC
               ending is inverted through the BC mutable-loan rule first. -/
            simp only [Value.toBC] at hend
            obtain ⟨σ', hout, hinner⟩ :=
              BC.Ty.EndLifetimes.mutLoan_inv (α := some _) hend
            rw [BC.LftCtx.endLft_eq_self (α := some α) (BC.LftValid_some.mpr hnone.2)] at hout
            subst hout
            obtain ⟨τ'_f, τs', hf, hs2, hlatest⟩ :=
              List.EndLifetimes.liftLatest hD Ξ τ_f τs σ' hwf.1 (wls hwf.2) hinner
            refine ⟨.mutLoan true ℓ α₀ α τ'_f τs',
              .mutLoan rfl rfl hf hs2.length_eq (fun i hi => ?_),
              by simp [Value.toBC, hlatest]⟩
            have hi' : i < τs'.length := by
              rw [← hs2.length_eq]; exact hi
            simpa only [List.get_eq_getElem] using hs2.get hi hi'
        | false =>
            /- `toBC`'s hidden-ML case: the BC image is the latest future view itself,
               so the given BC ending already is an ending of that view. -/
            simp only [Value.toBC] at hend
            obtain ⟨τ'_f, τs', hf, hs2, hlatest⟩ :=
              List.EndLifetimes.liftLatest hD Ξ τ_f τs τ' hwf.1 (wls hwf.2) hend
            refine ⟨.mutLoan false ℓ α₀ α τ'_f τs',
              .mutLoan rfl rfl hf hs2.length_eq (fun i hi => ?_),
              by simp [Value.toBC, hlatest]⟩
            have hi' : i < τs'.length := by
              rw [← hs2.length_eq]; exact hi
            simpa only [List.get_eq_getElem] using hs2.get hi hi'
    | mutBorrow ℓ α₀ α τ_p_0 τ_p current =>
        simp only [Value.noLifetimeFor] at hnone
        obtain ⟨τ'_p_0, hp₀⟩ := bc_end hD Ξ hwf.2.2.2.2
        simp only [Value.toBC] at hend
        obtain ⟨τ'_p, τ'_c, hout, hp, hc⟩ :=
          BC.Ty.EndLifetimes.mutBorrow_inv hend
        rw [BC.LftCtx.endLft_eq_self (α := α) hnone.2.1] at hout
        subst hout
        obtain ⟨w, hw, hweq⟩ :=
          ih (sizeOf current) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) (v := current) rfl τ'_c hwf.2.1 hnone.2.2 hc
        exact ⟨.mutBorrow ℓ α₀ α τ'_p_0 τ'_p w,
          .mutBorrow rfl rfl hp₀ hp hw,
          by simp [Value.toBC, hweq]⟩
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
        have hbase := hwf.deadMutBorrow_base
        have hα : BC.LftCtx.endLft Ξ α = α := by
          cases ov with
          | none =>
              simp only [Value.noLifetimeFor] at hnone
              exact BC.LftCtx.endLft_eq_self hnone
          | some v =>
              simp only [Value.noLifetimeFor] at hnone
              exact BC.LftCtx.endLft_eq_self hnone.1
        have hend' : BC.Ty.EndLifetimes D Ξ (.mutBorrow α τ_p τ_c) τ' := by
          cases ov with
          | none => simpa only [Value.toBC] using hend
          | some v => simpa only [Value.toBC] using hend
        obtain ⟨τ'_p, τ'_c, hout, hp, hc⟩ :=
          BC.Ty.EndLifetimes.mutBorrow_inv hend'
        rw [hα] at hout
        subst hout
        obtain ⟨τ'_p_0, hp₀⟩ := bc_end hD Ξ hbase.2.2.2.2.1
        obtain ⟨τ'_c_0, hc₀⟩ := bc_end hD Ξ hbase.2.2.2.2.2.2
        cases ov with
        | none =>
            exact ⟨.deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c none,
              .deadMutBorrowNone rfl rfl hp₀ hp hc₀ hc,
              by simp [Value.toBC]⟩
        | some v =>
            obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf.2.2.2.2.2.2.2.2
            exact ⟨.deadMutBorrow α τ'_p_0 τ'_p τ'_c_0 τ'_c (some v'),
              .deadMutBorrowSome rfl rfl hp₀ hp hc₀ hc hv,
              by simp [Value.toBC]⟩
    | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        cases vis with
        | true =>
            simp only [Value.toBC] at hend
            obtain ⟨σ', hout, hinner⟩ :=
              BC.Ty.EndLifetimes.mutLoan_inv hend
            rw [BC.LftCtx.endLft_eq_self hnone] at hout
            subst hout
            obtain ⟨τ'_f, τs', hf, hs2, hlatest⟩ :=
              List.EndLifetimes.liftLatest hD Ξ τ_f τs σ' hwf.1 (wls hwf.2) hinner
            refine ⟨.cyclicMutLoan true ℓ (BC.LftSet.validIn Ξ Α_c) α τ'_f τs',
              .cyclicMutLoan rfl rfl hf hs2.length_eq (fun i hi => ?_),
              by simp [Value.toBC, hlatest]⟩
            have hi' : i < τs'.length := by
              rw [← hs2.length_eq]; exact hi
            simpa only [List.get_eq_getElem] using hs2.get hi hi'
        | false =>
            simp only [Value.toBC] at hend
            obtain ⟨τ'_f, τs', hf, hs2, hlatest⟩ :=
              List.EndLifetimes.liftLatest hD Ξ τ_f τs τ' hwf.1 (wls hwf.2) hend
            refine ⟨.cyclicMutLoan false ℓ (BC.LftSet.validIn Ξ Α_c) α τ'_f τs',
              .cyclicMutLoan rfl rfl hf hs2.length_eq (fun i hi => ?_),
              by simp [Value.toBC, hlatest]⟩
            have hi' : i < τs'.length := by
              rw [← hs2.length_eq]; exact hi
            simpa only [List.get_eq_getElem] using hs2.get hi hi'
    | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c current =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨τ'_p, τ'_c, hout, hp, hc⟩ :=
          BC.Ty.EndLifetimes.mutBorrow_inv hend
        rw [BC.LftCtx.endLft_eq_self hnone.1] at hout
        subst hout
        obtain ⟨w, hw⟩ := Value.EndLifetimes.exists hD Ξ current hwf.2.2.1
        obtain ⟨τ'_p_0, hp₀⟩ := bc_end hD Ξ hwf.2.2.2.2.2.2.1
        obtain ⟨τ'_c_0, hc₀⟩ := bc_end hD Ξ hwf.2.2.2.2.2.2.2.2
        exact ⟨.cyclicMutBorrow ℓ (BC.LftSet.validIn Ξ Α_c) β τ'_p_0 τ'_p τ'_c_0 τ'_c w,
          .cyclicMutBorrow rfl rfl hp₀ hp hc₀ hc hw,
          by simp [Value.toBC]⟩
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current =>
        simp only [Value.toBC] at hend
        obtain ⟨τ'_p, τ'_c, hout, hp, hc⟩ :=
          BC.Ty.EndLifetimes.mutBorrow_inv hend
        have hβ : BC.LftCtx.endLft Ξ β_c = β_c := by
          simp only [Value.noLifetimeFor] at hnone
          exact BC.LftCtx.endLft_eq_self hnone.2.1
        rw [hβ] at hout
        subst hout
        obtain ⟨w, hw⟩ := Value.EndLifetimes.exists hD Ξ current hwf.2.2.1
        obtain ⟨τ'_p_0, hp₀⟩ := bc_end hD Ξ hwf.2.2.2.2.2.2
        exact ⟨.pinnedMutBorrow ℓ α₀ β_c τ'_p_0 τ'_p τ'_c w,
          .pinnedMutBorrow rfl rfl hp₀ hp hc hw,
          by simp [Value.toBC]⟩
    | virtualMutLoan α₀ α current τ_f τs =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨σ', hout, hinner⟩ :=
          BC.Ty.EndLifetimes.mutLoan_inv (α := some _) hend
        rw [BC.LftCtx.endLft_eq_self (α := some α) (BC.LftValid_some.mpr hnone.2.1)] at hout
        subst hout
        obtain ⟨τ'_f, τs', hf, hs2, hlatest⟩ :=
          List.EndLifetimes.liftLatest hD Ξ τ_f τs σ' hwf.2.2.1 (wls hwf.2.2.2) hinner
        obtain ⟨w, hw⟩ := Value.EndLifetimes.exists hD Ξ current hwf.1
        refine ⟨.virtualMutLoan α₀ α w τ'_f τs',
          .virtualMutLoan rfl rfl hw hf hs2.length_eq
            (fun i hi => ?_),
          by simp [Value.toBC, hlatest]⟩
        have hi' : i < τs'.length := by
          rw [← hs2.length_eq]; exact hi
        simpa only [List.get_eq_getElem] using hs2.get hi hi'
    | fakeMutLoan α current =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨σ', hout, hinner⟩ :=
          BC.Ty.EndLifetimes.mutLoan_inv hend
        rw [BC.LftCtx.endLft_eq_self hnone.1] at hout
        subst hout
        obtain ⟨w, hw, hweq⟩ :=
          ih (sizeOf current) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) (v := current) rfl σ' hwf hnone.2 hinner
        exact ⟨.fakeMutLoan α w, .fakeMutLoan rfl rfl hw,
          by simp [Value.toBC, hweq]⟩
    | shrLoan vis ℓ α current =>
        simp only [Value.noLifetimeFor] at hnone
        have hsz : sizeOf current < n := by
          simp only [Value.shrLoan.sizeOf_spec] at hsize
          omega
        cases vis with
        | true =>
            /- `toBC`'s visible-SL case: BC sees the loan wrapper, so the given BC
               ending must itself be a shared-loan ending. -/
            simp only [Value.toBC] at hend
            obtain ⟨σ', hout, hinner⟩ :=
              BC.Ty.EndLifetimes.shrLoan_inv hend
            rw [BC.LftCtx.endLft_eq_self hnone.1] at hout
            subst hout
            obtain ⟨w, hw, hweq⟩ :=
              ih (sizeOf current) hsz (v := current) rfl σ' hwf hnone.2 hinner
            exact ⟨.shrLoan true ℓ α w, .shrLoan rfl rfl hw,
              by simp [Value.toBC, hweq]⟩
        | false =>
            /- `toBC`'s hidden-SL case: BC does not see the loan at all, so the
               given BC ending is already an ending of the inner value's image. -/
            simp only [Value.toBC] at hend
            obtain ⟨w, hw, hweq⟩ :=
              ih (sizeOf current) hsz (v := current) rfl τ' hwf hnone.2 hend
            exact ⟨.shrLoan false ℓ α w, .shrLoan rfl rfl hw,
              by simp [Value.toBC, hweq]⟩
    | shrBorrow ℓ α₀ τ₀ α τ =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨σ', hout, hinner⟩ :=
          BC.Ty.EndLifetimes.shrBorrow_inv hend
        rw [BC.LftCtx.endLft_eq_self hnone.2] at hout
        subst hout
        obtain ⟨τ'₀, h₀⟩ :=
          bc_end hD Ξ hwf.2.1
        exact ⟨.shrBorrow ℓ α₀ τ'₀ α σ',
          .shrBorrow rfl rfl h₀ hinner,
          by simp [Value.toBC]⟩
    | deadShrBorrow α τ₀ τ ov =>
        have hbase := hwf.deadShrBorrow_base
        have hα : BC.LftCtx.endLft Ξ α = α := by
          cases ov with
          | none =>
              simp only [Value.noLifetimeFor] at hnone
              exact BC.LftCtx.endLft_eq_self hnone
          | some v =>
              simp only [Value.noLifetimeFor] at hnone
              exact BC.LftCtx.endLft_eq_self hnone.1
        have hend' : BC.Ty.EndLifetimes D Ξ (.shrBorrow α τ) τ' := by
          cases ov with
          | none => simpa only [Value.toBC] using hend
          | some v => simpa only [Value.toBC] using hend
        obtain ⟨σ', hout, hinner⟩ :=
          BC.Ty.EndLifetimes.shrBorrow_inv hend'
        rw [hα] at hout
        subst hout
        obtain ⟨τ'₀, h₀⟩ := bc_end hD Ξ hbase.2.2
        cases ov with
        | none =>
            exact ⟨.deadShrBorrow α τ'₀ σ' none,
              .deadShrBorrowNone rfl rfl h₀ hinner,
              by simp [Value.toBC]⟩
        | some v =>
            obtain ⟨v', hv⟩ := Value.EndLifetimes.exists hD Ξ v hwf.2.2.2.2
            exact ⟨.deadShrBorrow α τ'₀ σ' (some v'),
              .deadShrBorrowSome rfl rfl h₀ hinner hv,
              by simp [Value.toBC]⟩
    | box current =>
        simp only [Value.noLifetimeFor] at hnone
        simp only [Value.toBC] at hend
        obtain ⟨σ', hout, hinner⟩ :=
          BC.Ty.EndLifetimes.box_inv hend
        subst hout
        obtain ⟨w, hw, hweq⟩ :=
          ih (sizeOf current) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) (v := current) rfl σ' hwf hnone hinner
        exact ⟨.box w, .box rfl rfl hw,
          by simp [Value.toBC, hweq]⟩
    | bot inner τ =>
        simp only [Value.toBC] at hend
        obtain ⟨τ'₀, hout, hcompat⟩ := bc_bot_end_inv hend
        subst hout
        cases inner with
        | none =>
            exact ⟨.bot none τ'₀, .botNone rfl rfl hcompat,
              by simp [Value.toBC]⟩
        | some current =>
            obtain ⟨w, hw⟩ :=
              Value.EndLifetimes.exists hD Ξ current hwf.2.1
            exact ⟨.bot (some w) τ'₀,
              .botSome rfl rfl hw hcompat,
              by simp [Value.toBC]⟩
    | adt T m cons αs τs vs ηs ζ φ =>
        simp only [Value.noLifetimeFor] at hnone
        have hsmall : ∀ w ∈ vs, sizeOf w < n := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.adt.sizeOf_spec] at hsize
          omega
        obtain ⟨Td, hd, hshape, hα, -, -, hcons, -⟩ := hwf.1
        cases cons with
        | true =>
            have hn := hshape.mp rfl
            subst αs
            obtain ⟨rfl, rfl, rfl⟩ := hcons rfl
            simp only [Value.toBC] at hend
            obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendsτ, hendsυ⟩ :=
              BC.Ty.EndLifetimes.cons_inv hend
            subst hout
            obtain ⟨zs, hzslen, hzs, hzseq⟩ :=
              keyVals vs υe hwf.2.1 hsmall hnone (by simpa using hlenυ)
                (fun i hi hi' => by
                  have := hendsυ i (by simpa using hi)
                  simpa only [List.getElem_map] using this)
            exact ⟨.adt T m true none τe zs [] none false,
              .cons rfl rfl hlenτ hendsτ hzslen
                (fun k hk => hzs k hk (by omega)),
              by simp [Value.toBC, hzseq]⟩
        | false =>
            have hsome : ∃ lfts, αs = some lfts := by
              cases αs with
              | none => simp at hshape
              | some lfts => exact ⟨lfts, rfl⟩
            obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
            obtain ⟨θ'₀, hθ⟩ := bc_end hD Ξ (hα lfts θ₀ rfl).2.2.1
            simp only [Value.toBC, coeLft_eq_map] at hend
            obtain ⟨τe, hout, hlenτ, hendsτ⟩ :=
              BC.Ty.EndLifetimes.adt_inv hend
            subst hout
            obtain ⟨zs, hzs⟩ :=
              Values.EndLifetimes.existsList hD Ξ vs hwf.2.1
            refine ⟨.adt T m false (some (lfts.map Ξ.endLft, θ'₀)) τe zs ηs (Ξ.endLft ζ) φ,
              .adt rfl rfl (by simp) (fun i hi => by simp) hlenτ hendsτ hθ hzs.length_eq
                (fun k hk => by
                  have hk' : k < zs.length := by
                    rw [← hzs.length_eq]; exact hk
                  simpa only [List.get_eq_getElem] using hzs.get hk hk') rfl, ?_⟩
            simp only [Value.toBC, coeLft_eq_map, BC.endLftArgs]
    | variants T m τs vs V =>
        simp only [Value.noLifetimeFor] at hnone
        have hsmall : ∀ w ∈ vs, sizeOf w < n := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
          have hlt := Values.getElem_sizeOf_lt vs i hi
          simp only [Value.variants.sizeOf_spec] at hsize
          omega
        obtain ⟨T_d, hd, hm, hV, -⟩ := hwf.2.1
        obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ :=
          BC.Ty.WellFormedL.variants_iff.mp hV.toL
        obtain rfl := hd.unique hd'
        rw [List.length_set] at hlenV
        simp only [Value.toBC] at hend
        obtain ⟨τe, W, hout, hlenτ, hτe, -, hnoneVW, hlenυ, hendsυ⟩ :=
          BC.Ty.EndLifetimes.variants_inv hend
        subst hout
        have hlkV : BC.Variants.lookup (V.set m (some (vs.map Value.toBC))) m =
            some (vs.map Value.toBC) := by
          simp [BC.Variants.lookup, show m < V.length by omega]
        obtain ⟨ws, hws⟩ : ∃ ws, BC.Variants.lookup W m = some ws := by
          cases hW : BC.Variants.lookup W m with
          | none =>
              have := (hnoneVW m).mpr hW
              rw [hlkV] at this
              cases this
          | some ws => exact ⟨ws, rfl⟩
        obtain ⟨zs, hzslen, hzs, hzseq⟩ :=
          keyVals vs ws hwf.2.2 hsmall hnone (by simpa using hlenυ m _ _ hlkV hws)
            (fun i hi hi' => by
              have := hendsυ m _ _ hlkV hws i (by simpa using hi) hi'
              simpa only [List.getElem_map] using this)
        have hendV : (BC.Ty.variants T τs V).EndLifetimes D Ξ
            (.variants T τe (W.set m none)) := by
          have h := hend.variants_set_none m
          rwa [List.set_set, BC.Variants.set_none_of_lookup_none hwf.1] at h
        refine ⟨.variants T m τe zs (W.set m none),
          .variants rfl rfl hzslen (fun k hk => hzs k hk (by omega)) hendV, ?_⟩
        simp only [Value.toBC, hzseq, List.set_set, BC.Variants.set_of_lookup_some hws]

private theorem Value.endLifetimes_lift {Δ : TyVarCtx} (hD : D.WellFormed)
    (Ξ : BC.LftCtx) :
    ∀ (v : Value) (τ' : BC.Ty),
      v.WeakWellFormed D Δ →
      v.noLifetimeFor Ξ →
      v.toBC.EndLifetimes D Ξ τ' →
      ∃ v', v.EndLifetimes D Ξ v' ∧ v'.toBC = τ' := by
  intro v τ' hwf hnone hend
  obtain ⟨v', hendv, heq⟩ :=
    Value.EndLifetimes.existsToBC hD Ξ v τ' hwf hnone hend
  exact ⟨v', hendv, heq⟩

/-- A structurally well-formed list of environment elements has an ending image, in any
    context `Ξ'`, including bindings outside the current frame that BC does not see. -/
private theorem Env.endLifetimes_exists {Δ : TyVarCtx} (hD : D.WellFormed) (Ξ' : BC.LftCtx) :
    ∀ el : List EnvElem,
      (∀ p ∈ (Env.mk el ∅).bindings, p.2.WeakWellFormed D Δ) →
      ∃ el', (Env.mk el ∅).frames = (Env.mk el' ∅).frames ∧
        List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ' p.2 p'.2)
          (Env.mk el ∅).bindings (Env.mk el' ∅).bindings := by
  intro el
  induction el with
  | nil => intro _; exact ⟨[], rfl, .nil⟩
  | cons e rest ih =>
      intro hwf
      have hrestWf : ∀ p ∈ (Env.mk rest ∅).bindings, p.2.WeakWellFormed D Δ := by
        intro p hp
        apply hwf p
        cases e with
        | frame => simpa [Env.bindings] using hp
        | binding b v => simpa [Env.bindings] using Or.inr hp
      obtain ⟨rest', hrest⟩ := ih hrestWf
      cases e with
      | frame =>
          exact ⟨.frame :: rest',
            congrArg (fun l => true :: l) hrest.1, hrest.2⟩
      | binding b v =>
          obtain ⟨v', hv'⟩ := Value.EndLifetimes.exists hD Ξ' v (hwf (b, v) (by simp [Env.bindings]))
          exact ⟨.binding b v' :: rest',
            congrArg (fun l => false :: l) hrest.1,
            .cons ⟨rfl, hv'⟩ hrest.2⟩

/-- The exact BC ending of the current frame, moved to a context `Ξ'` that ends the
    BC views of its named bindings as `Ξ` does, lifts to an ending in `Ξ'` of the whole
    list of environment elements. -/
private theorem Env.endLifetimes_lift_elems {Δ : TyVarCtx} (hD : D.WellFormed)
    {Ξ Ξ' : BC.LftCtx} :
    ∀ (elems : List EnvElem) (bindings_r : List (String × BC.Ty)),
      (∀ p ∈ (Env.mk elems ∅).bindings, p.2.WeakWellFormed D Δ) →
      (∀ p ∈ (Env.mk elems ∅).bindings, p.2.noLifetimeFor Ξ') →
      (∀ x v τ', (BC.Binder.named x, v) ∈ (Env.mk elems ∅).curFrame.bindings →
        BC.Ty.EndLifetimes D Ξ v.toBC τ' → BC.Ty.EndLifetimes D Ξ' v.toBC τ') →
      List.Forall₂ (fun p p' => p.1 = p'.1 ∧ BC.Ty.EndLifetimes D Ξ p.2 p'.2)
        (bindingsToBC (Env.mk elems ∅).curFrame.bindings) bindings_r →
      ∃ elems', ((Env.mk elems ∅).frames = (Env.mk elems' ∅).frames ∧
          List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ' p.2 p'.2)
            (Env.mk elems ∅).bindings (Env.mk elems' ∅).bindings) ∧
        bindingsToBC (Env.mk elems' ∅).curFrame.bindings = bindings_r := by
  intro elems
  induction elems with
  | nil =>
      intro bindings_r _ _ _ hend
      change List.Forall₂ _ [] bindings_r at hend
      cases hend
      exact ⟨[], ⟨rfl, .nil⟩, rfl⟩
  | cons e rest ih =>
      intro bindings_r hwf hnone htr hend
      cases e with
      | frame =>
          change List.Forall₂ _ [] bindings_r at hend
          cases hend
          obtain ⟨rest', hrest⟩ :=
            Env.endLifetimes_exists (D := D) hD Ξ' rest (by simpa [Env.bindings] using hwf)
          exact ⟨.frame :: rest',
            ⟨congrArg (fun l => true :: l) hrest.1, hrest.2⟩, rfl⟩
      | binding b v =>
          have hvWf : v.WeakWellFormed D Δ := hwf (b, v) (by simp [Env.bindings])
          have hrestWf : ∀ p ∈ (Env.mk rest ∅).bindings, p.2.WeakWellFormed D Δ := by
            intro p hp
            exact hwf p (by simpa [Env.bindings] using Or.inr hp)
          have hv : v.noLifetimeFor Ξ' := hnone (b, v) (by simp [Env.bindings])
          have hps : ∀ p ∈ (Env.mk rest ∅).bindings, p.2.noLifetimeFor Ξ' := by
            intro p hp
            exact hnone p (by simpa [Env.bindings] using Or.inr hp)
          have htrRest : ∀ x w τ', (BC.Binder.named x, w) ∈ (Env.mk rest ∅).curFrame.bindings →
              BC.Ty.EndLifetimes D Ξ w.toBC τ' → BC.Ty.EndLifetimes D Ξ' w.toBC τ' := by
            intro x w τ' hm he
            exact htr x w τ' (by simpa [Env.curFrame, Env.bindings] using Or.inr hm) he
          cases b with
          | anon =>
              have hend' : List.Forall₂
                  (fun p p' => p.1 = p'.1 ∧ BC.Ty.EndLifetimes D Ξ p.2 p'.2)
                  (bindingsToBC (Env.mk rest ∅).curFrame.bindings) bindings_r := by
                simpa [Env.curFrame, Env.bindings, bindingsToBC] using hend
              obtain ⟨rest', hrest, hto⟩ := ih bindings_r hrestWf hps htrRest hend'
              obtain ⟨v', hv'⟩ := Value.EndLifetimes.exists hD Ξ' v hvWf
              refine ⟨.binding .anon v' :: rest', ?_, ?_⟩
              · exact ⟨congrArg (fun l => false :: l) hrest.1,
                  .cons ⟨rfl, hv'⟩ hrest.2⟩
              · simpa [Env.curFrame, Env.bindings, bindingsToBC] using hto
          | named x =>
              change List.Forall₂ _
                ((x, v.toBC) :: bindingsToBC (Env.mk rest ∅).curFrame.bindings)
                bindings_r at hend
              cases hend with
              | cons hhead htail =>
                  rename_i p_r bindings_r'
                  obtain ⟨x', τ'⟩ := p_r
                  obtain ⟨hx, hvalue⟩ := hhead
                  have hx' : x = x' := by simpa using hx
                  subst x'
                  have hvalue' : BC.Ty.EndLifetimes D Ξ' v.toBC τ' :=
                    htr x v τ' (by simp only [Env.curFrame_cons_binding,
                      Env.bindings_cons_binding, List.mem_cons, true_or]) hvalue
                  obtain ⟨v', hv', hto_v'⟩ :=
                    Value.endLifetimes_lift hD Ξ' v τ' hvWf hv hvalue'
                  obtain ⟨rest', hrest, hto⟩ := ih bindings_r' hrestWf hps htrRest htail
                  refine ⟨.binding (.named x) v' :: rest', ?_, ?_⟩
                  · exact ⟨congrArg (fun l => false :: l) hrest.1,
                      .cons ⟨rfl, hv'⟩ hrest.2⟩
                  · simp only [Env.curFrame_cons_binding,
                      Env.bindings_cons_binding, bindingsToBC,
                      List.filterMap_cons]
                    rw [hto_v']
                    exact congrArg (fun tail => (x, τ') :: tail) hto

/-- Lift the exact BC ending, using hereditary structural WF also for hidden
    and out-of-frame values. Raw malformed ADTs need not admit an ending. The
    environment is ended in `Ξ ∪ {hidden(Ω), ∅}`; the BC views of the named bindings
    avoid the hidden lifetimes (`hidden_wf`), so they end there as in `Ξ`. -/
theorem Env.endLifetimes_lift {Δ : TyVarCtx}
    {Ξ : BC.LftCtx}
    {Ω : Env} {Ω'_r : BC.Env}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hnone : Ω.noLifetimeFor Ξ)
    (hvis : ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings →
      Ω.hidden.toFinset ∩ v.toBC.lifetimes = ∅)
    (hend : BC.Env.EndLifetimes D Ξ Ω.toBC Ω'_r)
    (hD : D.WellFormed := by assumption) :
    ∃ Ω', Env.EndLifetimes D Ξ Ω Ω' ∧
      Ω'.toBC = Ω'_r := by
  have htr : ∀ x v τ', (BC.Binder.named x, v) ∈ Ω.curFrame.bindings →
      BC.Ty.EndLifetimes D Ξ v.toBC τ' →
      BC.Ty.EndLifetimes D (Ξ.extend Ω.hidden []) v.toBC τ' := by
    intro x v τ' hm he
    have hdisj := hvis x v (Env.mem_bindings_of_mem_curFrame hm)
    refine BC.Ty.EndLifetimes.congr_agree hD _ he
      (hwf _ (Env.mem_bindings_of_mem_curFrame hm)).toBCWF.toLayout (fun a ha => ?_)
    have hna : a ∉ Ω.hidden := fun h =>
      (Finset.eq_empty_iff_forall_notMem.mp hdisj a)
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h, ha⟩)
    rw [BC.LftCtx.extend_nil_live]
    exact ⟨Or.inl, fun h => h.resolve_right hna⟩
  cases Ω with
  | mk elems U =>
      cases Ω'_r with
      | mk bindings_r =>
        obtain ⟨elems', hbindings, hto⟩ :=
          Env.endLifetimes_lift_elems (D := D) hD elems bindings_r hwf
            (fun p hp => Value.noLifetimeFor.hctx_iff.mp (hnone p hp)) htr hend
        exact ⟨⟨elems', U⟩, Env.EndLifetimes.iff_extend.mpr ⟨hbindings.1, hbindings.2, rfl⟩,
          congrArg BC.Env.mk hto⟩

theorem Value.EndLifetimes.toBC_clean
    {Ξ : BC.LftCtx} {v v' : Value}
    (hend : v.EndLifetimes D Ξ v') (hnone : v.noLifetimeFor Ξ) :
    BC.Ty.EndLifetimes D Ξ v.toBC v'.toBC :=
  hend.toBCAux hnone

end BorrowCheck.LLBCA

end
